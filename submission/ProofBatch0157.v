From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0154 ProofBatch0014 ProofBatch0017 ProofBatch0025 ProofBatch0156 ProofBatch0003 ProofBatch0002 ProofBatch0005 ProofBatch0042 ProofBatch0001 ProofBatch0007 ProofBatch0035 ProofBatch0040 ProofBatch0155 ProofBatch0120 ProofBatch0119 ProofBatch0013 ProofBatch0018 ProofBatch0012 ProofBatch0021 ProofBatch0028 ProofBatch0009 ProofBatch0029 ProofBatch0023 ProofBatch0032 ProofBatch0052 ProofBatch0076 ProofBatch0024 ProofBatch0127 ProofBatch0128 ProofBatch0126 ProofBatch0102 ProofBatch0085 ProofBatch0097 ProofBatch0099 ProofBatch0093 ProofBatch0096 ProofBatch0100 ProofBatch0095 ProofBatch0080 ProofBatch0103 ProofBatch0094 ProofBatch0054 ProofBatch0089 ProofBatch0121 ProofBatch0034 ProofBatch0062 ProofBatch0045 ProofBatch0039 ProofBatch0065 ProofBatch0125 ProofBatch0092 ProofBatch0047 ProofBatch0046 ProofBatch0056 ProofBatch0044 ProofBatch0049 ProofBatch0073 ProofBatch0061 ProofBatch0147 ProofBatch0051 ProofBatch0011 ProofBatch0055 ProofBatch0060 ProofBatch0098 ProofBatch0077 ProofBatch0036 ProofBatch0026 ProofBatch0053 ProofBatch0069 ProofBatch0070 ProofBatch0075 ProofBatch0068 ProofBatch0090 ProofBatch0067 ProofBatch0078 ProofBatch0020 ProofBatch0091 ProofBatch0137 ProofBatch0057 ProofBatch0059 ProofBatch0152 ProofBatch0153 ProofBatch0139 ProofBatch0129 ProofBatch0074 ProofBatch0037 ProofBatch0071 ProofBatch0038 ProofBatch0151 ProofBatch0019 ProofBatch0082 ProofBatch0041 ProofBatch0043 ProofBatch0087 ProofBatch0148 ProofBatch0063 ProofBatch0064 ProofBatch0031 ProofBatch0083 ProofBatch0008 ProofBatch0118 ProofBatch0084 ProofBatch0022 ProofBatch0072 ProofBatch0117 ProofBatch0106 ProofBatch0081 ProofBatch0116 ProofBatch0111 ProofBatch0113 ProofBatch0050 ProofBatch0058 ProofBatch0066 ProofBatch0030 ProofBatch0033 ProofBatch0138 ProofBatch0146 ProofBatch0088 ProofBatch0135 ProofBatch0136 ProofBatch0142 ProofBatch0134 ProofBatch0144 ProofBatch0104 ProofBatch0124 ProofBatch0105 ProofBatch0114 ProofBatch0145 ProofBatch0115 ProofBatch0101 ProofBatch0130 ProofBatch0086 ProofBatch0150 ProofBatch0149 ProofBatch0131 ProofBatch0133 ProofBatch0122 ProofBatch0123 ProofBatch0132 ProofBatch0110 ProofBatch0140 ProofBatch0112.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From Stdlib Require NArith Lia Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module QdOp.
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
Import QPz QRf QdL9 QdOl QdOj QdOm QdOn QdOo Qa1T Q15.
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
(strlit "divmnu",tracked(ws_any a d)YTg(Ykuh a d));
(strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F(strlit "divmnu") (tracked(Ykuz a d 2)YTg(Ykuh a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F(exact_calls a d).
Proof.
intro T;apply specs_cons;[apply Ykun|apply specs_cons;[apply Ykup|apply specs_cons;[apply ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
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
@spec_ok F(strlit "digits_divmod") (tracked(exact_args base a d)YkQh(exact_result base a d)).
Proof.
intro T;apply(body_ok F(exact_calls a d)40 _ _ _ _ _(exact_calls_ok F a d T)YkQY eq_refl).
intros vs w kx kr Sh((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn[Yh body].
lwalk;fin2 Hx.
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
intros l u e(i&Li&->&Pay&Cl);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply Ykuw;assumption]]]. }
apply YAu in G;cbn[word_cmp]in G;rewrite YqR in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16)by lia;subst i.
clear G;lwalk;fin2 Hx.
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0|- _=>apply more_up in L;unfold wrap;lia end. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Yfk(clear_state l base a d 8 8000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply Ykux;assumption]]]. }
clear G;lwalk;fin2 Hx.
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,YkQh,YTg,round_price in*;lia|].
subst w'1.
match goal with Y:Ykuh _ _ _ _ _ _|- _=>destruct Y as(Keep&q&tail&Eq&Ans);injection Eq as<- _ end.
split;[rewrite Keep;exact(proj1(proj1 Cl'))|exact Ans].
Qed.
End QdOp.

Module QdOq.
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
Import QPz QRf QdL9 QdOj Qa1T Q15.
Definition Ykv1 a b c d x(vs:list(panSem.v 64)) (_:world) :=
vs=[Y5P a b c d;word256 x].
Definition Ykv2 a b c d(x:word 64) (_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=
w'=w/\ ((v=ValWord(n2w 1) /\ YxI a b c d<w2n x) \/
(v=ValWord(n2w 0) /\ w2n x<=YxI a b c d)).
Lemma Ykv3 a b c d(x:word 64):
(b<>n2w 0 \/c<>n2w 0 \/d<>n2w 0) ->w2n x<=YxI a b c d.
Proof.
intros H. pose proof(Ymu x)as L. unfold wrap in L.
assert(P:forall z:word 64,z<>n2w 0 ->0<w2n z).
{ intros z Z;destruct(N.eq_dec(w2n z)0)as[E|];[exfalso;apply Z;rewrite<- (n2w_w2n z),E;reflexivity|lia]. }
unfold YxI;destruct H as[N|[N|N]];apply P in N;lia.
Qed.
Lemma Ykv4 F a b c d x:@spec_ok F(strlit "u256_lt")
(tracked(Ykv1 a b c d x)100(Ykv2 a b c d x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YkQa eq_refl).
intros vs w kx kr Sh(->&Hx&Hr);clear Sh.
unfold guestFn_u256_lt,Y5P,word256,zw;cbn[Yh body];lwalk;try(apply Hx;unfold after;lia).
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:repeat match goal with
|E:(if word_cmp NotEqual ?t _ then _ else _)<>_|- _=>apply Yvp in E;apply YkQJ in E
|E:(if word_cmp NotEqual ?t _ then _ else _)=_|- _=>apply YAu in E;apply YkQK in E;subst t
|E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Yvp in E;cbn[word_cmp]in E;rewrite YqR in E;apply N.ltb_lt in E
|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YAu in E;cbn[word_cmp]in E;rewrite YqR in E;apply N.ltb_ge in E
end.
all:try solve[match goal with E:w2n ?y<w2n _|- _=>change(w2n y<0)in E;lia end].
all:try solve[right;split;[reflexivity|apply Ykv3;auto]].
all:change(YxI a(n2w 0) (n2w 0) (n2w 0))with(w2n a+0);rewrite N.add_0_r;first[left;split;[reflexivity|assumption]|right;split;[reflexivity|assumption]].
Qed.
End QdOq.

Module QdOr.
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
Import QPz QRf QdL9 QdOl QdOj Qa0h.
Lemma Ykv5(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n(word_or x(word_or(word_lsl y 32) (n2w 0)))=w2n x+w2n y*radix32.
Proof.
intros A B. rewrite<- (n2w_w2n y)at 1;rewrite word_lsl_n2w. change(dimindex 64-1)with 63.
cbn[N.ltb N.compare Pos.compare Pos.compare_cont].
unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,n2w_w2n. change(2^32)with radix32.
rewrite(small_word(w2n y*radix32))by(unfold wrap,radix32 in*;lia).
unfold radix32;rewrite pack_lanes by exact A. rewrite small_word by(unfold wrap,radix32 in*;lia).
reflexivity.
Qed.
Lemma Ykv6 a i:a/radix32^i=limb a i+radix32*(a/radix32^(i+1)).
Proof.
unfold limb;rewrite N.pow_add_r,N.pow_1_r,<-N.Div0.div_div.
rewrite N.add_comm. apply N.div_mod;discriminate.
Qed.
Lemma Ykv7 a:a<2^256 ->
a=(limb a 0+limb a 1*radix32)+wrap*((limb a 2+limb a 3*radix32)+
wrap*((limb a 4+limb a 5*radix32)+wrap*(limb a 6+limb a 7*radix32))).
Proof.
intros B. pose proof(Ykv6 a 0)as E.
rewrite N.pow_0_r,N.div_1_r in E.
do 7(cbn[N.add Pos.add Pos.succ Pos.add_carry]in E;rewrite(Ykv6 a _)in E).
cbn[N.add Pos.add Pos.succ Pos.add_carry]in E.
rewrite N.div_small in E by exact B. unfold wrap,radix32 in*;lia.
Qed.
Definition read_args a(vs:list(panSem.v 64))w:=exists p,vs=[ValWord p] /\ YMf w p a 0 8/\ a<2^256.
Definition read_result a(_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=
w'=w/\ exists b c d e,v=Y5P b c d e/\ YxI b c d e=a.
Lemma Ykv8 a w p i:YMf w p a 0 8 ->i+1<8 ->
w2n(word_or(Yjc w p i) (word_or(word_lsl(Yjc w p(i+1))32) (n2w 0)))=
limb a i+limb a(i+1)*radix32.
Proof.
intros D U. rewrite Ykv5;rewrite !D by lia;try apply Ykud;reflexivity.
Qed.
Lemma Ykv9 F a:@spec_ok F(strlit "digits_to_u256") (tracked(read_args a)100(read_result a)).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQZ eq_refl).
intros vs w kx kr Sh((p&->&D&B)&Hx&Hr);clear Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|].
unfold read_result;split;[reflexivity|]. do 4 eexists;split;[reflexivity|].
repeat match goal with H:wordLang.word_sh ast.Lsl _ _=Some ?y|- _=>apply YkQH in H;[subst y|reflexivity]end.
pose proof(Ykv8 a w p 0 D eq_refl)as L0.
pose proof(Ykv8 a w p 2 D eq_refl)as L2.
pose proof(Ykv8 a w p 4 D eq_refl)as L4.
pose proof(Ykv8 a w p 6 D eq_refl)as L6.
unfold Yjc in L0,L2,L4,L6.
rewrite !word_mul_n2w in L0,L2,L4,L6.
cbn[N.add Pos.add Pos.succ Pos.add_carry N.mul Pos.mul]in L0,L2,L4,L6.
rewrite(proj1 WORD_ADD_0)in L0.
change(w2n(n2w 32:word 64))with 32.
unfold YxI;rewrite L0,L2,L4,L6;symmetry;exact(Ykv7 a B).
Qed.
End QdOr.

Module QdOs.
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
Import QPz QdOe Qa0h.

Lemma joined_value(lo r u v:word 64)i:
i<64 ->w2n r<2^63 ->
wordLang.word_sh ast.Lsl r(w2n(n2w 1:word 64))=Some u ->
wordLang.word_sh ast.Lsr lo(w2n(n2w i:word 64))=Some v ->
w2n(word_or u(word_or(word_and v(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0))) =
2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change(Some(word_lsl r 1)=Some u)in S. injection S as<-.
rewrite small_word in T by(unfold wrap;lia). unfold wordLang.word_sh in T.
replace(dimindex 64<=?i)with false in T by(symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change(Some(word_lsr lo i)=Some v)in T. injection T as<-.
replace(word_and(n2w 1) (word_1comp(n2w 0:word 64)))with(n2w 1:word 64)by(vm_compute;reflexivity).
assert(A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(Ymu lo)].
assert(2^i<>0)by(apply N.pow_nonzero;lia). nia. }
pose proof(N.mod_lt(w2n lo/2^i)2 ltac:(lia))as B.
rewrite<- (n2w_w2n r)at 1. rewrite word_lsl_n2w,word_lsr_n2w_div.
unfold word_or,word_and. change(w2n(n2w 0:word 64))with 0.
change(w2n(n2w 1:word 64))with(N.ones 1).
change(dimindex 64-1<?1)with false. cbv iota.
rewrite N.lor_0_r,(small_word _ A),N.land_ones.
change(2^1)with 2. repeat(rewrite(small_word(w2n lo/2^i mod 2))by(unfold wrap in*;lia)). rewrite(small_word(w2n r*2))by(unfold wrap in*;lia).
rewrite N.lor_comm, (pack_lanes _ _ 1 B). rewrite small_word by(unfold wrap in*;lia). lia.
Qed.
Lemma q_push i q t:
0<i ->i<=64 ->q*2^i<2^64 ->
wordLang.word_sh ast.Lsl(n2w 1:word 64) (w2n(n2w(i-1):word 64))=Some t ->
word_or(n2w(q*2^i)) (word_or t(n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by(unfold wrap;lia).
apply YkQH in S;[subst t|lia]. rewrite word_lsl_n2w.
change(dimindex 64-1)with 63. destruct(N.ltb_spec 63(i-1));[lia|].
assert(A:2^(i-1)<2^i)by(apply N.pow_lt_mono_r;lia).
assert(B:2^i<=2^64)by(apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in*;lia).
rewrite n2w_w2n,small_word by(unfold wrap in*;lia). rewrite N.lor_comm. rewrite(pack_lanes _ q _ A).
replace(q*2^i)with(q*(2*2^(i-1)))by(rewrite<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity).
f_equal;ring.
Qed.

Definition YkvA(vs:list(panSem.v 64)) (_:world) :=
exists x d,vs=[ValWord x;ValWord d] /\ 0<w2n d/\ w2n d<=2^63.
Definition YkvB(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=
exists x d q r,vs=[ValWord x;ValWord d] /\ v=panSem.RStruct[ValWord q;ValWord r] /\
w'=w/\ YVV(w2n x) (w2n d)1(w2n q) (w2n r).
Definition YkvC(x d:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,
i<=64/\ YVV(w2n x) (w2n d) (2^i)q(w2n r) /\ q*2^i<2^64/\
l=[(strlit "i",ValWord(n2w i));(strlit "r",ValWord r);(strlit "q",ValWord(n2w(q*2^i)));(strlit "a",ValWord x);(strlit "b",ValWord d)] /\u=w/\ a+100*i<=6500.
Theorem YkvD F:@spec_ok F(strlit "udivmod") (tracked YkvA 7000 YkvB).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil QdL9.YkQb eq_refl).
intros vs w kx kr Sh((lo&d&->&H&D)&Hx&Hr). clear Sh.
unfold guestFn_udivmod;open_step;walk;try(apply Hx;unfold after in*;lia).
{ apply Yvp in H0. cbn[word_cmp]in H0. apply bool_decide_spec in H0. subst d. change(0<0)in H. lia. }
{ match goal with X:context[word_cmp Lower _ _] |- _=>apply Yvp in X;cbn[word_cmp]in X;rewrite YqR in X;apply N.ltb_lt in X end.
apply Hr;[unfold after;lia|]. exists lo,d,(n2w 0),lo. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. apply Yku4;[assumption|apply N.div_1_r]. }
apply(Yfk(YkvC lo d w)).
{ exists 64,0,(n2w 0). split;[lia|]. split.
- apply Yku4;[exact H|]. apply N.div_small. exact(Ymu lo).
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a(i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(Pos:0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQG by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
all:match goal with X:context[word_cmp NotLower _ _] |- _=>rename X into Cond end.
all:assert(I:i-1<64)by lia;
pose proof(joined_value lo r w0 w1(i-1)I ltac:(pose proof(proj1 P);lia)Sh Sh0)as J;
remember(word_or w0(word_or(word_and w1(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0)))as t;
assert(Pow:2^i=2^(i-1)*2)by
(rewrite N.mul_comm,<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity);
pose proof P as P';rewrite Pow in P';
pose proof(division_bit _ _ _ _ _ _(N.pow_nonzero 2(i-1)ltac:(lia))P' (eq_refl: (w2n lo/2^(i-1))mod 2=(w2n lo/2^(i-1))mod 2))as V;
cbv zeta in V;rewrite<- J in V.
+apply Yvp in Cond. cbn[word_cmp]in Cond. rewrite YqR in Cond.
apply Bool.negb_true_iff,N.ltb_ge in Cond.
rewrite(proj2(N.leb_le _ _)Cond)in V.
rewrite(q_push i q w2 Pos Le Low Sh1).
exists(i-1),(2*q+1),(t-d)%w. split;[lia|]. split;[rewrite sub_value by assumption;exact V|].
split.
*assert(U:q<2^(64-i)).
{ apply N.mul_lt_mono_pos_r with(p:=2^i);[pose proof(N.pow_nonzero 2 i ltac:(lia));lia|].
rewrite<-N.pow_add_r. replace(64-i+i)with 64 by lia. exact Low. }
assert(W:2^64=2^(64-i)*2^i)by(rewrite<-N.pow_add_r;f_equal;lia).
pose proof(N.mul_le_mono_r _ _(2^i) (ltac:(lia):q+1<=2^(64-i))). nia.
*split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
+apply YAu in Cond. cbn[word_cmp]in Cond. rewrite YqR in Cond.
apply Bool.negb_false_iff,N.ltb_lt in Cond.
rewrite(proj2(N.leb_gt _ _)Cond)in V.
exists(i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace(2*q*2^(i-1))with(q*2^i)by(rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
- apply YAu in G. rewrite QdNk.small_less in G by lia.
apply N.ltb_ge in G. assert(i=0)by lia. subst i.
split;[apply Hx;unfold after in*;lia|]. apply Hr;[unfold after in*;lia|].
exists lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in*;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End QdOs.

Module QdOt.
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
Import QRf QPz Qa1T Qfu Q15 QdOj.
Lemma YkvE(a b:word 64):word_or a b=n2w 0<->a=n2w 0/\ b=n2w 0.
Proof.
split;[|intros[-> ->];reflexivity].
intro E;apply(f_equal w2n)in E;unfold word_or in E;change(w2n(n2w 0:word 64))with 0 in E.
rewrite small_word in E by(apply(Yb4M _ _ 64 eq_refl);[exact(w2n_lt a)|exact(w2n_lt b)]).
apply N.lor_eq_0_iff in E as[A B];split;[rewrite<- (n2w_w2n a),A|rewrite<- (n2w_w2n b),B];reflexivity.
Qed.
Lemma YkvF(a b c d:word 64):
word_or a(word_or b(word_or c(word_or d(n2w 0))))=n2w 0<->YxI a b c d=0.
Proof.
rewrite !YkvE. unfold YxI.
split;[intros(->&->&->&->&_);reflexivity|].
intro H;repeat split;apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia.
Qed.
Definition YkvG(vs:list(panSem.v 64)) (_:world)v(_:world) :=forall x,vs=[ValWord x] ->v=word256 x.
Definition YkvH:=tracked(fun _ _=>True)100 YkvG.
Lemma from_spec F:@spec_ok F(strlit "u256_from_word")YkvH.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YaJc eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[x]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_u256_from_word;open_step;walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|intros y E;injection E as<-;reflexivity].
Qed.
Definition YkvI(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=forall a b c d,vs=[Y5P a b c d] ->
exists z,v=ValWord z/\ (z=n2w 0<->YxI a b c d<>0).
Definition YkvJ:=tracked(fun _ _=>True)100 YkvI.
Lemma YkvK F:@spec_ok F(strlit "u256_is_zero")YkvJ.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YaJd eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[|xs|] [|? ?]];try discriminate Sh.
destruct xs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_u256_is_zero;open_step;lwalk;try(apply Hx;unfold after in*;lia).
assert(O:wordLang.word_op Or[a;b;c;d]=Some(word_or a(word_or b(word_or c(word_or d(n2w 0))))))by reflexivity.
rewrite O;lwalk;try(apply Hx;unfold after in*;lia).
all:apply Hr;[unfold after;lia|intros x y u v E;unfold Y5P in E;injection E as<- <- <- <-;eexists;split;[reflexivity|]].
all:rewrite<-YkvF;cbn[word_cmp]in H.
all:destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z|assert(NZ:word_or a(word_or b(word_or c(word_or d(n2w 0))))<>n2w 0)by(intro Y;match type of Z with ?b=false=>assert(b=true)by(apply bool_decide_spec;exact Y)end;congruence)].
all:assert(Nz:(n2w 1:word 64)<>n2w 0)by(intro Y;apply(f_equal w2n)in Y;discriminate);intuition congruence.
Qed.
End QdOt.

Module QdOu.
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
Import QPz QRf QdL9 QdOl QdOj QdOm QdOr QdOo QdOp QdOq QdOs QdOe Qa1T Q15 QdOt.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,
tracked(exact_args base a d)YkQh(exact_result base a d)vs w kx kr.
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
@spec_ok F(strlit "u256_divmod") (tracked(Ykv1 a b c d x)YkQl(result_pair(YxI a b c d/w2n x))).
Proof.
intros P B T;apply(body_ok F(both_calls a b c d x)40 _ _ _ _ _(both_calls_ok F a b c d x T)YkQc eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold Ykv1 in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,Y5P,word256,zw;cbn[Yh body];together;fin3 Hx.
{ apply Yvp in H;cbn[word_cmp]in H;apply bool_decide_spec in H.
apply YkvE in H as[X _];subst x;change(0<0)in P;lia. }
{ reflexivity. }
match goal with Y:Ykv2 _ _ _ _ _ _ _ _ _|- _=>destruct Y as(->&[(->&L)|(->&L)])end.
- unfold ValWord;together;fin3 Hx.
apply Hr;[unfold after,YkQl,YkQh,YTg,round_price in*;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;fin3 Hx.
+exists a,x;split;[reflexivity|split;[exact P|lia]].
+match goal with Y:YkvB _ _ _ _|- _=>destruct Y as(aa&xx&q&r&Eq&->&_&QR);injection Eq as<- <- end.
match goal with E:(if word_cmp Equal(word_or _ _)_ then _ else _)<>_|- _=>
apply Yvp in E;cbn[word_cmp]in E;apply bool_decide_spec in E;
rewrite !YkvE in E;destruct E as(->&->&->&_)end.
together;apply Hr;[unfold after,YkQl,YkQh,YTg,round_price in*;lia|].
do 8 eexists;split;[reflexivity|].
change(w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(Yku6 _ _ _ _ QR)).
+destruct v as[[base]|?|? ?];cbv beta iota;together;fin3 Hx.
destruct(H6(area base 424)a b c d eq_refl)as(GG&DD&_).
assert(Lim:YxI a b c d<2^256).
{ clear;pose proof(Ymu a);pose proof(Ymu b);pose proof(Ymu c);pose proof(Ymu d);unfold YxI,wrap in*;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;fin3 Hx|]. intros r u cost C(GU&Q);together;fin3 Hx.
match goal with Y:wg u _=Some ?z|- _=>is_var z;rewrite GU in Y;injection Y as<- end. unfold ValWord;cbv beta iota.
together;fin3 Hx.
{ exists(area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize(YxI a b c d);intros y;nia. }
destruct H9 as(_&e&f&g&h&->&Ans).
destruct(quad_words r(eq_sym H7))as(r1&r2&r3&r4&->).
unfold Y5P;cbv beta iota;together;fin3 Hx.
apply Hr;[unfold after,YkQl,YkQh,YTg,round_price in*;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End QdOu.

Module QdOv.
Import NArith Lia.
Local Open Scope N_scope.

 
Definition YkvL(n d i a:N) :=
1<=i/\ i<=1284/\ a<2^256/\
(a=0 \/ (0<d/\
((514*d<=n/\ i<=256/\ 2^(i-1) <=a) \/
(n<514*d/\ a*2^(i-1028) <2^256)))).

Lemma YkvM n d a:
a<2^256 -> (d=0 ->a=0) ->YkvL n d 1 a.
Proof.
intros A Z. unfold YkvL. split;[lia|]. split;[lia|]. split;[exact A|].
destruct(N.eq_dec a 0);[now left|]. right. split;[lia|].
destruct(N.le_gt_cases(514*d)n).
- left. change(514*d<=n/\ 1<=256/\ 1<=a). lia.
- right. change(n<514*d/\ a*1<2^256). lia.
Qed.

Lemma YkvN n d i a:
YkvL n d i a ->a<>0 ->i<=1283/\ 0<d.
Proof.
intros(_&I&_&[Z|[D[[_[J _]]|[_ A]]]])H;try lia.
assert(i<>1284);[intro E;subst i;change(a*2^256<2^256)in A;lia|lia].
Qed.

Lemma YkvO n d i a b:
YkvL n d i a ->a<>0 ->b<2^256 ->
b= (a*n)/(i*d) ->YkvL n d(i+1)b.
Proof.
intros W H B E. destruct(YkvN _ _ _ _ W H)as[I D].
destruct W as(Lo&_&_&[Z|[_[[L[J G]]|[L G]]]]);[contradiction| |].
- assert(Q:2*a<=b).
{ rewrite E. apply N.div_le_lower_bound;[nia|].
assert(T:2*(i*d)<=n)by nia. pose proof(N.mul_le_mono_l _ _ a T). nia. }
assert(P:2^((i+1)-1)<=b).
{ replace(i+1-1)with(N.succ(i-1))by lia.
rewrite N.pow_succ_r';lia. }
assert(i<>256).
{ intro T;subst i. change(2^256<=b)in P. lia. }
unfold YkvL. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. left. repeat split;lia.
- unfold YkvL. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. right. split;[exact L|].
destruct(N.le_gt_cases 1028 i)as[J|J].
+assert(Q:(i*d)*b<=a*n)by(rewrite E;apply N.Div0.mul_div_le).
assert(T:2*n<i*d)by nia.
assert(R:2*b<=a).
{ destruct(N.eq_dec b 0);[lia|].
pose proof(proj1(N.mul_lt_mono_pos_l b _ _ ltac:(lia))T). nia. }
replace(i+1-1028)with(N.succ(i-1028))by lia.
rewrite N.pow_succ_r'. nia.
+replace(i+1-1028)with 0 by lia. rewrite N.pow_0_r,N.mul_1_r. exact B.
Qed.
End QdOv.

Module QdOw.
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
Import QPz QRf QdL9 QdLM Qa1T Qfu Q15 QdOj QdOi QdOv.
Definition YkvP(f:mlstring) :=match YamQ f with Some n=>n|None=>0 end.
Lemma priced_return F f ps body sh(G:list(panSem.v 64)->Prop) (P:list(panSem.v 64)->panSem.v 64->Prop) :
YlI f ps body sh ->YamQ f=Some(YkvP f) ->
(forall(s t:state 64 F)vs v,code s=Yi ->
locals s=FEMPTY|++ZIP(map fst ps,vs) ->
List.map snd ps=List.map(shape_of(a:=64))vs ->G vs ->
evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) ->
@spec_ok F f(tracked(fun vs _=>G vs) (YkvP f) (fun vs _ v _=>P vs v)).
Proof.
intros D C R ps' body' sh' D' s w vs kx kr M W L Sh(A&Hx&Hr)r t k E Nt K.
unfold YlI in D;rewrite D in D';injection D' as<- <- <-.
pose proof(@YamR F _ _ _ _ _ D C s r t k M E Nt K)as Le.
destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YLY|].
apply Hr;[exact Le|eapply R;[exact(proj1 M)|exact L|exact Sh|exact A|exact E]].
Qed.
Definition YkvQ(vs:list(panSem.v 64)) :=exists a b,vs=[word256 a;word256 b] /\ w2n a*w2n b<2^64.
Definition YkvR(vs:list(panSem.v 64))v:=forall a b,vs=[word256 a;word256 b] ->v=word256(n2w(w2n a*w2n b)).
Definition YkvS(vs:list(panSem.v 64)) :=exists a b c d w,vs=[Y5P a b c d;word256 w].
Definition YkvT(vs:list(panSem.v 64))v:=forall a b c d w,vs=[Y5P a b c d;word256 w] ->
YkuT v(YxI a b c d*w2n w).
Definition YkvU f G P:=tracked(fun vs _=>G vs) (YkvP f) (fun vs _ v _=>P vs v).
Local Transparent Yi guestAst.
Lemma full_decl:YlI(strlit "u256_mul_full")YaJe(Yh guestFn_u256_mul_full) (Comb[One;One;One;One;One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Example mul_costs:YkvP(strlit "u256_mul")<=100000/\ YkvP(strlit "u256_mul_full")<=100000.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque Yi guestAst.
Lemma YkvV F:@spec_ok F(strlit "u256_mul") (YkvU(strlit "u256_mul")YkvQ YkvR).
Proof.
refine(priced_return F _ _ _ _ _ _ YaJf _ _);[vm_compute;reflexivity|].
intros s t vs v C L _(a&b&->&B)E x y Eq. unfold word256 in Eq. injection Eq as<- <-.
eapply YkuR;[exact C| | |exact E|exact B];rewrite L;reflexivity.
Qed.
Lemma YkvW F:@spec_ok F(strlit "u256_mul_full") (YkvU(strlit "u256_mul_full")YkvS YkvT).
Proof.
refine(priced_return F _ _ _ _ _ _ full_decl _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ _ E a b c d w ->. eapply YkuX;[exact C| | |exact E];rewrite L;reflexivity.
Qed.
End QdOw.

Module QdOx.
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
Definition div_op:=tracked(fun _ _=>True)YkQm small_quotient.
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
End QdOx.

Module QdOy.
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
Import QPz QRf QdL9 QdLM Qa1T Qfu Q15 QdOj QdOi QdOv QdOw QdOt QdOx.
Definition blob_inputs(vs:list(panSem.v 64)) (_:world) :=exists n,vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 6000000000000000(fun _ _ _ _=>True).
Local Transparent Yi guestAst.
Lemma exp_decl:YlI(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yh guestFn_taylor_exponential) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Local Opaque YkvP YkQm.
Ltac pay_series:=unfold after in*;try rewrite quotient_work_value in*;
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
YkvL(w2n n)11684671 i(YxI a b c d) /\ k+4500000000000*(1284-i)<=5900000000000000.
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
2:{ twalk;rewrite ?quotient_work_value in*;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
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
match goal with H:small_quotient _ _ ?q _|- _=>
destruct(H aa bb cc dd(n2w(i*11684671))eq_refl ltac:(rewrite Di;exact Pos)ltac:(rewrite Di;exact Lim))as(j&l&m&o&->&Q)end.
match goal with H:YkvI _ _ ?x _|- _=>destruct(H j l m o eq_refl)as(nz&->&Z)end.
exists(i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply YkvO;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B3:k3<=_,B4:k4<=_,B5:k5<=_|- _=>clear -Pay H H1 H5 MC FC Step B3 B4 B5 end.
unfold after in*;rewrite quotient_work_value in*;lia.
Qed.
Theorem blob_price F:@spec_ok F(strlit "u256_div")div_op ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof.
intros D.
refine(Ytw F[(strlit "taylor_exponential",blob_op)]10 _[strlit "excess_blob_gas"]_ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as[|x[|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn[Yh body];twalk;unfold after in*;try lia.
exists x;reflexivity.
Qed.
End QdOy.

Module QdOz.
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
Import QPz QRf QdL9 QdOj QdOp QdOq QdOu Qa1T Qfu Q15 QdOx QdOy.
Definition needed_two F:=forall a d,a<2^256 ->0<d ->d<2^34 ->two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F ->
@spec_ok F(strlit "u256_div") (tracked(Ykv1 a b c d x)YkQm small_quotient).
Proof.
intros P B Two.
apply(body_ok F[(strlit "u256_divmod",tracked(Ykv1 a b c d x)YkQl
(result_pair(YxI a b c d/w2n x)))]20 _ _ _ _ _
(specs_cons _ _ _(both_value F a b c d x P B(Two _ _(quad_limit a b c d)P B))specs_nil)YaJg eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold Ykv1 in E;subst vs;clear Sh.
unfold guestFn_u256_div,YaJe;cbn[Yh body];together;try(apply Hx;unfold after,YkQm in*;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _|- _=>destruct Y as(aa&bb&cc&dd&r&s&t&u&->&A)end.
cbv beta iota;together;try(apply Hx;unfold after,YkQm in*;lia).
apply Hr;[unfold after,YkQm in*;lia|].
intros i j k' l y Y _ _;unfold Y5P,word256 in Y;injection Y as<- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F(strlit "u256_div")div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh(_&Hx&Hr).
destruct(classical_dec(exists a b c d x,vs=[Y5P a b c d;word256 x] /\ 0<w2n x/\ w2n x<2^34))
as[(a&b&c&d&x&E&P&B)|Neg].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh(conj E(conj Hx Hr))).
- apply(Yy1 F _ _ _ _ _ YaJg(YkQn F)ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
intros a b c d x E P B;exfalso;apply Neg;exists a,b,c,d,x;auto.
Qed.
Theorem blob_from_two F:needed_two F ->
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End QdOz.

Module QdP0.
Import Base Classical.
Import QdOl Qa0h.
Open Scope N_scope.

Lemma YkvX a b s:s<>0 ->b<>0 ->a*s/(b*s)=a/b.
Proof. intros. apply N.Div0.div_mul_cancel_r;assumption. Qed.

Lemma YkvY a i s:
s<=32 ->limb(a*2^s) (i+1) =
(limb a(i+1)*2^s+limb a i/2^(32-s))mod radix32.
Proof.
intros S.
assert(B:radix32=2^(32-s)*2^s).
{ rewrite<-N.pow_add_r. replace(32-s+s)with 32 by lia. reflexivity. }
unfold limb. rewrite N.pow_add_r,N.pow_1_r.
replace(a*2^s/(radix32^i*radix32))with(a/radix32^i/2^(32-s)).
2:{ rewrite N.Div0.div_div. rewrite B at 3. rewrite N.mul_assoc.
symmetry. apply YkvX;[apply N.pow_nonzero;lia|apply N.neq_mul_0;split;apply N.pow_nonzero;discriminate]. }
rewrite<-N.Div0.div_div.
set(x:=a/radix32^i).
replace(x/2^(32-s))with(x mod radix32/2^(32-s)+x/radix32*2^s).
2:{ pose proof(N.div_mod x radix32 ltac:(discriminate))as E.
rewrite B in E at 1.
replace(2^(32-s)*2^s*(x/radix32)+x mod radix32)
with(x mod radix32+x/radix32*2^s*2^(32-s))in E by ring.
rewrite E at 3. rewrite N.div_add by(apply N.pow_nonzero;lia). reflexivity. }
rewrite N.add_comm. rewrite<-N.Div0.add_mod_idemp_l.
rewrite<- (N.Div0.add_mod_idemp_l(x/radix32 mod radix32*2^s)). rewrite N.Div0.mul_mod_idemp_l. reflexivity.
Qed.
Lemma YkvZ a s:
limb(a*2^s)0=(limb a 0*2^s)mod radix32.
Proof. unfold limb. rewrite N.pow_0_r,!N.div_1_r,N.Div0.mul_mod_idemp_l. reflexivity. Qed.

Lemma Ykva a i s:s<=32 ->
N.land(N.lor(limb a(i+1)*2^s) (limb a i/2^(32-s))) (N.ones 32) =limb(a*2^s) (i+1).
Proof.
intros S. rewrite YkvY by exact S. rewrite N.land_ones,N.lor_comm,pack_lanes.
- rewrite N.add_comm. reflexivity.
- apply N.Div0.div_lt_upper_bound.
rewrite<-N.pow_add_r. replace(32-s+s)with 32 by lia. apply Ykud.
Qed.
End QdP0.

Module QdP1.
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
Import QPz QRf.
 


Definition Ykvb(n s:N) :Prop:=n<4/\ 2^31<=n*2^s/\ n*2^s<2^32.
Theorem Ykvc F(n:N) (L:0<n) (U:n<=3) :
@spec_ok F(strlit "nlz32") (tracked(fun vs _=>vs=[ValWord(n2w n)])200
(fun _ w v w'=>w'=w/\ exists s,v=ValWord(n2w s) /\ Ykvb n s/\ 30<=s/\ s<=31)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh(->&Hx&Hr). clear Sh.
assert(n=1 \/n=2 \/n=3)by lia.
destruct H as[-> | [-> | ->]];unfold guestFn_nlz32;open_step.
all:repeat first[solve[apply Hx;unfold after in*;lia] |
solve[match goal with X:_<>n2w 0|- _=>exfalso;apply X;vm_compute;reflexivity end] |
solve[match goal with X:_=n2w 0|- _=>vm_compute in X;discriminate X end] |
progress intros|progress values|
match goal with|- match wordLang.word_sh ?o ?a ?k with _=>_ end=>
let s:=eval vm_compute in(wordLang.word_sh o a k)in
change(wordLang.word_sh o a k)with s;cbv iota end|
open_step|match goal with|- _/\ _=>split end].
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:first[exists 31;split;[vm_compute;reflexivity|unfold Ykvb;repeat split;vm_compute;congruence] |
exists 30;split;[vm_compute;reflexivity|unfold Ykvb;repeat split;vm_compute;congruence]].
Qed.
End QdP1.

Module QdP2.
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
Import QPz QdOl QdP0.
Definition masked(x:word 64):=word_and x(word_and(n2w 4294967295) (word_1comp(n2w 0))).
Lemma Ykvd(x:word 64)s:w2n x<radix32 ->s<=32 ->
w2n(word_lsl x s)=w2n x*2^s.
Proof.
intros X S;rewrite<- (n2w_w2n x)at 1;rewrite word_lsl_n2w.
change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 s);[lia|].
apply small_word. assert(2^s<=radix32)by(apply N.pow_le_mono_r;lia).
unfold radix32,wrap in*;nia.
Qed.
Lemma Ykve(x:word 64)s:w2n(word_lsr x s)=w2n x/2^s.
Proof.
rewrite word_lsr_n2w_div;apply small_word;pose proof(Ymu x).
eapply N.le_lt_trans;[|exact H];apply N.div_le_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(N.pow_nonzero 2 s ltac:(discriminate));nia.
Qed.
Lemma Ykvf a i s(x y:word 64):
w2n x=limb a(i+1) ->w2n y=limb a i ->s<=32 ->
w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s) (i+1).
Proof.
intros X Y S;unfold masked;rewrite YkQN,<-Ykva by exact S.
unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite small_word by(apply(Yb4M _ _ 64 eq_refl);[exact(Ymu _)|exact(Ymu _)]).
rewrite Ykvd,Ykve,X,Y,N.land_ones;[reflexivity|rewrite X;apply Ykud|exact S].
Qed.
Lemma Ykvg a s(x:word 64):
w2n x=limb a 0 ->s<=32 ->w2n(masked(word_lsl x s))=limb(a*2^s)0.
Proof.
intros X S;unfold masked;rewrite YkQN,YkvZ,Ykvd,X;
[reflexivity|rewrite X;apply Ykud|exact S].
Qed.
Lemma Ykvh a m s(x:word 64):
0<m ->a<radix32^m ->w2n x=limb a(m-1) ->s<=32 ->
w2n(word_lsr x(32-s))=limb(a*2^s)m.
Proof.
intros M A X S.
assert(Z:limb a m=0)by(unfold limb;rewrite N.div_small by exact A;reflexivity).
pose proof(YkvY a(m-1)s S)as E. replace(m-1+1)with m in E by lia.
rewrite E,Z,N.mul_0_l,N.add_0_l,Ykve,X,N.mod_small;[reflexivity|].
apply N.div_lt_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(Ykud a(m-1));pose proof(N.pow_nonzero 2(32-s)ltac:(discriminate));nia.
Qed.
Import QdP1.
Lemma Ykvi d s:d<2^34 ->Ykvb(limb d 1)s ->s<=31 ->
d*2^s<radix32^2/\ 2^31<=limb(d*2^s)1.
Proof.
intros B(_&L&U)S.
assert(H:limb d 1=d/radix32).
{ unfold limb;rewrite N.pow_1_r,N.mod_small;[reflexivity|apply N.div_lt_upper_bound;[discriminate|unfold radix32;lia]]. }
assert(R:d mod radix32<radix32)by(apply N.mod_lt;discriminate).
assert(E:d=radix32*limb d 1+d mod radix32)by(rewrite H;apply N.div_mod;discriminate).
assert(A:d*2^s<radix32^2).
{ destruct(N.eq_dec s 31)as[->|Ne].
- change(2^31)with 2147483648 in*;unfold radix32 in*;lia.
- assert(K:2^s<=2^30)by(apply N.pow_le_mono_r;lia).
apply N.le_lt_trans with(m:=d*2^30);[apply N.mul_le_mono_l;exact K|unfold radix32;lia]. }
split;[exact A|].
unfold limb;rewrite N.pow_1_r,N.mod_small.
- apply N.div_le_lower_bound;[discriminate|].
apply N.le_trans with(m:=radix32*(limb d 1*2^s));[apply N.mul_le_mono_l;exact L|].
rewrite N.mul_assoc;apply N.mul_le_mono_r;lia.
- apply N.div_lt_upper_bound;[discriminate|exact A].
Qed.
End QdP2.

Module QdP3.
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
Import QPz QRf QdOl QdOf QdOe QdP2 Qa0h QdOg.
Lemma Ykvj(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n(x*y)%w=w2n x*w2n y.
Proof.
intros X Y;rewrite<-(n2w_w2n x)at 1;rewrite<-(n2w_w2n y)at 1;rewrite word_mul_n2w.
apply small_word;unfold radix32,wrap in*;nia.
Qed.
Definition joined(x y:word 64):=word_or(word_lsl x 32) (word_or y(n2w 0)).
Lemma digit_join(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->
w2n(joined x y)=w2n x*radix32+w2n y.
Proof.
intros X Y. unfold joined,word_or. change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite Ykvd by(try assumption;lia).
rewrite N.lor_comm,pack_lanes by exact Y.
rewrite small_word by(unfold radix32,wrap in*;nia);unfold radix32;lia.
Qed.
Definition Ykvk hi(x t v q r:word 64):=
trial radix32 hi(w2n x) (w2n t) (w2n v) (w2n q) (w2n r).
Lemma Ykvl(x y z t v:word 64):
w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n t<radix32 ->w2n v<radix32 ->
w2n z*radix32+w2n y<radix32*w2n t+w2n v ->w2n t<=w2n z ->
Ykvk(w2n z*radix32+w2n y)x t v(n2w 4294967295) (joined z y-n2w 4294967295*t)%w.
Proof.
intros X Y Z T V H G. unfold Ykvk.
assert(P:w2n(n2w 4294967295:word 64)=radix32-1)by reflexivity.
assert(L:w2n(n2w 4294967295:word 64)<radix32)by reflexivity.
rewrite sub_value,digit_join,Ykvj,P;try assumption.
- apply YkuB;unfold radix32 in*;lia.
- rewrite Ykvj,digit_join,P by assumption;unfold radix32 in*;lia.
Qed.
Lemma Ykvm(x k q v:word 64):
w2n x<radix32 ->w2n k<=w2n q ->w2n q<radix32 ->w2n v<radix32 ->
let p:=(q*v)%w in let t:=(x-k-masked p)%w in
let next:=(word_lsr p 32-word_asr t 32)%w in
borrow radix32(w2n x) (w2n q*w2n v) (w2n k) (w2n(masked t)) (w2n next) /\ w2n next<=w2n q.
Proof.
intros X K Q V p t next;unfold masked at 1;rewrite YkQN,<-Ykvj by assumption.
apply(YkuI x k p(masked p) (w2n q));try assumption.
- unfold p;rewrite Ykvj by assumption;apply N.mul_le_mono_l;unfold radix32 in*;lia.
- apply YkQN.
Qed.
Lemma Ykvn hi x t v q r:
w2n x<radix32 ->w2n t<radix32 ->w2n v<radix32 ->
Ykvk hi x t v q r ->w2n r<radix32 ->
w2n(joined r x)<w2n(q*v)%w ->
Ykvk hi x t v(q-n2w 1)%w(r+t)%w/\ w2n(q-n2w 1)%w=w2n q-1.
Proof.
intros X T V H R C. pose proof(proj1(proj2 H))as Q.
rewrite digit_join,Ykvj in C by assumption.
destruct(YkuD _ _ _ _ _ _ _ T R C H)as(P&Step).
assert(E:w2n(q-n2w 1)%w=w2n q-1)by(rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia).
split;[unfold Ykvk;rewrite E,sum_value;[exact Step|unfold radix32,wrap in*;lia]|exact E].
Qed.
Definition Ykvo hi(x t v q:word 64):=
let y:=hi*radix32+w2n x in let d:=w2n t*radix32+w2n v in
YVV y d 1(w2n q) (y-w2n q*d).
Lemma Ykvp hi x t v q r:
w2n x<radix32 ->w2n v<radix32 ->
Ykvk hi x t v q r ->
(radix32<=w2n r \/ (w2n r<radix32/\ w2n(q*v)%w<=w2n(joined r x))) ->
Ykvo hi x t v q.
Proof.
intros X V H C;apply(YkuE _ _ _ _ _ _ _ V H).
destruct C as[C|(R&C)];[left;exact C|right].
rewrite digit_join,Ykvj in C by(try assumption;exact(proj1(proj2 H)));exact C.
Qed.
End QdP3.

Module QdP4.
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
Import QPz QdOl QdOo.
Lemma Ykvq p w a i m x:i<m ->m<=17 ->
YMf w p a(i+1)m ->w2n x=limb a i ->
YMf(stored w(cell p i)x)p a i m.
Proof.
intros L H A X j J K;unfold cell;rewrite YkQL by lia.
destruct(N.eqb_spec i j)as[->|];[exact X|apply A;lia].
Qed.
Definition staged base w a d s i:=cleared base w a d 16/\
YMf w(area base 144) (d*2^s)i 2.
Lemma Ykvr base w a d s i x:i<2 ->staged base w a d s(i+1) ->
w2n x=limb(d*2^s)i ->
staged base(stored w(cell(area base 144)i)x)a d s i.
Proof.
intros I(((G&U&V)&Q)&T)X;split;[|apply Ykvq;auto;lia].
split;[split;[exact G|split]|];intros j L B;rewrite Ykuu by(apply Ykut;lia);auto.
Qed.
Definition Ykvs base w a d s m i:=staged base w a d s 0/\
YMf w(area base 0) (a*2^s)i(m+1).
Lemma Ykvt base w a d s m i x:i<=m ->m<=8 ->Ykvs base w a d s m(i+1) ->
w2n x=limb(a*2^s)i ->
Ykvs base(stored w(cell(area base 0)i)x)a d s m i.
Proof.
intros I M((((G&U&V)&Q)&T)&A)X;split;[|apply Ykvq;auto;lia].
split;[split;[split;[exact G|split]|]|];intros j L B;rewrite Ykuu by(apply Ykut;lia);auto.
Qed.
Lemma Ykvu(p:word 64):cell p 0=p.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Ykvv base w a d s m x:m<=8 ->staged base w a d s 0 ->
w2n x=limb(a*2^s)m ->
Ykvs base(stored w(cell(area base 0)m)x)a d s m m.
Proof.
intros M A X;apply Ykvt;try assumption;[lia|split;[exact A|intros j J K;lia]].
Qed.
End QdP4.

Module QdP5.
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
Import QPz QRf QdOl QdOo QdOp QdP1 QdOk QdP2 QdP4.
Definition Ykvw(n:N):spec:=tracked(fun vs _=>vs=[ValWord(n2w n)])200
(fun _ w v w'=>w'=w/\ exists s,v=ValWord(n2w s) /\ Ykvb n s/\ 30<=s/\ s<=31).
Definition Ykvx d:specs:=[(strlit "nlz32",Ykvw(limb d 1));(strlit "div64by32",tracked YkuZ 4000 Ykua)].
Lemma Ykvy F d:1<=limb d 1<=3 ->@specs_ok F(Ykvx d).
Proof. intro P;apply specs_cons;[apply Ykvc;lia|apply specs_cons;[apply Ykuc|apply specs_nil]]. Qed.
Lemma Ykvz(x y:word 64)s:s<=32 ->
wordLang.word_sh ast.Lsr x(w2n(n2w 32-n2w s:word 64)%w)=Some y ->
y=word_lsr x(32-s).
Proof.
intros S E. rewrite sub_value in E by(rewrite !small_word by(unfold wrap;lia);lia).
rewrite !small_word in E by(unfold wrap;lia).
unfold wordLang.word_sh in E;replace(dimindex 64<=? 32-s)with false in E by(symmetry;apply N.leb_gt;change(32-s<64);lia).
rewrite Bool.andb_false_r in E;apply(f_equal(fun o=>match o with Some z=>z|None=>y end))in E;symmetry;exact E.
Qed.
Lemma Ykw0 i:i<wrap ->(if word_cmp Lower(n2w 0:word 64) (n2w i)then n2w 1 else n2w 0:word 64)=n2w 0 ->i=0.
Proof.
intros L G;apply YAu in G;cbn[word_cmp]in G;rewrite YqR in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap in*;lia);lia.
Qed.
Ltac norm_shifts:=repeat match goal with
|H:wordLang.word_sh ast.Lsl _(w2n(n2w ?s))=Some ?z|- _=>rewrite small_word in H by(unfold wrap;lia);apply YkQH in H;[subst z|lia]
|H:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply Ykvz in H;[subst z|lia]
end.
Lemma Ykw1 a i s(x y:word 64):0<i ->w2n x=limb a i ->w2n y=limb a(i-1) ->s<=32 ->
w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s)i.
Proof. intros I X Y S;pose proof(Ykvf a(i-1)s x y);replace(i-1+1)with i in H by lia;auto. Qed.
Definition Ykw2 E top n(Inv:world->N->Prop) (l:env) (w:world)k:=
exists i,i<=n/\ l=upd(strlit "i") (ValWord(n2w i))E/\ k+100*i<=top/\ Inv w(i+1).
Definition Ykw3:panLang.prog 64*panLang.prog 64:=
ltac:(let p:=eval cbv[Yh body guestFn_divmnu]in(Yh guestFn_divmnu)in
match p with context[Seq(While ?g(Seq ?a(Dec(strlit "ujn") ?sh ?x ?r))) ?t]=>
exact(While g(Seq a(Dec(strlit "ujn")sh x r)),t)end).
Definition pair_env base m s j i top low:env:=
[(strlit "vsec",ValWord low);(strlit "vtop",ValWord top);
(strlit "s",ValWord(n2w s));(strlit "vn",ValWord(area base 144));(strlit "un",ValWord(area base 0));
(strlit "j",ValWord(n2w j));(strlit "i",ValWord i);
(strlit "q",ValWord(area base 216));(strlit "r",ValWord(area base 352));(strlit "u",ValWord(area base 424));
(strlit "m",ValWord(n2w m));(strlit "v",ValWord(area base 560));(strlit "n",ValWord(n2w 2))].
Definition pair_ready base a d m s w:=
2<=m/\ m<=8/\ a<radix32^m/\ 0<d/\ d<2^34/\ Ykvb(limb d 1)s/\ 30<=s/\ s<=31/\ Ykvs base w a d s m 0.
Definition pair_loop a d:=forall base m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w ->k<=6000 ->
(forall x,x<=YTg ->kx x) ->
(forall v u x,x<=YTg ->wg u=wg w ->YMf u(area base 216) (a/d)0 8 ->kr v u x) ->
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
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;fin Hx.
{ change([ValWord(Yjc w(area base 560)1)]=[ValWord(n2w(limb d 1))]).
rewrite<-(V 1 ltac:(lia)eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as<-;injection H1 as<-.
match goal with Y:_=w/\ exists s,_|- _=>destruct Y as(->&s&Eq&SC&SL&SU);injection Eq as ->end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfk(Ykw2 l 3000 1(fun z i=>wg z=wg w/\ staged base z a d s i)))end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,Ykuv;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1)with i by lia. apply Ykvr;[lia|exact Inv|].
destruct Inv as(((_&_&V0)&_)&_).
apply Ykw1;[lia|apply V0;lia|apply V0;lia|lia]. }
apply Ykw0 in G;[subst i|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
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
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1)with j by lia. apply Ykvt;[lia|exact M|exact Inv'|].
destruct Inv' as((((_&UU&_)&_)&_)&_).
apply Ykw1;[lia|apply UU;lia|apply UU;lia|lia]. }
apply Ykw0 in G;[subst j|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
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
End QdP5.

Module QdP6.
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
Import QPz QdOl QdOo QdOr QdOe QdP5 QdP0 QdP2.
Definition value_at w p j:=w2n(Yjc w p j).
Definition pair_at w p j:=value_at w p(j+1)*radix32+value_at w p j.
Definition Ykw4 base a d j(w:world):=
YMf w(area base 144)d 0 2/\
YMf w(area base 0)a 0 j/\
YMf w(area base 216) (a/d)j 8/\
value_at w(area base 0)j<radix32/\ value_at w(area base 0) (j+1)<radix32/\
exists q,YVV a d(radix32^j)q(pair_at w(area base 0)j).
Lemma Ykw5 d:d<radix32^2 ->d=limb d 1*radix32+limb d 0.
Proof.
intros D. pose proof(Ykv6 d 0)as E. rewrite N.pow_0_r,N.div_1_r in E.
change(0+1)with 1 in E;rewrite(Ykv6 d 1),N.div_small in E by exact D.
rewrite N.mul_0_r,N.add_0_r,N.mul_comm,N.add_comm in E;exact E.
Qed.
Lemma Ykw6 base a d m s w:pair_ready base a d m s w ->
Ykw4 base(a*2^s) (d*2^s) (m-1)w.
Proof.
intros(N&M&A&D&B&SC&SL&SU&(((_&Q)&V)&U)).
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;
change(2^31<=0)in L;lia. }
assert(S:2^s<>0)by(apply N.pow_nonzero;lia).
assert(H0:a*2^s<radix32^(m-1)*(d*2^s)).
{ rewrite N.mul_assoc. apply N.mul_lt_mono_pos_r;[lia|].
apply N.lt_le_trans with(m:=radix32^m);[exact A|].
replace m with(N.succ(m-1))at 1 by lia;rewrite N.pow_succ_r',N.mul_comm;apply N.mul_le_mono_l;exact R. }
assert(H:a*2^s/radix32^(m-1)<d*2^s)by(apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|exact H0]).
split;[exact V|]. split;[intros i I J;apply U;lia|]. split.
- intros i I J;rewrite Q by lia. unfold limb.
assert(Small:a*2^s/(d*2^s)<radix32^i).
{ apply N.div_lt_upper_bound;[nia|].
apply N.lt_le_trans with(m:=radix32^(m-1)*(d*2^s)).
- exact H0.
- rewrite(N.mul_comm(d*2^s));apply N.mul_le_mono_r;apply N.pow_le_mono_r;[discriminate|exact I]. }
rewrite N.Div0.div_0_l,N.div_small by exact Small;reflexivity.
- unfold pair_at,value_at. rewrite !U by lia.
split;[apply Ykud|split;[apply Ykud|]].
exists 0;apply Yku4;[|].
all:assert(E:a*2^s/radix32^(m-1)=limb(a*2^s) (m-1+1)*radix32+limb(a*2^s) (m-1)).
all:try(rewrite(Ykw5 _(N.lt_trans _ _ _ H(proj1(Ykvi d s B SC SU))))at 1;
unfold limb;rewrite N.pow_0_r,N.div_1_r,N.pow_1_r,N.Div0.div_div,N.pow_add_r,N.pow_1_r;reflexivity).
+rewrite<-E;exact H.
Qed.
Lemma Ykw7 base a d j w w' q:
Ykw4 base a d(j+1)w ->
YMf w' (area base 144)d 0 2 ->
YMf w' (area base 0)a 0 j ->
YMf w' (area base 216) (a/d) (j+1)8 ->
value_at w' (area base 0)j<radix32 ->
value_at w' (area base 0) (j+1)<radix32 ->
value_at w' (area base 216)j=q ->
YVV(pair_at w(area base 0) (j+1)*radix32+value_at w(area base 0)j)
d 1 q(pair_at w' (area base 0)j) ->
Ykw4 base a d j w'.
Proof.
intros(_&U&_&_&_&p&P)V U' Q' X Y Z D.
unfold value_at in D. rewrite U in D by lia.
destruct(Ykue _ _ _ _ _ _ _ P D)as(Next&Val).
split;[exact V|split;[exact U'|split;[|split;[exact X|split;[exact Y|eexists;exact Next]]]]].
intros i I J. destruct(N.eq_dec i j)as[->|];[rewrite Val;exact Z|apply Q';lia].
Qed.
End QdP6.

Module QdP7.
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
Import QdOl QdP3 QdOf QdOe QdP2.
Definition difference(x k q v:word 64):=(x-k-masked(q*v)%w)%w.
Definition Ykw8 x k q v:=masked(difference x k q v).
Definition Ykw9(x k q v:word 64):=
(word_lsr(q*v)%w 32-word_asr(difference x k q v)32)%w.
Lemma YkwA(x y z u v q:word 64):
w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->
w2n u<radix32 ->w2n v<radix32 ->w2n q<radix32 ->
Ykvo(w2n z*radix32+w2n y)x v u q ->
let a:=Ykw8 x(n2w 0)q u in
let k:=Ykw9 x(n2w 0)q u in
let c:=Ykw8 y k q v in
let h:=Ykw9 y k q v in
(z-h)%w=n2w 0/\ w2n a<radix32/\ w2n c<radix32/\
YVV((w2n z*radix32+w2n y)*radix32+w2n x) (w2n v*radix32+w2n u)1
(w2n q) (w2n c*radix32+w2n a).
Proof.
intros X Y Z U V Q D a k c h.
destruct(Ykvm x(n2w 0)q u X(N.le_0_l _)Q U)as[A K].
destruct(Ykvm y k q v Y K Q V)as[C H].
destruct(YkuF radix32 _ _ _ _ _ _ _ _ _ _ eq_refl Z U V A C D)as[E R].
split;[|split;[exact(proj1 A)|split;[exact(proj1 C)|exact R]]].
change(w2n z=w2n h)in E. apply word_eq_w2n in E. rewrite E. word_ring.
Qed.
End QdP7.

Module QdP8.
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
Import QPz QRf QdOl QdOo QdP5 QdP6 QdP0.
Definition finish_state name E q(w0:world)x m0 n top(l:env) (w:world)k:=
exists i,m0<=i/\ i<=n/\ l=upd name(ValWord(n2w i))E/\ k+100*(n-i)<=top/\
wg w=wg w0/\ YMf w q x 0 8.
Lemma finish_division base a d m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop)i t v:
2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->
YMf w(area base 216) (a*2^s/(d*2^s))0 8 ->
k<=17*round_price+8000 ->
(forall x,x<=YTg ->kx x) ->
(forall r u x,x<=YTg ->wg u=wg w ->YMf u(area base 216) (a/d)0 8 ->kr r u x) ->
kept(Ykvx d)38(snd Ykw3) (pair_env base m s 0 i t v)w k kx
(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite YkvX in Q by(try apply N.pow_nonzero;lia).
unfold Ykvx,pair_env,Ykw3;cbn[snd]. lwalk;fin Hx.
rewrite span_word by lia.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>
apply(Yfk(finish_state(strlit "j")e(area base 216)w(a/d) (m-1)m(17*round_price+9000)))end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite YkQL by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with(m:=radix32^m);[exact A|].
apply N.le_trans with(m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;fin Hx.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>
apply(Yfk(finish_state(strlit "i")e(area base 216)w(a/d)0 2(17*round_price+11000)))end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite(Ykuu u' (area base 352)j' _(area base 216)z)by(apply Ykut;lia). apply Qw';lia. }
clear G;lwalk;fin Hx;apply Hr;[unfold YTg,after;lia|exact Gw'|exact Qw'].
Qed.
End QdP8.

Module QdP9.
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
Import QPz QRf QdOl QdOo QdOp QdP5 QdP6 QdP0 QdP2 QdP8.
Definition round_body:=match fst Ykw3 with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0(l:env) (w:world)k:=
exists j i,j<m/\ wg w=wg w0/\
l=pair_env base m s j i(Yjc w(area base 144)1) (Yjc w(area base 144)0) /\
Ykw4 base(a*2^s) (d*2^s)j w/\ k+round_price*j<=17*round_price+7900.
Definition one_pair a d:=forall base m s w0 j i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),
pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->
Ykw4 base(a*2^s) (d*2^s)j w ->
k+round_price*j<=17*round_price+7900 ->
(forall x,x<=YTg ->kx x) ->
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
- unfold round_price;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx(after k' 4));fin Hx|unfold pair_env;reduce;split;intro G].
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
End QdP9.

Module QdPA.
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
Import QPz QdOl QdP3 QdOf QdOe QdP2 QdOo QdP6 QdP7.
Definition YkwB w p i x:=stored w(cell p i)x.
Definition YkwC base w j a c q:=
let un:=area base 0 in let qp:=area base 216 in
YkwB(YkwB(YkwB(YkwB w un j a)un(j+1)c)qp j q)un(j+2) (n2w 0).
Lemma YkwD w p i j c:i<=16 ->j<=16 ->
Yjc(YkwB w p i c)p j=if i=?j then c else Yjc w p j.
Proof. exact(YkQL w p i j c). Qed.
Lemma YkwE w base x y i j c:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->
Yjc(YkwB w(area base x)i c) (area base y)j=Yjc w(area base y)j.
Proof. intros;apply Ykuu;apply Ykut;assumption. Qed.
Lemma YkwF base a d j w(lo hi q:word 64):
j<8 ->Ykw4 base a d(j+1)w ->
w2n lo<radix32 ->w2n hi<radix32 ->
YVV(pair_at w(area base 0) (j+1)*radix32+value_at w(area base 0)j)d 1(w2n q) (w2n hi*radix32+w2n lo) ->
Ykw4 base a d j(YkwC base w j lo hi q).
Proof.
intros J Win L H D.
assert(E:forall i k,i<>k -> (i=?k)=false)by(intros;apply N.eqb_neq;assumption).
pose proof Win as(V&U&Q&_).
assert(A:value_at(YkwC base w j lo hi q) (area base 0)j=w2n lo).
{ unfold YkwC,value_at. rewrite YkwD by lia.
rewrite E,YkwE by lia.
rewrite !YkwD by lia. rewrite E,N.eqb_refl by lia;reflexivity. }
assert(C:value_at(YkwC base w j lo hi q) (area base 0) (j+1)=w2n hi).
{ unfold YkwC,value_at. rewrite YkwD by lia.
rewrite E,YkwE by lia.
rewrite YkwD,N.eqb_refl by lia;reflexivity. }
apply(Ykw7 _ _ _ _ _ _(w2n q)Win).
- intros i I Y;unfold YkwC;rewrite !YkwE by lia;apply V;lia.
- intros i I Y;unfold YkwC. rewrite YkwD by lia.
rewrite E,YkwE by lia.
rewrite !YkwD by lia. repeat rewrite E by lia. apply U;lia.
- intros i I Y;unfold YkwC;rewrite YkwE,YkwD by lia.
rewrite E,!YkwE by lia;apply Q;lia.
- rewrite A;exact L.
- rewrite C;exact H.
- unfold YkwC,value_at;rewrite YkwE,YkwD,N.eqb_refl by lia;reflexivity.
- unfold pair_at at 2;rewrite C,A;exact D.
Qed.
Lemma YkwG base a d j w(q:word 64):
j<8 ->d<radix32^2 ->Ykw4 base a d(j+1)w ->
let un:=area base 0 in let vn:=area base 144 in
let x:=Yjc w un j in let y:=Yjc w un(j+1)in let z:=Yjc w un(j+1+1)in
let u:=Yjc w vn 0 in let v:=Yjc w vn 1 in
w2n q<radix32 ->Ykvo(pair_at w un(j+1))x v u q ->
let a0:=Ykw8 x(n2w 0)q u in
let k:=Ykw9 x(n2w 0)q u in
let c:=Ykw8 y k q v in
let h:=Ykw9 y k q v in
(z-h)%w=n2w 0/\ Ykw4 base a d j(YkwC base w j a0 c q) /\
Yjc(YkwC base w j a0 c q)vn 0=u/\ Yjc(YkwC base w j a0 c q)vn 1=v.
Proof.
intros J B Win un vn x y z u v Q E a0 k c h.
pose proof Win as(V&U&_&Y&Z&_).
assert(X:w2n x<radix32)by(unfold x,un;rewrite U by lia;apply Ykud).
assert(A:w2n u=limb d 0)by(apply V;lia).
assert(C:w2n v=limb d 1)by(apply V;lia).
destruct(YkwA x y z u v q X Y Z ltac:(rewrite A;apply Ykud)ltac:(rewrite C;apply Ykud)Q E)as(T&L&H&D).
split;[exact T|]. split.
- apply YkwF;[exact J|exact Win|exact L|exact H|].
rewrite A,C,<-Ykw5 in D by exact B;exact D.
- unfold YkwC,vn;split;rewrite !YkwE by lia;reflexivity.
Qed.
End QdPA.

Module QdPB.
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
Import QPz QRf QdOl QdP3 QdOf QdOe QdP2 QdOo QdP6 QdP7 QdP5 QdP9 QdPA QdOk.
Definition estimating E w0 hi x top low bound(l:env) (w:world)k:=
exists q r g,w=w0/\ Ykvk hi x top low q r/\
(g=false ->Ykvo hi x top low q) /\
l=upd(strlit "again") (ValWord(n2w(if g:bool then 1 else 0))) (upd(strlit "rhat") (ValWord r) (upd(strlit "qhat") (ValWord q)E)) /\
k+60*(w2n q+(if g then 1 else 0))<=bound.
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
k+round_price*(h+1)<=17*round_price+7900 ->
(forall x,x<=YTg ->kx x) ->cost<=k+257698043000 ->w2n q<radix32 ->
Ykvo(pair_at w(area base 0) (h+1)) (Yjc w(area base 0)h)
(Yjc w(area base 144)1) (Yjc w(area base 144)0)q ->
kept(Ykvx d)37 after_trial(estimated_env base m s h i w q r)
w(after cost 4)kx kb(fun l=>rounds base a d m s w0(discard_trial l))kr.
Theorem one_exact a d:after_estimate a d ->one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(Ykvi d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in*;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YTg,round_price in*;lia).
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
destruct(ixs h)as(Ix&Iy&Iz).
unfold round_body,Ykw3,Ykvx,pair_env;cbn[fst].
lwalk;try solve[apply Hx';unfold after,round_price;lia].
all:replace(h+1-1)with h in*by lia;rewrite ?Ix,?Iy,?Iz in*;fold x y z t v in H2|- *.
2,3:apply YAu in H2;cbn[word_cmp]in H2;rewrite YqR in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2(conj Y T))]. }
1:apply Yvp in H2;cbn[word_cmp]in H2;rewrite YqR in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply YkQH in Sh;[subst w1|reflexivity].
2:match goal with H:Ykua _ _ _ _|- _=>destruct H as(u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as<- <- <-;injection Ret as E;try rewrite E end.
all:match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Yfk(estimating e w(pair_at w(area base 0) (h+1))x t v(k+257698043000)))end.
1:{ exists(n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(Ykvl x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
change(w2n(n2w 4294967295:word 64))with 4294967295;unfold after;lia. }
2:{ assert(QR':Ykvk(pair_at w(area base 0) (h+1))x t v q0 r0).
{ apply YkuC;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change(w2n z<w2n t)in H2;unfold radix32 in*;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(proj1(proj2 QR'))as Q;unfold radix32 in Q;unfold after;lia. }
all:intros env1 wm1 cost1(q&r&g&->&Tr&End&->&Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
1-6:repeat match goal with
|E:wordLang.word_sh ast.Lsl _ _=Some ?o|- _=>apply YkQH in E;[subst o|reflexivity]
|E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Yvp in E;cbn[word_cmp]in E;rewrite YqR in E;apply N.ltb_lt in E
|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YAu in E;cbn[word_cmp]in E;rewrite YqR in E;apply N.ltb_ge in E
end.
1,4:lazymatch goal with C:w2n _<w2n(?q*_)%w,R0:w2n ?r<w2n(n2w 4294967296) |- _=>
destruct(Ykvn _ _ _ _ _ _ X T VV Tr R0 C)as(Tr'&Drop);assert(Nq:w2n q<>0)by(intro Eq;rewrite Ykvj,Eq,N.mul_0_l in C by(try exact VV;exact(proj1(proj2 Tr)));lia);
exists(q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|rewrite Drop;unfold after;lia]]]]end.
1-4:match goal with T0:Ykvk _ _ _ _ ?q ?r|- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply(Ykvp _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _(proj1(proj2 Tr))End);lia.
Qed.
End QdPB.

Module QdPC.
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
Import QPz QRf QdOl QdP3 QdOf QdOe QdP2 QdOo QdP6 QdP7 QdP5 QdP9 QdPA QdOk QdPB.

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
(l=borrow_env base m s h w q r 0(n2w 0) /\ u=w/\ cost<=k+257698043100) \/
(l=borrow_env base m s h w q r 1 b1/\ u=w1/\ cost<=k+257698043300) \/
(l=borrow_env base m s h w q r 2 b2/\ u=w2/\ cost<=k+257698043500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(Ykvi d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in*;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YTg,round_price in*;lia).
unfold after_trial,estimated_env,pair_env,discard_trial;cbn[List.app].
lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
apply(Yfk(borrow_loop base m s h w q r k)).
{ left;split;[reflexivity|split;[reflexivity|unfold after;lia]]. }
intros l u e[(->&->&K)|[(->&->&K)|(->&->&K)]].
all:unfold borrow_env,estimated_env,pair_env;cbn[List.app];enter' Hx'.
2,4:discriminate G.
3:exfalso;apply G;reflexivity.
1,2:lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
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
lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
+rewrite TT in H;exfalso;apply H;reflexivity.
+rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
*match type of V0 with Yjc ?u _ _=_=>
transitivity(pair_env base m s h(n2w 2) (Yjc u(area base 144)1) (Yjc u(area base 144)0))
end;[rewrite V0,V1;reflexivity|reflexivity].
*split;[exact Win'|unfold after,round_price in*;lia].
Qed.
End QdPC.

Module QdPD.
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
Import QdOz QdPC QdPB QdP9.

Theorem sharp_blob_price F:
@Ycm F YI(Yh guestFn_calculate_blob_gas_price)6000000000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End QdPD.

Module QdPE.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QRf QdL9 Qa1W QdLL Qa1R QdLM QdLE QcV QkJ Qa4y QsO QGq QaHW Qa0B QOq Qyz QJ QmV QdLN QAP QxH QaHR QaHQ QbL Qbf QaHN QaP Qbg QaHT QaHS QaHU QaHO QGz QpD QaHG QaHF Qaw Qe5 Qc9 QaEi QaEj QaHV QbS Qqt QdLA QdLO QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Import QdMc Qij QeM QeO Qlh Qo8 Qoq QdPD.
 
Definition blob_price:N:=6000000000000100.
Definition YkwH:=List.fold_left YkRa(List.map strlit["calculate_excess_blob_gas";"validate_header"]) (Ykfw|+ (strlit "calculate_blob_gas_price",blob_price)).
Local Transparent Yi guestAst.
Lemma YkwI:YlI(strlit "calculate_blob_gas_price") [(strlit "excess_blob_gas",One)] (Yh guestFn_calculate_blob_gas_price)quad.
Proof. look_up. Qed.
Local Opaque Yi guestAst.
Lemma YkwJ F:@Yds F(YaX YkwH).
Proof. unfold YkwH;apply YkRe;exact(YmM _ _ _ _ _ _(Ykfx F)YkwI(@sharp_blob_price F)). Qed.
Definition YkwK:N:=10883585092138164305554.
Example blob_header_checked:YaX YkwH(strlit "validate_header")=Some YkwK.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YkwH.
Definition YkwL f:=if bool_decide(f=strlit "validate_header")then Some YkwK else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc2f f.
Definition YkwM vh si ph eb f:=
if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else YkwL f.
Definition YkwN f:=
if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))
then Some(0,[f])else option_map Y10(YkwL f).
Definition YkwO vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else YamS si ph eb f.
 
Definition YkwP:N:=8514195507562038337002448.
Example blob_attempt_structure:fine_open_quote YkwN(Yh guestFn_run_attempt)=Some(YkwP,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque YkwL.
Lemma YkwQ vh si ph eb f:YTy(YkwO vh si ph eb) (YkwN f) (YkwM vh si ph eb f).
Proof.
unfold YkwN,YkwM;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamD;
intros t[= <-];unfold open_value,YkwO,YamS;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem YkwR vh si ph eb:YdJ(YkwM vh si ph eb) (Yh guestFn_run_attempt)=Some(YkwP+vh+si+ph+eb).
Proof.
pose proof(YamI _ _ _(YkwQ vh si ph eb)_ _ blob_attempt_structure)as Eq.
rewrite Eq;change(Some(YkwP+(si+(ph+(vh+(eb+0)))))=Some(YkwP+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent YkwL.
Lemma YkwS F:@Yds F YkwL.
Proof.
intros f args p sh n D;unfold YkwL;
destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(YkwJ F _ _ _ _ _ D blob_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(database_work F). }
exact(Yc2g _ _ _ _ _ D).
Qed.
Local Opaque YkwL YkwP.
Theorem YkwT {F} root(start:state 64 F)vh si ph eb:
Yb2 root start YJM vh ->
Yb2 root start(Yh guestFn_state_init)si ->
Yb2 root start(Yh guestFn_payload_header)ph ->
Yb2 root start(Yh guestFn_execute_block)eb ->
Yb2 root start(Yh guestFn_run_attempt) (YkwP+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YNN root start _(YkwM vh si ph eb)_ _ _(YSR _) (YkwR vh si ph eb)).
intros f ps p sh n D;unfold YkwM;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Yfi;exact(YkwS _ _ _ _ _ _ D Price).
Qed.
Theorem YkwU vh:YjF YJM vh ->phase_ok Attempt(YkwP+vh).
Proof. intro V;refine(YbZ _ _ _(YaA _ _ Yhr V));intros input ctxt s0 k(_&Vh);cbv zeta;intros a b c A B C;exact(YkwT _ _ vh a b c Vh A B C). Qed.
End QdPE.

Module QdPF.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP QbJ QaS Qcq.

Definition YVR(gs:fmap varname(v 64)):N:=
match FLOOKUP gs(strlit "heap_ptr")with
|Some(Val(panSem.Word p))=>if w2n p<=?w2n Yz then w2n Yz-w2n p else w2n Yz+400
|_=>w2n Yz+400 end.

Theorem YkwV {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(YAp,s)=(Some(panSem.Return ret),t) ->
YVR(globals t)+400<=YVR(globals s).
Proof.
intros C E.
destruct(YgF _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path&R&_&Bind).
destruct(Yrs _ _ _ _ _ Path _ _ Bind)as(last&End&Mem);rewrite E in End;injection End as<-.
pose proof(YbD1 _ _ _ _ _ Path C ltac:(vm_compute;reflexivity))as Same.
pose proof(eq_trans(Yll _ _ _ _ R)C)as Ca.
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
change(extra.OPT_MMAP(eval a) [Const(n2w 400)])with(Some[ValWord(n2w 400:word 64)])in Bind;cbn beta iota in Bind.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Bind].
destruct(clock a=?0)eqn:Tick;[discriminate Bind|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(b,_))as[[r|]mid]eqn:Call;[destruct r|];try discriminate Bind.
destruct(_&&_)%bool eqn:Sh;[|discriminate Bind].
destruct(evaluate(Y0v,_))as[r last]eqn:Tail;injection Bind as -> <-.
rewrite Ca in L.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew L)as(n&Eq&Arg& ->).
injection Eq as<-.
destruct(YdT(set_locals ls(dec_clock a))mid(n2w 400)_ Ca Arg Call)as(p&Hp&Room&Upper&_&_&G).
assert(A:YaJ(w2n(Yab p(n2w 400))) (globals mid)).
{ exists(Yab p(n2w 400));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|exact Upper]]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in Tail end.
assert(C1:code first=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)Ca).
destruct(Yho Y0v first last _ ret C1 ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)A Tail)as(h&Ptr&Grow&Hi).
unfold YVR;unfold heap_key in Same.
change(FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord p))in Hp.
rewrite(f_equal snd Mem:globals t=globals last),Ptr,<-Same,Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Hi).
change(w2n(n2w 400:word 64))with 400 in Room.
destruct(w2n p<=?w2n Yz)eqn:Le;[apply N.leb_le in Le;specialize(Room Le)|];lia.
Qed.
Definition decoder:=Yh guestFn_decode_transaction.
Definition wrapper_call:=match decoder with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>Skip end.
Local Lemma YkwW {F} (s t:state 64 F) :
code s=Yi ->evaluate(wrapper_call,s)=(None,t) ->
exists ret,FLOOKUP(locals t)(strlit "tx")=Some ret/\YVR(globals t)+400<=YVR(globals s).
Proof.
intros C E;unfold wrapper_call,decoder,Yh,guestFn_decode_transaction in E;cbn[body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
assert(D:FLOOKUP Yi(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YAp,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
destruct(evaluate(YAp,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;try destruct r;try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
exists v;split;[cbn[set_kvar set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YkwV(set_locals ls(dec_clock s))z v C Call)].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_&&_)%bool in E;[|discriminate E];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(eval _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;discriminate E.
Qed.
Import Qbe.
Local Lemma YkwX {F} dst tag key h f args:
@YahT F h -> @YahT F(Call(Some(Some dst,Some(tag,(key,h))))f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
- destruct dst;destruct(negb _)in E;[injection E as<- _;exact I|];destruct(is_valid_value _ _ _ _)in E;injection E as<- _;exact I.
- destruct(bool_decide _)in E;[|injection E as<- _;exact I];destruct(FLOOKUP _ _)in E;[|injection E as<- _;exact I].
destruct(_&&_)%bool in E;[exact(IH _ _ _ E)|injection E as<- _;exact I].
Qed.
Local Lemma YkwY {F} id e:@YahT F(Raise id e).
Proof. intros a b r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _)in E;[destruct(eval _ _)in E;[destruct(_&&_)%bool in E|]|];injection E as<- _;exact I. Qed.
Theorem YkwZ {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->
YVR(globals t)+400<=YVR(globals s).
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(y&z&_&B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(st0:=st)in*end.
change(evaluate(Seq wrapper_call(panLang.Return(Var Local(strlit "tx"))),st0)=(Some(panSem.Return ret),z))in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(wrapper_call,st0))as[[r|]v]eqn:Call.
{ injection B as ->_;assert(H:@YahT F wrapper_call)by(apply YkwX;apply YkwY);exact(False_rect _(H st0 v _ Call)). }
rename B into Tail.
destruct(YkwW st0 v M Call)as(rv&Assigned&Growth).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Assigned in Tail;destruct(_<=? _)in Tail;[injection Tail as -> <-|discriminate Tail].
exact Growth.
Qed.
End QdPF.

Module QdPG.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdU QLj Qhu QaZ QU QaN Qam Qa7 Qc5 QJ QzE.
Local Opaque evaluate Yi.
Import QaD QbL Qa0 QaB Qa7Z Qa7a Qit Qa7Y QZ QQ Qe6 Qag QcD Qe5 Qqg QbK Qbi QcX Qhm QY QcK.
Import Parameters SourceSemantics.

Import Qip Q8K QX9 QdY Qae Qaw QcS Qg7 Qa3 ProtectedGlobal QbK.
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QdPF QaS Qqe Qcs Qa4y Qi0 QbW QdMc Qat.
Lemma Ykwa gs:YVR gs<=w2n Yz+400.
Proof.
unfold YVR;destruct(FLOOKUP _ _)as[[[p]| |]|];try lia;destruct(_<=?_);lia.
Qed.
Lemma Ykwb gs gs':YVR gs<w2n Yz+400 ->
(forall low,YaJ low gs ->YaJ low gs') ->
YVR gs'<=YVR gs.
Proof.
unfold YVR;destruct(FLOOKUP gs _)as[[[p]| |]|]eqn:H;try lia.
destruct(w2n p<=?w2n Yz)eqn:Le;[apply N.leb_le in Le|lia].
intros _ Keep;destruct(Keep(w2n p) (ex_intro _ p(conj H(conj(N.le_refl _)Le))))as(h&P&L&U).
rewrite P;cbn[ValWord];rewrite(proj2(N.leb_le _ _)U);lia.
Qed.
Definition row_tail:=match snd Yaly with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma Ykwc {F}(s t:state 64 F)res: (res=None \/res=Some panSem.Continue) ->
code s=Yi ->evaluate(snd Yaly,s)=(res,t) ->
YVR(globals t)+400<=YVR(globals s).
Proof.
intros Resume C E.
unfold Yaly,YJM,Yh,guestFn_is_valid_versioned_hashes in E;cbn[body snd]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|destruct Resume as[->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|destruct Resume as[->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct Resume as[->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try solve[destruct Resume as[->| ->];discriminate E].
destruct(_&&_)%bool in E;[|destruct Resume as[->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r last]eqn:Body end.
injection E as -> <-.
assert(D:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decoder,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(YkwZ(set_locals ls(dec_clock s))z _ C R)as Grow.
change(YVR(globals z)+400<=YVR(globals s))in Grow.
change(YVR(globals last)+400<=YVR(globals s)).
assert(Kept:YVR(globals last)<=YVR(globals z)).
{ apply Ykwb;[pose proof(Ykwa(globals s));lia|].
intros low Old.
lazymatch type of Body with evaluate(_,?st)=_=>set(first:=st)in Body end.
assert(C1:code first=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
exact(YU5 row_tail first last low res C1 ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Old Body ltac:(destruct Resume as[->| ->];exact I)). }
lia.
Qed.
Definition decoder_rows:N:=7381977.
Definition Ykwd:=While(fst Yaly) (snd Yaly).
Theorem Ykwe F:@Ycm F YI Ykwd
(YI Ykwd+(YI Ykwd+Ykg3)*decoder_rows).
Proof.
intros s r t k M E Good Work.
set(rank:=fun u:state 64 F=>1+YVR(globals u)/400).
assert(B:k<=YI Ykwd+(YI Ykwd+Ykg3)*rank s).
{ unfold Ykwd.
eapply(Ynt YI(fst Yaly) (snd Yaly)
(fun st j=>mapped st/\j=rank st)Ykg3);
[|exact(conj M eq_refl)|exact E|exact Good|exact Work].
intros st j w res u(Map& ->)G Nz Tick Step NT.
split;[intros h;exact(Ykg5 F(dec_clock st)res u h Map Step NT)|].
unfold rank;destruct res as[exit|];[destruct exit|];try lia.
all:exists(rank u);split.
1,3:match type of Step with _=(?kind,_)=>pose proof(Ykwc(dec_clock st)u kind ltac:(first[left;reflexivity|right;reflexivity]) (proj1 Map)Step)as Growth end;
change(YVR(globals u)+400<=YVR(globals st))in Growth;unfold rank;lia.
all:exact(conj(YQ _(dec_clock st)_ _ Step Map)eq_refl). }
eapply N.le_trans;[exact B|apply N.add_le_mono_l,N.mul_le_mono_l].
unfold rank,decoder_rows;pose proof(Ykwa(globals s))as U;change(w2n Yz)with 2952790016 in U;lia.
Qed.
End QdPG.

Module QdPH.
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
Import Qa4 Qg1 QU QaE Qc7 Qat Qc2 QT QN QQ QbW Qit Qp1 QhI QmH QtG QfG Qei Qa1 QxA QK8 QKP Qjm QPz QRf QdL9 Qa1W QdLL Qa1R QdLM QdLE QcV QkJ Qa4y QsO QGq QaHW Qa0B QOq Qyz QJ QmV QdLN QAP QxH QaHR QaHQ QbL Qbf QaHN QaP Qbg QaHT QaHS QaHU QaHO QGz QpD QaHG QaHF Qaw Qe5 Qc9 QaEi QaEj QaHV QbS Qqt QdLA QdLO QdLK.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QdMc QdPG.
Definition Ykwf(g:exp 64)(b:prog 64):=Some((YI(While g b)+Ykg3)*decoder_rows).
Definition Ykwg:N:=20339536947229909112476646587150.
Example heap_versioned_checked:normal_quote_using Ykwf(fun _=>None)YJM=Some Ykwg.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykwh F:@Ycm F YI YJM Ykwg.
Proof.
refine(@YBe F Ykwf(fun _=>None)_ YJM Ykwg _ heap_versioned_checked);[intros f args p sh k D H;discriminate H|].
unfold YJM,Yh;cbn[guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra E;apply some_value' in E;subst extra;exact(Ykwe F).
Qed.
Definition Ykwi f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Ykwg else if bool_decide(f=strlit "validate_header")then Some Ykg7 else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc2f f.
Definition Ykwj si ph eb f:=
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else Ykwi f.
Definition Ykwk f:=
if bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init")
then Some(0,[f])else option_map Y10(Ykwi f).
Definition Ykwl:N:=101152278653741003748579600718163.
Example heap_attempt_structure:fine_open_quote Ykwk(Yh guestFn_run_attempt)=Some(Ykwl,List.map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ykwi.
Lemma Ykwm si ph eb f:YTy(YamS si ph eb) (Ykwk f) (Ykwj si ph eb f).
Proof.
unfold Ykwk,Ykwj;destruct(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamD;
intros t[= <-];unfold open_value,YamS;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem Ykwn si ph eb:YdJ(Ykwj si ph eb) (Yh guestFn_run_attempt)=Some(Ykwl+si+ph+eb).
Proof.
pose proof(YamI _ _ _(Ykwm si ph eb)_ _ heap_attempt_structure)as Eq.
rewrite Eq;change(Some(Ykwl+(si+(ph+(eb+0))))=Some(Ykwl+si+ph+eb));f_equal;lia.
Qed.
Local Transparent Ykwi.
Lemma Ykwo F:@Yds F Ykwi.
Proof.
intros f args p sh n D;unfold Ykwi;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:A.
{ apply bool_decide_spec in A;subst f;intros[= <-];destruct attempt_decls as(_&_&_&V);rewrite V in D;injection D as _<- _;exact(Ykwh F). }
destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(Ykfx F _ _ _ _ _ D slot_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(database_work F). }
exact(Yc2g _ _ _ _ _ D).
Qed.
Local Opaque Ykwi Ykwl.
Theorem Ykwp {F} root(start:state 64 F)si ph eb:
Yb2 root start(Yh guestFn_state_init)si ->
Yb2 root start(Yh guestFn_payload_header)ph ->
Yb2 root start(Yh guestFn_execute_block)eb ->
Yb2 root start(Yh guestFn_run_attempt) (Ykwl+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YNN root start _(Ykwj si ph eb)_ _ _(YSR _) (Ykwn si ph eb)).
intros f ps p sh n D;unfold Ykwj;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Yfi;exact(Ykwo _ _ _ _ _ _ D Price).
Qed.
Import Qij QeM QeO Qlh Qo8 Qoq.
Theorem Ykwq:phase_ok Attempt Ykwl.
Proof. refine(YbZ _ _ _ Yhr);intros input ctxt s0 k _;cbv zeta;intros a b c A B C;exact(Ykwp _ _ a b c A B C). Qed.
End QdPH.

Module QOo.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Section TrackCache.
Context(cacheTag:Ygu).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).




Definition no_destroy(l:list funname)f:=in_list l f&&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).


















End TrackCache.
End QOo.

Module QGf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaio QfI Qbg QaB QY QT QU Qu4 QQ QaWQ Qab Qac Qag Qaf QJ Qbo QN QdF Qa2b Qad Qbp Qam Qaip Qay Qae.

Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QagL QT QCB QU QbLn Q7e QaC QQb QaN QQ Qa8 Qab Qe6 QdW Qag Q45 Qaf Qao QJ Qbw Qaa QN QdF Qaz Qby Qam.

Import QbkI QagM QbLl Qair Qaiq Qbp Qad Qae QcR Qe8 QaU.
Import alignment.
Import QjP Qac QVt QcXB Q51 QQ2 Qdr QaI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qjl QbkG QbkH QDX Qbex QRD Qw3 QbYZ QCe Qb6 QZF Q7M QbkJ QKq QEl Qar QT QCB QU Qan Qaj Qu4 Qm5 QaC QgL QQ QbT Qa8 Qe8 QsN QnT Qab Qai Qaf QJ Qcd QoY QWg QcXC Qnx Qaa QN QdF QG QmE QcHw Qaz Qby Qad Qam QB9 QbLm Q1R Qck Qdv QaAA QcP QJb QJU QdW QcR Q3L Qd4P Quf QNa QjF QOo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Section Unique.
Variables(mark:prog 64->bool)(outside allow:funname->bool)(root:prog 64).
Hypothesis closed:forallb(Qax.YaG mark outside)(functions guestAst)=true.
Hypothesis table:forallb(Qax.YaG(fun a=>negb(separated mark outside a))allow)(functions guestAst)=true.
Hypothesis start_ok:Qax.excludes_site(fun a=>negb(separated mark outside a))allow root=true.


End Unique.
Section Receiver.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y89(strlit "r"))
(Seq receiver_add(Seq(Ydct(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yh guestFn_u256_add,fields)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.



End Receiver.
Section Walk.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Definition move_reach:=Eval vm_compute in Yud move.
Definition move_commit key account(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=key) &&bool_decide(v=account)
|_=>false end.
Definition receiver_point:=move_commit(strlit "recipient")(strlit "r").
Definition invokes(f:funname)(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Definition other_point p:=invokes(strlit "modify_state_commit")p&&negb(Ydcf p||receiver_point p).
Definition commit_mark(p:prog 64):bool:=Ypv p commit.
Example move_through_table:forallb(Ywg[strlit "modify_state_commit"]commit_mark(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_through:Qax.excludes_site commit_mark(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_marked:commit_mark commit=true.
Proof. vm_compute;reflexivity. Qed.
Example receiver_point_table:forallb(Qax.YaG receiver_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.




Example other_point_table:forallb(Qax.YaG other_point(in_list move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example other_point_move:Qax.excludes_site other_point(in_list move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.


Local Example recipient_suffix_checked:
prefix_target Ydcd[]move=Some receiver_balance_suffix/\
Ydcd receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example move_writer_decls:
FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.



Example move_destroy_table:forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_destroy_root:Qax.excludes_site YkO(no_destroy move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.


End Walk.
End QGf.

Module Qlk.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation copy:=(Y89(strlit "a")).
Definition writer_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")].
Definition writer_body(T:prog 64):prog 64:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq copy T).
Definition writer_point(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=strlit "addr") &&bool_decide(v=strlit "a")
|_=>false end.
Lemma writer_point_shape p:writer_point p=true ->p=writer_commit.
Proof.
destruct p;try discriminate;cbn[writer_point].
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as[H C];apply andb_true_iff in H as[A B];apply bool_decide_spec in A,B,C;subst;reflexivity.
Qed.
 
Lemma reached_step {F}p(s:state 64 F)q u:reached p s q u ->q=p/\u=s \/exists p1 s1,child_run p s p1 s1/\reached p1 s1 q u.
Proof.
intro R;induction R as[|a v q u R IH E];[now left|right].
destruct IH as[[-> ->]|(p1&s1&First&Later)];[exists q,u;split;[exact E|constructor]|].
exists p1,s1;split;[exact First|exact(reached_child _ _ _ _ _ _ Later E)].
Qed.
Definition late_run {F}lower p(s:state 64 F):Prop:=forall r t,evaluate(p,s)=(r,t) ->lower<=clock t.
Lemma late_reached {F}lower p(s:state 64 F)q u:late_run lower p s ->reached p s q u ->late_run lower q u.
Proof.
intros L R;induction R as[|a v q u R IH E];[exact L|intros r t Run].
pose proof(QfW.YD2 _ _ _ _ E)as X;rewrite Run in X;cbn[snd]in X.
destruct(evaluate(a,v))as[r0 t0]eqn:Z;pose proof(IH _ _ Z);cbn[snd]in X;lia.
Qed.
Lemma step_seq {F}a b(s:state 64 F)mark q u:mark(Seq a b)=false ->mark q=true ->reached(Seq a b)s q u ->
reached a s q u \/exists m,evaluate(a,s)=(None,m) /\reached b m q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[now left|right;eauto].
Qed.
Lemma step_call {F}key sh f args b(s:state 64 F)(mark:prog 64->bool)q u:mark(DecCall key sh f args b)=false ->mark q=true ->reached(DecCall key sh f args b)s q u ->
(exists body ls rt,QJ.entry_call s f args body ls rt/\reached body(set_locals ls(dec_clock s))q u) \/
exists body ls rt val m,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\shape_of val=sh/\shape_of val=rt/\
reached b(set_var key val(set_locals(locals s)m))q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[left;eauto 7|right;do 5 eexists;repeat split;eauto].
Qed.
Definition amount_shaped {F}(s:state 64 F):Prop:=
(forall v,FLOOKUP(locals s)(strlit "amount")=Some v ->shape_of v=Comb[One;One;One;One]) /\
(forall v,FLOOKUP(locals s)(strlit "h")=Some v ->shape_of v=One) /\
(forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One).
Record changed_copy {F}(hp:word 64)(s u:state 64 F):Prop:=Build_changed_copy
{ copy_names:globals u=globals s;copy_domain:memaddrs u=memaddrs s;YiAj:be u=be s;
YaXN:FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr");
copy_pointer:FLOOKUP(locals u)(strlit "a")=FLOOKUP(locals s)(strlit "a");
copy_amount:FLOOKUP(locals u)(strlit "amount")=FLOOKUP(locals s)(strlit "amount");
copy_hash:FLOOKUP(locals u)(strlit "h")=FLOOKUP(locals s)(strlit "h");
copy_other:forall a,w2n a+8<=w2n hp \/w2n hp+56<=w2n a ->memory u a=memory s a }.
Definition writer_tail(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->
amount_shaped s ->reached T s writer_commit u ->changed_copy hp s u.
Definition point_reach:=Eval vm_compute in Yud getter.
Local Example point_table:forallb(Qax.YaG writer_point(in_list point_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example point_getter:Qax.excludes_site writer_point(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_table:forallb(fun d=>negb(in_list point_reach(fst d))||keeps_key(strlit "empty_code_hash")(in_list point_reach)(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_getter:keeps_key(strlit "empty_code_hash")(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Lemma getter_no_point {F}(s:state 64 F)u:code s=Yi ->reached getter s writer_commit u ->False.
Proof. intros C R;pose proof(Qax.YaT _ _ point_table getter s writer_commit u C point_getter R)as X;vm_compute in X;discriminate X. Qed.
Local Example writer_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Lemma changed_copy_refl {F}hp(s:state 64 F):changed_copy hp s s.
Proof. constructor;reflexivity. Qed.
Lemma changed_copy_trans {F}hp(s t u:state 64 F):changed_copy hp s t ->changed_copy hp t u ->changed_copy hp s u.
Proof. intros[A1 A2 A3 A4 A5 A6 A7 A8][B1 B2 B3 B4 B5 B6 B7 B8];constructor;try congruence;intros a W;rewrite(B8 a W);exact(A8 a W). Qed.
Lemma changed_store {F}(s t:state 64 F)hp off e(W:N):off+W<=56 ->w2n hp+56<=2952790016 ->Ya s(strlit "a")hp ->
(forall w,eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e,s)=(None,t) ->changed_copy hp s t.
Proof.
intros Fit Room Ptr Width Run.
assert(Off:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Address:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w off)])=Some(ValWord(hp+n2w off)%w))by exact(Ybd s _ hp(n2w off)Ptr).
destruct(YLh _ e s t None(hp+n2w off)%w W Address ltac:(change(dimword 64)with 18446744073709551616;lia)Width Run)as(G&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
constructor;[exact G|exact D|exact B| | | | |].
1-4:exact(Ybk _(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e)eq_refl _ _ _ Run Logic.I).
intros a H;apply Keep;unfold Ylw;rewrite Off;lia.
Qed.
Definition copy_reach:=Eval vm_compute in Yud(Yh guestFn_acct_copy).
Definition copy_allow f:=in_list copy_reach f||bool_decide(f=strlit "acct_copy").
Local Example Ykwr:forallb(Qax.YaG writer_point copy_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_root:Qax.excludes_site writer_point copy_allow copy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_no_point {F}(s:state 64 F)u:code s=Yi ->reached copy s writer_commit u ->False.
Proof. intros C R;pose proof(Qax.YaT _ _ Ykwr copy s writer_commit u C copy_root R)as X;vm_compute in X;discriminate X. Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit {F}(s w:state 64 F)addr:
mapped s ->Ya s(strlit "addr")addr ->amount_shaped s ->
(forall en loaded value,reached body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
reached body s writer_commit w ->
exists en loaded value hp next,
reached body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya w(strlit "addr")addr/\Ya w(strlit "a")hp/\fresh_output loaded w hp next/\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Amount Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter/\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs&Args&Lookup&_);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
destruct(QbJ.Yd1 _ _ _ _ _ _ _ _(proj1 writer_callees)Lookup)as(x&E&Name& ->).
injection E as<-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b&ls&rt&En&In)|(b&ls&rt&value&loaded&En&ReadRun&Shape&Ret&AtCopy)].
{ destruct(Arg _ _ _ En)as(-> &_);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> &AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp&Heap&Align&Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var(strlit "a")value(set_locals(locals s)loaded)))
by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var(strlit "a")value(set_locals(locals s)loaded))in*.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied&Copy&Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(Ydcw before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yz)with 2952790016 in Limit;lia).
assert(Shaped:amount_shaped copied).
{ destruct Amount as(Am&Ha&Em).
split;[|split];intros x0 W.
- rewrite(Ybk(strlit "amount")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Am x0 W).
- rewrite(Ybk(strlit "h")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Ha x0 W).
- rewrite NamesCopy,FLOOKUP_UPDATE in W;cbn[set_var set_locals globals]in W.
apply(Em x0);rewrite<-W;symmetry.
exact(Yap(strlit "empty_code_hash")(in_list point_reach)empty_hash_table(getter,set_locals ls(dec_clock s))(proj1 Map)empty_hash_getter _ _ ReadRun). }
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Shaped Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybk(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:Ya w(strlit "a")hp)by(unfold Ya;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(Yab hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+exact OldPtr.
+change(Yo w(Yab hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+exact Al.
+exact Span.
+intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+exact(eq_trans Dm Domain).
+exact(eq_trans By Byte).
+intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+exact High.
- constructor.
+exact OldPtr.
+change(Yo w(Yab hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+exact Al.
+exact Span.
+change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+exact(eq_trans Dm Domain).
+exact(eq_trans By Byte).
+intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
 
Definition other_commit p:=invokes(strlit "modify_state_commit")p&&negb(writer_point p).
Section Pinned.
Context(cacheTag:Ygu).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variables(T:prog 64)(reach:list funname)(unique:prog 64->bool).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qax.excludes_site YkO(no_destroy reach)body=true.
Hypothesis YjUg:forallb(Qax.YaG other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qax.excludes_site other_commit(in_list reach)body=true.
Theorem attempt_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yem d ->reached Yem d body s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->late_run lower body s ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys body s.
Proof.
intros D boot builder Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(YP _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yem d p u ->
FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC boot))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y20 input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y5l input ctxt initial k d D Root)
as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiTe input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiKB s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached body s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Key z/\Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(late_reached _ _ _ _ _ Late At _ _ Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb9 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Yb6 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YZ6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YYJ input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb9 g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).

pose proof(YiKB g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ YeS g bs ca \/
Ye2 g tx 8 20 ca/\Ye2 g bs 72 20 ca).
{ destruct(Ywd bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(YfZ g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(YoN g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(YiTc input ctxt initial k lower Yem d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items ca val ws item kb
D Origin Map Root(Yn _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Yci s g z bs tx(YdZ s s g bs tx E(Yjj s bs tx))
(Y7c input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaT _ _ YjUg body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2:destruct Case as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh0&Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in*.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:Ya u(strlit "addr")ca).
{ pose proof En as(vs' &Args' &Lookup' &_);destruct Here as(_& <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YP _ _(proj1 M)_ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Snap).
pose proof(Yr0 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb9 z u _ _ _ _ _ _(fun X H=>proj1(Yxt z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yak _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(Yak _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiTe input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_&_&Buf&_&_&Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Yci s z u bs tx Snap
(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YKo cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).

assert(ReadTx:Yow tx ca \/Ycb u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
assert(Gap:YtM log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk2 u ws bs item(proj1 Cache)Placed)as(Base&Span).
pose proof(commit_cheap_destroys boot u bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)inner ws item kb ca
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YKX _ _ _ _ _ _ _ Ku))as Cheap.
exact Cheap.
Qed.
Theorem indexed_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
Ya9 boot ws ->w2n(YE bs)+64<=w2n log ->
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d body s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->late_run lower body s ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys body s.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yi)as C.
destruct dispatch_after_init_checked as(Closed&Base&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad Root)as(q&st&Q&Init&From).
pose proof(Yc5 Yd3 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(attempt_writer_destroys sel ws kb input ctxt initial k st s ca lower bs pl rows n bo arr tx log buf msg fence first
D Init(Yn _ _ _ _ _ _ From Rd)U P M Amount I Addr K J Floor Late Seed).
Qed.
End Pinned.
End Qlk.

Module QdPI.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Import QU9 QdLq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


 
Definition Ykws(p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition Ykwt(f:mlstring):bool:=negb(existsb(fun g=>bool_decide(f=strlit g))
["process_withdrawals";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"run_attempt";"main";"verify_stateless_new_payload";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"]).
Example inc_scope:List.forallb(YaG Ykws Ykwt)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrest:=match wb with Seq _ q=>q|_=>panLang.Skip end.
Example wb_shape:wb=Seq Qc1.fresh_tx_call wrest.
Proof. reflexivity. Qed.
Definition wtail:=Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0))).
Example wrest_shape:exists e1 e2,wrest=Dec(strlit "nwd")One e1(Dec(strlit "wd")One e2(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(While withdrawal_guard withdrawal_iteration)wtail))) /\
e1=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]) /\e2=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]).
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Example inc_free:excludes_site Ykws Ykwt Qc1.fresh_tx_call=true/\
excludes_site Ykws Ykwt(While withdrawal_guard withdrawal_iteration)=true/\excludes_site Ykws Ykwt(Yh guestFn_incorporate_tx_into_block)=true/\Ykws withdrawal_merge=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma no_inc {F}(s u:state 64 F)p:code s=Yi ->excludes_site Ykws Ykwt p=true ->reached p s withdrawal_merge u ->False.
Proof. intros C E R;pose proof(YaT _ _ inc_scope p s _ u C E R)as Bad;rewrite(proj2(proj2(proj2 inc_free)))in Bad;discriminate Bad. Qed.
Lemma Ykwu:FLOOKUP Yi(strlit "incorporate_tx_into_block")=Some([],(Yh guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykwv {F}(s u:state 64 F):code s=Yi ->reached wtail s withdrawal_merge u ->u=s.
Proof.
intros C R;destruct(seq_head _ _ _ _ _ R)as[(E&_)|[In|(t&E&Later)]].
- discriminate E.
- destruct(YUu _ _ _ _ _ In)as[(_&E)|(b&ls&rt& (vs&A&L&T) &Deep)];[exact E|exfalso].
rewrite C in L;unfold lookup_code in L;rewrite Ykwu in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
refine(no_inc _ _ _ _(proj1(proj2(proj2 inc_free)))Deep);exact C.
- exfalso;refine(no_inc _ _ _(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq withdrawal_merge panLang.Skip)s) (seq_right_run _ _ _ _ E)))_ Later);vm_compute;reflexivity.
Qed.
Theorem Ykww input ctxt s0 k u lower bo arr pl rows n bs cell nibu en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YiU u ->reached YiU u withdrawal_merge en ->lower<=clock en ->
Ya u(strlit "pl")pl ->
w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->
FLOOKUP(globals u)YaH=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->
w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->
w2n bs+80<=w2n(YE bs) ->
YbP u bo arr pl rows n bs cell ->
exists s idx w buf pins directory floor,reached QG.entry_call start wb s/\reached wb s withdrawal_merge en/\w_bs w=bs/\
withdrawal_tables en bo arr idx w/\system_builder_geometry en(w_bs w)(w_ts w)arr buf floor/\
YaZ en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
Ywb en(w_ts w)pins/\map fst pins=[24;32;48] /\
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\
FLOOKUP(globals en)YaH=Some(ValWord nibu) /\w2n nibu+64<=floor/\w2n YG<=floor.
Proof.
intros D start U P AtCall Path Cut Pl CSp CellBs Nu NibC Spl NibPl BeforeKey CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _ Path);lia).
destruct(YR0 YeaJ YiU start u lower withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
destruct(YUu _ _ _ _ _ Path)as[(E&_)|(pc&ls&sh& (vs&Args&Look&Tick) &R)];[discriminate E|].
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of R with reached _ ?st _ _=>set(s:=st)in*end.
assert(AtBody:reached YiU u wb s).
{ eapply reached_child;[apply reached_root|econstructor;exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact Tick]]]. }
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyP u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&
hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
assert(Csx:code s=Yi)by exact(proj1 Mu).
pose proof(R:reached wb s withdrawal_merge en)as Way;rewrite wb_shape in Way.
destruct(seq_head _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|exfalso;exact(no_inc _ _ _ Csx(proj1 inc_free)In)|].
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(CutM:lower<=clock mid)by(pose proof(YaE _ _ _ _ Rest);lia).
assert(Cut0':lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ New);lia).
destruct(Yg25 start s mid lower bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtI start s mid lower M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhE _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
 
assert(Key:w_buf w=YE bs).
{ assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct withdrawal_key_checks as(BadW&Kw).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q&st&K&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' &Bs' &Sk').
pose proof(YP _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
destruct sys_cut_checks as(_&Kt&Ball&_).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yak _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs')))by(rewrite(proj2(Yak _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(Yn _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yak _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(YkZR _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&G1&Rest1)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ At G1)as A1.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(YkZR _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&G2&Rest2)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ A1 G2)as A2.
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(YkZR _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&G3&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
pose proof(reached_child _ _ _ _ _ _ A2 G3)as A3.
match type of Rest3 with reached _ ?st _ _=>set(b:=st)in*end.
assert(Cbx:code b=Yi)by exact(YP _ _ Csx _ _ A3).
destruct(seq_head _ _ _ _ _ Rest3)as[(E&_)|[In|(en' &Loop&Later)]];[discriminate E|exfalso;exact(no_inc _ _ _ Cbx(proj1(proj2 inc_free))In)|].
assert(Cex:code en'=Yi)by exact(YP _ _ Cbx _ _(reached_child _ _ _ _ _ _(reached_root(Seq(While withdrawal_guard withdrawal_iteration)panLang.Skip)b) (seq_right_run _ _ _ _ Loop))).
pose proof(Ykwv _ _ Cex Later)as<-.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAs mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8d input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(Yn _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaH=Some(ValWord nibu))
by(rewrite(proj2(Yak _ _(proj1 nibble_key_checked)YiU u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YeFy start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0' New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)
as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yap _ _ Fixed(_,s)(YP _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydj Qc1.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YDX mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeDi mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg1s b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y4I bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(MergeSite:reached wb s withdrawal_merge en)by exact R.
pose proof(Yn _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
pose proof Cut as LoopCut.
assert(Complete:Yg1s en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg2G bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)
input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
assert(We:Yg1m suffix stop en bo arr idx w).
{ apply(Yg23 suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye6V en w suffix stop Source)as(pins&Offsets&Pin).
assert(Nib0:FLOOKUP(globals en)YaH=Some(ValWord nibu))
by(rewrite(proj2(Yak _ _(proj1 nibble_key_checked)YiU u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof Complete as((Wen& (Gen&_)) &Cen).
assert(MergeKey:FLOOKUP(globals en)YbA=Some(ValWord keybuf))
by(rewrite(YeCo s en _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
destruct(Y8I en bo arr idx w Wen(YNu input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))
as(KeyId&KeyLow&KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)
by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
exists s,idx,w,keybuf,pins,directory,floor.
split;[exact(Yn _ _ _ _ _ _ Out Site)|split;[exact R|split;[exact(eq_sym Eq)|]]].
refine(conj Wen(conj Geo(conj Gen(conj Pin(conj Offsets(conj Cen(conj Nib0(conj _ _))))))));lia.
Qed.
End QdPI.

Module QdPJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qb2 Qgm QiM Qeb QDi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QJc Qsm Qno QMJ.
Import SourceSemantics.
Import QXT QnR QUr QX5 QiL Qcw Qf7 Qgg Qai Qan QcB Qaj QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYp QX6 Qxb QLb Qcw QW1 Q0h QS0 QVP QVI QWd Qjb Qh8 QeG QdT QbO Qco Qjw QDi Qai Qah Qvp Qag Qa9 QhV Qaug QTs QGN Qar.
Import alignment.
Import Qauk Qh5 Qdf Qe9 Qem Qd7 Qhv QS1.
Theorem Ykwx input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->
reached(Yh guestFn_process_withdrawals)body Ybo en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->
reached Ybo en YbN b ->
reached YbN b YdC x ->reached YdC x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->
YaZ u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywb u(w_ts w)pins ->
YqD u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->
YcM u hp directory segments records zones ->
Ylr u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->
Ycw segments records zones buf 64 ->
Yv1 directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->
exists top more,w2n hp<=w2n top/\Yo4 hp segments records zones more records zones/\
YaZ z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
YqD z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones/\
YcM z top directory more records zones/\
Ylr z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones/\
(forall a,YER(w_ts w)cell pins a ->memory z a=memory u a) /\
YK0 u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ Cs _ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)YbA=Some(ValWord buf)).
{ rewrite(YeCo body u _ Ce Full),<-(YeCo body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaH YsP Ybo=true)Hit));exact Nib. }
destruct(Y8I en bo arr idx w W(YNu input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(YeFA input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
exact(YeDK start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
-
exact Cut.
Qed.
End QdPJ.

Module QdPK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK QRp.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qb2 Qgm QiM Qeb QDi.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QJc Qsm Qno QMJ.
Import SourceSemantics.
Import QXT QnR QUr QX5 QiL Qcw Qf7 Qgg Qai Qan QcB Qaj QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYp QX6 Qxb QLb Qcw QW1 QS0 QVP QVI QWd Qjb Qh8 QeG QdT QbO Qco Qjw QDi Qai Qah Qvp Qag Qa9 QTs QEt QhV QI5 Q0u QGN Qar QUc Qeu Q0g QBU QzS QZY QLL Q0h.
Import alignment.

Import Qu3 QZC Q0v QS1 Q0w QN1 Qb9 Qcj QWG Qaz Qkp Qdf Qe9 Qhv Qem Qd7 Qh5.

Import Qjn QjD Qc5 QN QT QJ Qaf Qax QU Qaa QY Qbl Qaqf QWv QaH Qak Qbx QarT QLL QdT Qbg Qdb QWw QarY QaQ QaW QDi Qaq QZ QaB Qay Qah QhV QI5 Qas9 QaZ QaN Qhm QnM Qjw QFJ Qco Qac QzS QZY QEt QS0 Qds Qoe Qeu QBU QfF Qez QdLu QdPJ.
Open Scope N_scope.
Lemma Ykwy {F} lower root(s:state 64 F)P:
code s=Yi ->YkZx lower root s P(Yv7 YPW) ->
YkZx lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold Yv7 in Reader;apply existsb_exists in Reader as(name&In&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yl fin=Yl en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item);exact(YHX(Yh guestFn_htab_item)eq_refl en fin _(YP _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_memeq);exact(Y0J en fin _(YP _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq);exact(YHX(Yh guestFn_u256_eq)eq_refl en fin _(YP _ _ C _ _ Visit)Ev).
Qed.

Theorem Ykwz input ctxt s0 k body en b first mid w pl rows n bo arr idx buf cell pins nib lower directory floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body Ybo en ->
withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbA=Some(ValWord buf) ->
w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->
w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached Ybo en YbN b ->
Yl b=Yl en ->
reached YbN b(While outer_guard YdC)first ->
Yl first=Yl b ->
evaluate(While outer_guard YdC,first)=(None,mid) ->lower<=clock mid ->
YaZ en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->
Ywb en(w_ts w)pins ->
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->
w2n nib+64<=floor ->w2n YG<=floor ->
Ypz mid/\
YaZ mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Loop Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).

pose proof(YP _ _ C _ _ B)as Cb.


pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybl en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))
as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yx item))by(change(Yan(Yl b)tx 16(Yx item));rewrite B0;exact Slot).
assert(Peer:YSB en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)
by(intros[];reflexivity).
destruct(Y8I en bo arr idx w W
(YNu input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>
YaZ y bs pl rows n bo arr tx log builder/\Ywb y tx pins/\
YSB y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:timed_frame lower YbN b Q YdC).
{ intros x out r It Body Good Time Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDG b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(checked_timed_frame lower YdC x Q Cx(fun _=>false)account_scan_writer(Ykwy lower _ x Q Cx _)ltac:(intros q X;discriminate X)YdC ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Time Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime(Gu&Pu&Present&Cell&Current).
unfold Yv7 in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)
as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Yo4 h parts records zones more rs zs/\
YcM result top directory more rs zs/\Ylr result top bs pl rows n bo arr tx log builder more rs zs/\
YaZ result bs pl rows n bo arr tx log builder/\
YqD result bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YER tx cell pins a ->memory result a=memory u a) /\YK0 u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNu input ctxt s0 k body _ u D Root
(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeDs u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)
as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeDT input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu
(YeDi u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(Ykwx input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)
as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))
by(cbn[YPW map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)YsO).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];
first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|
lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];
cbn[YsO List.In];tauto. }
refine(YeEt start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeFS start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBv x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya7 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye6U u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBi h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeFT h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(timed_frame_loop lower YbN b Q outer_guard YdC Step first mid None Here Loop Logic.I Cut Start)as Out.
destruct Out as(Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypz mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
exact(conj Empty Gm).
Qed.
End QdPK.

Module QdPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ QaE QJ Qaa Qaf Qax Qao Qck Qbk QG Qam QbO Qco QjN Qjw QnM QhV QI5 Qas9 QAV QU QcP QaT Qac QdLq QdM3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Ltac Yh0 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZR _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykx0 {F}(inc st:state 64 F):
code inc=Yi ->reached Ybo inc Ys2 st ->
exists b first z outer,reached Ybo inc YbN b/\
Yl b=Yl inc/\reached YbN b(While outer_guard YdC)first/\Yl first=Yl b/\
evaluate(While outer_guard YdC,first)=(None,z) /\eval z Ye85=Some outer/\st=set_var(strlit "outer")outer z/\reached YbN b Yb3 z.
Proof.
intros Ci Path;destruct site_marks as(_&N1&N2).
destruct(YUu _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ys2=Ybo)in E;rewrite<-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybo inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybo inc YbN b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkZT t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YUu _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ys2=YbN)in E;rewrite<-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbN b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yh0 In4 Enter2. Yh0 In4 Enter2. Yh0 In4 Enter2. Yh0 In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkZT _ _ _ Cf loop_scope In5). }
destruct(YkZR _ _ _ _ _ _ _ In5)as[(E&_)|(outer&Vo&_&In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=Yi)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e&r&Sp&Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_&E)|[In7|(w&Ew&In7)]].
- exact E.
- destruct(YkZS _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite<-Sp in In7;exact(YkZT _ _ _(none_code _(set_var(strlit "outer")outer z)_ Cz Ew)Xr In7). }
exists b,first,z,outer;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|split;[exact Same|refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2]]]]]]].
Qed.
Local Ltac YZ2 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZR _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];
pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem Ykx1 {F}(inc st:state 64 F):
code inc=Yi ->reached Ybo inc YgL st ->
exists b first z,reached Ybo inc YbN b/\
Yl b=Yl inc/\reached YbN b(While outer_guard YdC)first/\Yl first=Yl b/\
evaluate(While outer_guard YdC,first)=(None,z) /\reached YbN b Yb3 z/\reached Yb3 z YgL st.
Proof.
intros Ci Path;destruct scan_site_marks as(_&N1&N2).
destruct(YUu _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(YgL=Ybo)in E;rewrite<-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct scan_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybo inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybo inc YbN b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkaB t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YUu _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(YgL=YbN)in E;rewrite<-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbN b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
YZ2 In4 Enter2. YZ2 In4 Enter2. YZ2 In4 Enter2. YZ2 In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkaB _ _ _ Cf scan_loop_scope In5). }
exists b,first,z;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QdPL.

Module QdPM.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qa2 QdHA Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Import QU9 QdLq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QdIh QdHB Qkx QdPI QdPK QdM3 QI5 QdPL Qaa QFx QdD QbO Qco Qjw Qb1 Qrm QdIV Qao QhV QFJ QLL QdHW QMJ.
Local Opaque evaluate.
Theorem Ykx2 input ctxt s0 k high u inc b first mid:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yf4 start(high+1) ->
reached QG.entry_call start wb u ->reached wb u Ybo inc ->
reached Ybo inc YbN b ->Yl b=Yl inc ->
reached YbN b(While outer_guard YdC)first ->
Yl first=Yl b ->evaluate(While outer_guard YdC,first)=(None,mid) ->high+1<=clock mid ->
Ypz mid/\ exists bs pl rows n bo arr tx log builder,YaZ mid bs pl rows n bo arr tx log builder.
Proof.
intros D start U0 P0 Seeds Txs At Path Build Frame Visit Entry Loop Cut.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3.
pose proof(YaE _ _ _ _ Path)as T4.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkF7 start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(YkAw bb(strlit "process_withdrawals")YiU caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(YaE _ _ _ _(Yac _ _ _ _ R1))as T5.
destruct(Yk8x input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk95 input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiU caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1&_&_&_&_&Sw&Low&Sp&_) &_)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached YiU caller wb(set_locals ls(dec_clock caller))).
{ unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(Ykww input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs
(Yn _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)
as(s&idx&w&buf&pins&directory&floor&Root&To&Eq&W& [KB _ _ Arr Al Hi _] &Group&Pin&Off&Catalog&Nib&NibFloor&SpongeFloor).
destruct(Ykwz input ctxt s0 k s inc b first mid w pl rows n bo arr idx buf cell pins nib high directory floor
D Root To W KB Arr Al Hi Sw ltac:(rewrite Eq;exact Low)Nib NibC Off U0 P0 Build Frame Visit Entry Loop ltac:(lia)Group Pin Catalog NibFloor SpongeFloor)as(E&G).
split;[exact E|do 9 eexists;exact G].
Qed.
End QdPM.

Module QdPN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ QaE QJ Qaa Qaf Qax Qao Qck Qbk QG Qam QbO Qco QjN Qjw QnM QhV QI5 Qas9 QAV QU QcP QaT Qac QdLq QdM3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QdPI QdPL QS0 Qasa.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Example wd_prep_cut:
forallb(cut_entry Ykws prep_mark Yxf)(functions guestAst)=true/\
Ye7 Ykws prep_mark Yxf wb=true/\
Ye7 Ykws prep_mark Yxf Ys2=false/\
YeZ Ykws wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_scan_cut:
forallb(cut_entry Ykws scan_mark Yxf)(functions guestAst)=true/\
Ye7 Ykws scan_mark Yxf wb=true/\
Ye7 Ykws scan_mark Yxf YgL=false/\
YeZ Ykws wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QdPN.

Module QdPO.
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
Import QWw QarY QaQ QaW QDi Qaq QZ QaB Qay Qah QhV QI5 Qas9 QaZ QaN Qhm QnM Qjw QFJ Qac QdLq QQ Qb1 QdLp QeG Qas Qbt Qb9 QaI Qbb Qa5 Qdj.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e/\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yi evaluate.
Lemma Ykx3 {F}(z:state 64 F)outer bs pl rows n bo arr tx log builder:
Ypz z ->YaZ z bs pl rows n bo arr tx log builder ->eval z Ye85=Some outer ->
Ye7n(set_var(strlit "outer")outer z) (strlit "outer")0.
Proof.
intros M(hp&old&fresh&_&_&_&_&_&_&Ts&_&Rows&_& (Items&_) &_)V.
destruct(Ybl z tx tx_rows fresh(Build_record_table 32 20 24 8)Rows ltac:(cbn;tauto))as(pre&r&post&Is&Row).
assert(Rdy:YaB z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct Row as((_&Cell) &_).
destruct M as(tx0&tab&T0& (_&Sl) &Zero).
rewrite Ts in T0;injection T0 as<-.
change(Yj z tx 32=Word(Yx r))in Cell;rewrite Cell in Sl;injection Sl as<-.
destruct Rdy as(_&_&_&_&_&_&_&_&Cases).
assert(Slot:Yan z(Yx r)24(n2w 0)).
{ split;[|exact Zero]. destruct Cases as[(Lay&_)|(pos&next& (( (Lay&_) &_) &_))];
destruct Lay as(_&_&_&_&_&_&_&_&_& (Dom&_) &_);exact Dom. }
assert(Out:outer=ValWord(Yx r)).
{ unfold Ye85 in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as<-;reflexivity. }
subst outer;exists(Yx r),(n2w 0);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|vm_compute;exact(N.le_refl 0)].
Qed.

Lemma Ykx4 {F} (s t:state 64 F)g p q:
eval s g=Some(ValWord(n2w 0)) ->reached(While g p)s q t ->q=While g p.
Proof.
intros Zero Path. enough(q=While g p/\ t=s)by tauto.
induction Path as[|a v c u Path IH Step];[auto|].
destruct IH as[-> ->];inversion Step;subst;match goal with H:eval s g=Some(ValWord ?w) |- _=>
first[constr_eq H Zero;fail 1|rewrite Zero in H;injection H as<-;contradiction]end.
Qed.
Lemma Ykx5 {F}(s t:state 64 F):
Ypz s ->reached Yb3 s YgL t ->False.
Proof.
intros(tx&tab&Ts&Slot&Count)Run;rewrite storage_tail_shape in Run.
destruct(YkZR _ _ _ _ _ _ _ Run)as[(E&_)|(v&Read&_&Prep)];[discriminate E|].
change(eval s(Ye6F "ts" 32)=Some v)in Read;rewrite(Ye6G s "ts" tx 32 tab Ts Slot)in Read;injection Read as<-.
rewrite prep_shape in Prep.
destruct(seq_head _ _ _ _ _ Prep)as[(E&_)|[At|(mid&AssignCap&Tail)]];[discriminate E|apply YkZS in At as(E&_);discriminate E|].
rewrite evaluate_eqn in AssignCap;cbn[Ye80 evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];
assert(O:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold Ye7z in LoadedValue;cbn[eval]in LoadedValue;rewrite(Ybd _ _ _(n2w 24)O)in LoadedValue.
change(mem_load One(tab+n2w 24)%w(memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as<-|discriminate AssignCap].
destruct(seq_head _ _ _ _ _ Tail)as[(E&_)|[At|(last&Reset&Finish)]];[discriminate E|apply YkZS in At as(E&_);discriminate E|].
destruct(seq_head _ _ _ _ _ Finish)as[(E&_)|[At|(x&_&End)]];[discriminate E| |apply from_return_only in End as(E&_);discriminate E].
assert(Zero:eval last outer_guard=Some(ValWord(n2w 0))).
{ rewrite evaluate_eqn in Reset;cbn[Ye81 evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate Reset].
cbn[outer_guard Qas8.Ye7f eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ykx4 _ _ _ _ _ Zero At)as Eq;discriminate Eq.
Qed.
End QdPO.

Module QdPP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc2 QT QN QQ QaE QJ Qaa Qaf Qax Qao Qck Qbk QG Qam QbO Qco QjN Qjw QnM QhV QI5 Qas9 QAV QU QcP QaT Qac QdLq QdM3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QdNI QdPI QS0 Qasa QzS.
Import lemmas.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Definition wd_m(p:prog 64):bool:=match p with
|Seq(panLang.Call _ f[panLang.Load _(Op _[Var Global g;panLang.Const k]);_])_=>bool_decide(f=strlit "htab_union_into" /\ g=strlit "bs" /\ k=n2w 24)
|_=>false end.
Definition wd_sub f:=negb(bool_decide(f=strlit "merge_tx_into_block")) &&negb(bool_decide(f=strlit "incorporate_tx_into_block")) &&Ykwt f.
Example wd_merge_cut:
forallb(cut_entry Ykws wd_m wd_sub)(functions guestAst)=true/\
Ye7 Ykws wd_m wd_sub wb=true/\
Ye7 Ykws wd_m wd_sub merge_program=false/\
forallb(YaG wd_m wd_sub)(functions guestAst)=true/\
excludes_site wd_m wd_sub YbN=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Import Qqu.
Example Ykx6:exists left right,merge_program=Seq left right/\excludes_site wd_m wd_sub left=true/\excludes_site wd_m wd_sub right=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;split;reflexivity]. Qed.
Theorem Ykx7 {F}(inc st:state 64 F):
code inc=Yi ->reached Ybo inc merge_program st ->
exists b t,reached Ybo inc YbN b/\
Yl b=Yl inc/\evaluate(YbN,b)=(None,t) /\
Yl st=Yl t/\clock st<=clock t.
Proof.
intros Ci Path;destruct wd_merge_cut as(_&_&_&Closed&No).
destruct(YUu _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)];[discriminate E|].
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
assert(Enter:reached Ybo inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached Ybo inc YbN b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
assert(Mark:wd_m merge_program=true)by reflexivity.
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
- rewrite E in Mark;discriminate Mark.
- pose proof(YaT _ _ Closed _ _ _ _ Cb No In3);congruence.
- exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|]]].
pose proof(none_code _ _ _ Cb Et)as Ct.
destruct(seq_head _ _ _ _ _ Later)as[(E&_)|[Next|(last&El&End)]].
+rewrite E in Mark;discriminate Mark.
+destruct(YUu _ _ _ _ _ Next)as[(E&_)|(p&ls' &rt' & (vals&_&Look&_) &Edge)];[discriminate E|].
assert(Ep:p=merge_program).
{ unfold lookup_code in Look;rewrite Ct,merge_root_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _;reflexivity|discriminate Look]. }
assert(Ce:code(set_locals ls'(dec_clock t))=Yi)by exact Ct.
destruct Ykx6 as(l&r&Eq&X&Y).
rewrite Ep in Edge;rewrite Eq in Edge at 1.
destruct(seq_head _ _ _ _ _ Edge)as[(_& ->)|[Left|(m&Run&Right)]].
*split;[reflexivity|cbn[set_locals dec_clock set_clock clock];lia].
*pose proof(YaT _ _ Closed _ _ _ _ Ce X Left);congruence.
*pose proof(YaT _ _ Closed _ _ _ _(none_code _ _ _ Ce Run)Y Right);congruence.
+pose proof(YaT _ _ Closed(panLang.Return(panLang.Const(n2w 0)))_ _ _(none_code _ _ _ Ct El)eq_refl End);congruence.
Qed.
End QdPP.

Module QdPQ.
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
Import QWw QarY QaQ QaW QDi Qaq QZ QaB Qay Qah QhV QI5 Qas9 QaZ QaN Qhm QnM Qjw QFJ Qac QdLq QQ Qb1 QdLp QeG Qas Qbt Qb9 QaI Qbb Qa5 Qdj.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e/\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yi evaluate.

Import Qvw Qaz QgE Qbs Qcl QaI Qcr Qf3 Q2G.
 
Definition Ykx8(bs:word 64):word 64:=n2w(w2n(YE bs)-64).
Theorem Ykx9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder:
YaZ s bs pl rows n bo arr tx log builder ->
exists hp old fresh,Yhz s hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)
bs tx(Ykx8 bs)old fresh/\ List.Forall2(YaR s tx)tx_rows fresh/\
(forall r,List.In r fresh ->YaB s hp r).
Proof.
intros(hp&old&fresh&Ptr&Al&Lim&_&_&Bs&Ts&Old&Tx&Nd&Group&Fit).
set(owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx)in*.
assert(Key:owns(YE bs)64)by(left;right;right;right;left;left;left;split;reflexivity).
destruct(Fit _ _ Key)as(Lo&_&Hi).
assert(End:w2n(Ykx8 bs)+128=w2n(YE bs)+64).
{ unfold Ykx8;rewrite w2n_n2w,N.mod_small;[lia|change(w2n(YE bs)-64<2^64);pose proof(w2n_lt(YE bs))as Bound;change(w2n(YE bs)<2^64)in Bound;lia]. }
exists hp,old,fresh;split.
2:{ split;[exact Tx|intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_intror R))))]. }
unfold Yhz;split;[exact Ptr|];split;[exact Al|];split;[exact Lim|];split;[exact Bs|];split;[exact Ts|];split;[exact Old|].
split.
- intros spec In;destruct(Ybl s tx tx_rows fresh spec Tx In)as(pre&r&post&Is&Row).
exists r;split;[rewrite Is;apply List.in_or_app;right;left;reflexivity|exact Row].
- split;[intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_introl R))))|].
split;[exact(Y3Y s hp owns _ Group)|];split;[exact Nd|];split.
+intros q In b len c k(-> & ->)Seg;unfold Yc6;rewrite End.
replace(w2n(YE bs)+64-w2n(YE bs))with 64 by lia.
exact(proj2(proj1 Group q In)_ _ _ _ Key Seg).
+split;[exact Fit|];split;[exact Lo|];split;[lia|];split;[lia|].
split;[left;left|right];split;reflexivity.
Qed.
End QdPQ.

Module QdPR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qaqf QWv QaH QDi Qak Qbx QLL QdNI.
Definition YkxA(p:prog 64):bool:=match p with
|Dec k _(panLang.Load One(Op _[Var Local j;_]))_=>bool_decide(k=strlit "cap" /\j=strlit "outer")
|_=>false end.
Example outer_cap_closed:forallb(YaG YkxA Ye1f)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Selected.
Variable site:prog 64.
Hypothesis selected:YkxA site=true.
Lemma YkxB {F}(s dest:state 64 F)p q:reached(Seq p q)s site dest ->
code s=Yi ->excludes_site YkxA Ye1f p=true ->exists t,reached(Seq p q)s q t/\reached q t site dest.
Proof.
intros R C Closed;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[exfalso;pose proof selected as Mark;rewrite<-Bad in Mark;discriminate Mark|].
inversion E;subst.
- pose proof(YaT _ _ outer_cap_closed _ _ _ _ C Closed Rest)as Bad;rewrite selected in Bad;discriminate Bad.
- exists t;split;[eapply reached_child;[apply reached_root|exact E]|exact Rest].
Qed.
Lemma YkxC {F}(s dest:state 64 F)name sh e q:reached(Dec name sh e q)s site dest ->YkxA(Dec name sh e q)=false ->
exists v,eval s e=Some v/\reached q(set_var name v s)site dest.
Proof.
intros R No;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[exfalso;pose proof selected as Mark;rewrite<-Bad,No in Mark;discriminate Mark|].
inversion E;subst;eauto.
Qed.
Theorem YkxD {F}(s dest:state 64 F):
code s=Yi ->(forall st,reached body s YR2 st ->Ypz st) ->
site=merge_stage ->reached body s site dest ->forall cap,eval dest(panLang.Load One(Op asm.Add[Var Local(strlit "outer");panLang.Const(n2w 24)]))=Some cap ->cap=ValWord(n2w 0).
Proof.
intros C Zero Same R;assert(Start:reached body s body s)by(apply reached_root).
do 5(let middle:=fresh "middle" in destruct(YkxB _ _ _ _ R(YP _ _ C _ _ Start)eq_refl)as(middle&To&Rest);
pose proof(Yn _ _ _ _ _ _ Start To)as Next;clear R To Start;rename Next into Start,Rest into R).
destruct(Zero _ Start)as(ts&tab&Ts&Slot&Count).
destruct(YkxC _ _ _ _ _ _ R eq_refl)as(v&Read&A).
lazymatch type of Start with reached _ _ _ ?st=>change(eval st(Ye6F "ts" 32)=Some v)in Read end.
rewrite(Ye6G _ "ts" ts 32 tab Ts Slot)in Read;injection Read as<-.
destruct(YkxC _ _ _ _ _ _ A eq_refl)as(b&_&B).
intros cap LoadedValue.
rewrite Same in B.
destruct(Ya2 _ _ _ _ B)as[(_& <-)|(piece&u&E&Into)].
2:{ exfalso;pose proof(reached_child _ _ _ _ _ _(reached_root _ _)E)as Visit.
assert(Cu:code u=Yi)by(eapply YP;[|exact Visit];exact(YP _ _ C _ _ Start)).
inversion E;subst;lazymatch type of Into with reached ?p _ _ _=>pose proof(YaT _ _ outer_cap_closed p _ _ _ Cu eq_refl Into)as Bad;discriminate Bad end. }
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with Ya ?st _ _=>change(mem_load One(tab+(n2w 24+n2w 0))%w(memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
reflexivity.
Qed.
End Selected.
Theorem YkxE {F}(s:state 64 F):
code s=Yi ->(forall st,reached body s YR2 st ->Ypz st) ->outer_entries s 0.
Proof.
intros C Zero u v R Read;exists(n2w 0);split;[exact(YkxD merge_stage eq_refl s u C Zero eq_refl R v Read)|reflexivity].
Qed.
End QdPR.

Module QdPS.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpR QmP Qb5y QoG QMx Qcc Qn1 Qaq Qas QY Qad QJ Qaf QQ Qab Qaa Qai Qam QLK Qb0 Qac Qae QUV QiK QIW Qdw Qfe Qb5 Qlz Qaz Qfx QgE Qa7 Q6V QN QT QxN QqU Qvb QRF QjY Qc1 QEV QmK Qv9 Qea QaY Qlr Qdb Qxr QG Qbr QaM Qay Qbo QeD.
Import finite_map.
Import string.
Import mlstring.
Import QIb QaV Qbh Qau Qaj QSE Qlz Qa5 Qio QzS QbO QoG Qco Qag QcD QPo QsX Qcj Qb9 Qb2 Qaq Qbb Qbd Qaz QaH Qae QZ QaQ Qas Qb5y QgE QU QJ Qay Qeu QfF QdT.
Import alignment.
Import Qb61 Qaw8 QVD QaI Qbg QPo QsX.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0 Qku Qmu Qmv QY QaH.

Import Qbo Qih Qa0 Qn9 Qaq Qb2 Quz Qvy QWO QWl QaN3 QlO Qjn QfV QjO Qak Qdh QX9 Qb62 QoK Qbt QAS QKv QaW Qah Qa9 Qc8 Qb61 QbA Qa5 Qas Qbd QaQ QaY QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvw Qb8o Qb8q Qb8r Qb8s Qb8p QawP QawM Q3f QWv Qvy Quz QfF QbD QawK QawJ QF2.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qb8t Qb8u Qmn QoX QbC.

Import Qb8v.

Import Qb8w QLL QdEe QZ QarT.
Theorem YkxF {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec ow:
mapped initial ->reached QG.entry_call initial(YAc off)s ->
List.In bspec(block_rows++[YaF]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->
Yhz s hp owns bs ts arr old others ->(Yj s ts 32=panSem.Word ow/\Yj s ow 24=panSem.Word(n2w 0)) ->
evaluate(YAc off,s)=(None,t) ->
exists h old',w2n hp<=w2n h/\Yhz t h owns bs ts arr old' others/\(Yj t ts 32=panSem.Word ow/\Yj t ow 24=panSem.Word(n2w 0)).
Proof.
intros M At Ib Ob It Ot Wd Off T(Co&Zero)Run.
destruct(Yf53 initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)
as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).

set(peers:=pre++post++others).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yx qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++YdA dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(Yf4s s t hp owns bs ts arr old others peers ts 72 32 T OT ltac:(lia)Keep);exact Co|].
pose proof(YjyH s hp qt(proj1(proj1 Grp qt(List.in_or_app _ _ _(or_intror Iqt)))))as(_&Bound).
rewrite<-Aqt in Zero|-*;unfold Yj in Zero|-*.
erewrite Keep;[exact Zero|right;exists qt;split;[unfold peers;rewrite !List.in_app_iff;tauto|exact(header_segment qt)]|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Import QdPR QdNI Qbl Qax.
Theorem YkxG {F}(initial x:state 64 F)hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial merge_program x ->Yhz x hp owns bs ts arr old others ->
Ypz x ->outer_entries x 0.
Proof.
intros M A0 T0(ts' &ow&Ts' & (Dom&Ptr) &Zero).
pose proof T0 as(_&_&_&_&Ts&_);rewrite Ts in Ts';injection Ts' as<-.
assert(F0:Yj x ts 32=panSem.Word ow/\Yj x ow 24=panSem.Word(n2w 0))by auto.
apply YkxE;[exact(YP _ _(proj1 M)_ _ A0)|].
intros dest D0.
destruct(Ye6J _ _ _ _ D0(YP _ _(proj1 M)_ _ A0)eq_refl)as(u1&R1&To1&D1).
assert(V1:reached QG.entry_call initial(YAc 24)x)by(eapply reached_child;[exact A0|apply seq_left_run]).
destruct(YkxF initial _ _ _ owns bs ts arr _ others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)ow
M V1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(Yn _ _ _ _ _ _ A0 To1)as A1.
destruct(Ye6J _ _ _ _ D1(YP _ _(proj1 M)_ _ A1)eq_refl)as(u2&R2&To2&D2).
assert(V2:reached QG.entry_call initial(YAc 8)u1)by(eapply reached_child;[exact A1|apply seq_left_run]).
destruct(YkxF initial _ _ _ owns bs ts arr _ others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)ow
M V2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(Yn _ _ _ _ _ _ A1 To2)as A2.
destruct(Ye6J _ _ _ _ D2(YP _ _(proj1 M)_ _ A2)eq_refl)as(u3&R3&To3&D3).
assert(V3:reached QG.entry_call initial(YAc 40)u2)by(eapply reached_child;[exact A2|apply seq_left_run]).
destruct(YkxF initial _ _ _ owns bs ts arr _ others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)ow
M V3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(Yn _ _ _ _ _ _ A2 To3)as A3.
destruct(Ye6J _ _ _ _ D3(YP _ _(proj1 M)_ _ A3)eq_refl)as(u4&R4&To4&D4).
assert(V4:reached QG.entry_call initial(YAc 16)u3)by(eapply reached_child;[exact A3|apply seq_left_run]).
destruct(YkxF initial _ _ _ owns bs ts arr _ others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)ow
M V4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(Yn _ _ _ _ _ _ A3 To4)as A4.
destruct(Ye6J _ _ _ _ D4(YP _ _(proj1 M)_ _ A4)eq_refl)as(u5&R5&To5&D5).
assert(V5:reached QG.entry_call initial(YAc 48)u4)by(eapply reached_child;[exact A4|apply seq_left_run]).
destruct(YkxF initial _ _ _ owns bs ts arr _ others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)ow
M V5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
pose proof(Yn _ _ _ _ _ _ A4 To5)as A5.
destruct(Ya2 _ _ _ _ D5)as[(_& <-)|(p&u&E&Rest)].
- exists ts,ow;split;[exact(proj1(proj2(proj2(proj2(proj2 T5)))))|].
split;[split;[rewrite(YbD _ _ _ _(Yn _ _ _ _ _ _ To1(Yn _ _ _ _ _ _ To2(Yn _ _ _ _ _ _ To3(Yn _ _ _ _ _ _ To4 To5)))));exact Dom|exact(proj1 F5)]|exact(proj2 F5)].
- inversion E;subst;pose proof(YaT _ _(proj1 storage_decl_checks)_ _ _ _(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ A5 E)) (proj2 storage_decl_checks)Rest)as Bad;discriminate Bad.
Qed.
End QdPS.

Module QdPT.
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
Import QWw QarY QaQ QaW QDi Qaq QZ QaB Qay Qah QhV QI5 Qas9 QaZ QaN Qhm QnM Qjw QFJ Qac QdLq QQ Qb1 QdLp QeG Qas Qbt Qb9 QaI Qbb Qa5 Qdj.

Local Opaque Yi evaluate.

Import Qvw Qaz QgE Qbs Qcl QaI Qcr Qf3 Q2G QdPQ QdPS QdNI QdNK QG Qc9 Qab.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:
mapped initial ->reached QG.entry_call initial merge_program x ->
YaZ x bs pl rows n bo arr tx log builder ->Ypz x ->
YbL x merge_program 812197114648575819775.
Proof.
intros M A Tables Empty.
destruct(Ykx9 x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(YkxG initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(Ykmh initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QdPT.

Module QdPU.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QF2 Qbf QU QY Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb QaB QaY QrM QaC QaO Qae QaK QAE QH3 Qth QarH Qas QtN QbA Qbb Qck QaT Qax Qao QcP QkU QaCw ProtectedGlobal Qah QrR QbBQ Qaz2 QbBP Qaz1 Qat QaE Qab QbE.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qo8 QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B Q9D QiJ QdMM QSw QkJ QdMN QTQ QEM QyV QdMO QdMW QdLt QdMX QdMY Qfm Qoq Qlh QnU Qqf.
Open Scope N_scope.
Import Qb0 Qi0 QdMX QdMZ QdMa QmV Qbi Qqf Qaa QbS QhA Qo8 Quc QaX QG.
Import QU QcK QaP QQ Qzh QSZ QdM4 QkU QbBR QaC Qaz1 Qaz2 QbBP ProtectedGlobal QbW Qat QaE Qc7 QbK QcV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy QF2 QbD QVj Quz QgB QaN QcWn Qak QZ.

Import QPj QtP QpD Qc9 Qll QxH QdY QcK QaP Qa6q Qdl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QXb Quz QDi Qaaj QVj.
Theorem YkxH {F}(s:state 64 F)bo arr idx w addr:
mapped s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "addr")addr ->
Qc9.YbL s(Yh guestFn_destroy_storage)8000000000000.
Proof.
intros M W A.
destruct(Yd4d _ _ _ _ _ W)as(tx&tab&Ts& (_&Slot) &Root).
apply(Ykhu s 0 M);[|vm_compute;reflexivity].
exists tx,tab,addr;exact(conj Ts(conj Slot(conj A(or_introl Root)))).
Qed.
End QdPU.

Module QdPV.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QdPU QdLq QjF Qlk Quf Qax Qaf Qaa Qci Qc9.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Definition YkxI f:=in_list YjVH f&&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
Example wd_closed:forallb(YaG YkO YkxI)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_no {F} p(s t:state 64 F):code s=Yi ->excludes_site YkO YkxI p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaT _ _ wd_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Theorem YkxJ {F}(s e:state 64 F)bo arr idx w addr val:
mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
reached commit s clear_storage e ->
Qc9.YbL e clear_storage 8000000000000.
Proof.
intros M S Lo Hi A V Run.
destruct(Yklh _ _(proj1 M)Run)as(key&Key).
refine(YkxH e bo arr idx w key(path_mapped _ _ _ _ M Run)_ Key).
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Lft|(u&Write&Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
pose proof(Yd4m s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _=>
destruct(step_call key0 sh0 f0 xs0 tail0 u YkO clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)
as[(body&ls&rt&Ent&At)|(pc&ls&sh&v&mid& (vs&Args&L&_) &Call&_&_&Tail)]end.
{ pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yh guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Yd4f bo arr idx w u b Mem G D B U)).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad&_)|[Test|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YQ _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad&_)|(q&x&Edge&Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YUu _ _ _ _ _ Later)as[(Bad&_)|(body&ls1&rt&Ent&At)];[discriminate Bad|].
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq;change(body=Yh guestFn_destroy_account)in Eq;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad&_)|[First|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YQ _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YUu _ _ _ _ _ First)as[(Bad&_)|(bb&ls2&rt2&Ent2&At2)];[discriminate Bad|].
destruct(Yklf(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> &_).
destruct(YjVF(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_& ->).
exact Up.
Qed.
End QdPV.

Module QdPW.
Import QcR QbO1 Qar QbR.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB QYj Qcmk Qcml.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QdPV Qlk QjF QOo Q21 QXb Qbp QRD Qao Quf Qax Qci Qaa Qc9 QaT.
Local Abbreviation getter:=(Yh guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:=
(forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
forall x,reached credit_body s writer_commit x ->
exists en loaded value hp next,
reached credit_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya x(strlit "addr")addr/\Ya x(strlit "a")hp/\fresh_output loaded x hp next/\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in Yud credit_body.
Example wd_paths:
forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy wd_reach))(functions guestAst)=true/\
excludes_site YkO(no_destroy wd_reach)credit_body=true/\
forallb(YaG other_commit(in_list wd_reach))(functions guestAst)=true/\
excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
wd_writer_ready s ca ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out
(Yn _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run(N.le_0_l _)). }
destruct wd_paths as(Cl&Cr&Sites&Root).
refine(cheap_through[strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaT _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QGf.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz).
{ intros g z val V E Arg Get.
destruct(proj1(Read g z val V E Arg Get))as(ptr&aa&dd&ee&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Ready Pos x Ac)as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh&Frame).
set(u:=set_locals ls0(dec_clock x))in*.
assert(A:Ya u(strlit "addr")ca/\Ya u(strlit "a")hp).
{ pose proof En as(vs' &Args' &Lookup' &_);destruct Here as(_& <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YP _ _(proj1 M)_ _ Ac),wd_call in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(Yd4N z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
apply(N.le_trans j 8000000000000);[|apply N.le_add_r].
exact(YkxJ u e bo arr idx w ca hp(path_mapped _ _ _ _ M At)
(YAs x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdPW.

Module QdPX.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import QfI Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Definition account_reach:=Eval vm_compute in Yud commit++(strlit "modify_state_commit"::Yud(Yh guestFn_create_ether)).
Local Example commit_point_table:forallb(Qax.YaG writer_point(in_list account_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_tail:writer_tail(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&Later)];[apply changed_copy_refl|exfalso].
pose proof(Qax.YaT _ _ commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>exact(Qci.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.
Lemma store_tail off W e T:off+W<=56 ->(forall F(s:state 64 F)w,amount_shaped s ->eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->
writer_tail T ->writer_tail(Seq(Store(field off)e)T).
Proof.
intros Fit Width Tail F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&Run&In)].
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
- pose proof(changed_store s m hp off e W Fit Room Ptr(fun w=>Width F s w Shape)Run)as C.
refine(changed_copy_trans hp s m u C(Tail F m u hp(YQ _ _ _ _ Run M)_ Room _ In)).
+unfold Ya;rewrite(copy_pointer _ _ _ C);exact Ptr.
+destruct Shape as(A&B&D);split;[|split];intros v V;[rewrite(copy_amount _ _ _ C)in V;exact(A v V)|rewrite(copy_hash _ _ _ C)in V;exact(B v V)|rewrite(copy_names _ _ _ C)in V;exact(D v V)].
Qed.
Lemma flat_width(v:panSem.v 64)sh:shape_of v=sh ->sh=One \/sh=Comb[One;One;One;One] ->8*N.of_nat(length(flatten v))<=match sh with One=>8|_=>32 end.
Proof.
intros E K;assert(L:N.of_nat(length(flatten v))=size_of_shape sh).
{ rewrite<-LENGTH_length,<-E;apply length_flatten_eq_size_of_shape;rewrite E;destruct K as[->| ->];reflexivity. }
rewrite L;destruct K as[->| ->];vm_compute;discriminate.
Qed.
Lemma balance_tail:writer_tail(Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish)).
Proof.
refine(store_tail 8 32 _ _ ltac:(lia)_ finish_tail);intros F s w(A&_)E.
exact(flat_width w _(A w E)(or_intror eq_refl)).
Qed.
Lemma nonce_tail:writer_tail(Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish)).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_ finish_tail);intros F s w _ E.
cbn[eval extra.OPT_MMAP]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate E end;try(injection E as<-;cbn;lia).
Qed.
Lemma hash_tail:writer_tail(Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish)).
Proof.
refine(store_tail 48 8 _ _ ltac:(lia)_ finish_tail);intros F s w(_&A&_)E.
exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma cleared_tail:writer_tail(Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish))).
Proof.
refine(store_tail 0 8 _ _ ltac:(lia)_(store_tail 48 8 _ _ ltac:(lia)_ finish_tail)).
- intros F s w _ E;cbn[eval]in E;injection E as<-;cbn;lia.
- intros F s w(_&_&A)E;exact(flat_width w _(A w E)(or_introl eq_refl)).
Qed.
Lemma nb_store {F}(s t:state 64 F)hp v:w2n hp+56<=2952790016 ->Ya s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
evaluate(Store(field 8)(Var Local(strlit "nb")),s)=(None,t) ->changed_copy hp s t.
Proof.
intros Room Ptr Nb Sh Run;refine(changed_store s t hp 8 _ 32 ltac:(lia)Room Ptr _ Run).
intros w E;change(FLOOKUP(locals s)(strlit "nb")=Some w)in E;rewrite Nb in E;injection E as<-;exact(flat_width v _ Sh(or_intror eq_refl)).
Qed.
Lemma create_tail:writer_tail(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b&ls&rt&En&In)|(b&ls&rt&v&m&En&Run&Sh&_&In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qax.Yeq _ _ commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(Qax.YaT _ _ commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(@Yta F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in*.
assert(Mx:mapped x)by exact(YQ _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2&Run2&I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E]. }
assert(Px:Ya x(strlit "a")hp)by(unfold Ya;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(finish_tail F m2 u hp(YQ _ _ _ _ Run2 Mx)_ Room _ I2)).
+unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
+destruct Shape as(A1&B1&D1);split;[|split];intros w V;[rewrite(copy_amount _ _ _ C3)in V;exact(A1 w V)|rewrite(copy_hash _ _ _ C3)in V;exact(B1 w V)|rewrite(copy_names _ _ _ C3)in V;exact(D1 w V)].
Qed.
 
Definition nonce_rest:prog 64:=Seq(Store(field 0)(Op asm.Add[panLang.Load One(field 0);Const(n2w 1)]))(Seq writer_commit finish).
Example nonce_through:forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy account_reach))(functions guestAst)=true/\
Qax.excludes_site YkO(no_destroy account_reach)(writer_body nonce_rest)=true/\
forallb(Qax.YaG other_commit(in_list account_reach))(functions guestAst)=true/\
Qax.excludes_site other_commit(in_list account_reach)(writer_body nonce_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition nonce_pinned_destroys cacheTag:=indexed_writer_destroys cacheTag nonce_rest account_reach(fun _=>false)nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through))).
Example nonce_body:Yh guestFn_increment_nonce=writer_body nonce_rest.
Proof. reflexivity. Qed.
Definition balance_rest:prog 64:=Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish).






Definition create_rest:prog 64:=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish)).
Example create_through:forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy account_reach))(functions guestAst)=true/\
Qax.excludes_site YkO(no_destroy account_reach)(writer_body create_rest)=true/\
forallb(Qax.YaG other_commit(in_list account_reach))(functions guestAst)=true/\
Qax.excludes_site other_commit(in_list account_reach)(writer_body create_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example create_body:Yh guestFn_create_ether=writer_body create_rest.
Proof. reflexivity. Qed.
Definition code_rest:prog 64:=Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish).
Example code_through:forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy account_reach))(functions guestAst)=true/\
Qax.excludes_site YkO(no_destroy account_reach)(writer_body code_rest)=true/\
forallb(Qax.YaG other_commit(in_list account_reach))(functions guestAst)=true/\
Qax.excludes_site other_commit(in_list account_reach)(writer_body code_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Definition cleared_rest:prog 64:=Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish)).
Example cleared_through:forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy account_reach))(functions guestAst)=true/\
Qax.excludes_site YkO(no_destroy account_reach)(writer_body cleared_rest)=true/\
forallb(Qax.YaG other_commit(in_list account_reach))(functions guestAst)=true/\
Qax.excludes_site other_commit(in_list account_reach)(writer_body cleared_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QdPX.

Module QdPY.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import QfI Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QdPX.
 
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation copy:=(Y89(strlit "a")).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YkxK(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->
reached T s writer_commit u ->changed_copy hp s u.


Lemma YkxL:YkxK(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&Later)];[apply changed_copy_refl|exfalso].
pose proof(Qax.YaT _ _ QdPX.commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>exact(Qci.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.
Lemma YkxM:YkxK(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b&ls&rt&En&In)|(b&ls&rt&v&m&En&Run&Sh&_&In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qax.Yeq _ _ QdPX.commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(Qax.YaT _ _ QdPX.commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yi)by exact(proj1 M).
pose proof(@Yta F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(x:=set_var(strlit "nb")v(set_locals(locals s)m))in*.
assert(Mx:mapped x)by exact(YQ _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s)))).
assert(C0:changed_copy hp s x).
{ constructor.
- exact(f_equal snd Pure).
- exact D.
- exact B.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun p=>fst p a)Pure). }
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl In)as[I2|(m2&Run2&I2)].
{ exfalso;destruct(reached_step _ _ _ _ I2)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E]. }
assert(Px:Ya x(strlit "a")hp)by(unfold Ya;rewrite(copy_pointer _ _ _ C0);exact Ptr).
assert(Nb:FLOOKUP(locals x)(strlit "nb")=Some v)by(unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(nb_store x m2 hp v Room Px Nb Sh Run2)as C2.
pose proof(changed_copy_trans hp s x m2 C0 C2)as C3.
refine(changed_copy_trans hp s m2 u C3(YkxL F m2 u hp(YQ _ _ _ _ Run2 Mx)_ Room I2)).
unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:YkxK T.
Local Abbreviation body:=(writer_body T).
Theorem YkxN {F}(s w:state 64 F)addr:
mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
reached body s writer_commit w ->
exists en loaded value hp next,
reached body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya w(strlit "addr")addr/\Ya w(strlit "a")hp/\fresh_output loaded w hp next/\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter/\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs&Args&Lookup&_);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
destruct(QbJ.Yd1 _ _ _ _ _ _ _ _(proj1 Qlk.writer_callees)Lookup)as(x&E&Name& ->).
injection E as<-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b&ls&rt&En&In)|(b&ls&rt&value&loaded&En&ReadRun&Shape&Ret&AtCopy)].
{ destruct(Arg _ _ _ En)as(-> &_);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> &AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp&Heap&Align&Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var(strlit "a")value(set_locals(locals s)loaded)))
by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var(strlit "a")value(set_locals(locals s)loaded))in*.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied&Copy&Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(Ydcw before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yz)with 2952790016 in Limit;lia).
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybk(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr. }
assert(Account:Ya w(strlit "a")hp)by(unfold Ya;rewrite Lp;exact Ptr).
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
assert(High:forall a,2952790016<=w2n a ->memory w a=memory before a).
{ intros a Sa;rewrite(Other a)by(right;lia);exact(HighCopy a Sa). }
exists(set_locals ls(dec_clock s)),loaded,value,hp,(Yab hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj AddrIn(conj ReadRun(conj Address(conj Account(conj _ _))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+exact OldPtr.
+change(Yo w(Yab hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+exact Al.
+exact Span.
+intros key Ne;change(FLOOKUP(globals w)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+exact(eq_trans Dm Domain).
+exact(eq_trans By Byte).
+intros a _ Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
+exact High.
- constructor.
+exact OldPtr.
+change(Yo w(Yab hp(n2w 56)));unfold Yo;rewrite Names;exact Next.
+exact Al.
+exact Span.
+change(FLOOKUP(globals w)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+change(FLOOKUP(globals w)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+exact(eq_trans Dm Domain).
+exact(eq_trans By Byte).
+intros a Below;change(memory w a=memory before a);rewrite(Other a)by(left;exact Below);exact(Older a Below).
Qed.
End Path.
 
Definition YkxO {F}:=@YkxN create_rest YkxM F.
End QdPY.

Module QdPZ.
Import QcR QbO1 Qar QbR.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB QYj Qcmk Qcml.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QdPV Qlk QjF QOo Q21 QXb Qbp QRD Qao Quf Qax Qci Qaa Qc9 QaT.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QdPW QdPY.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(YkxO s x ca M Akey Pos R).
Qed.
End QdPZ.

Module QdPa.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QYj Qcmk Qcml QdPZ QjF QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygp rows(n2w j)44) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs&Args&L&Tick).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybd s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch goal with|- cheap_destroys _ ?e=>set(en:=e)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzk;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QdPa.

Module QdPb.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QYj Qcmk Qcml QdPZ QjF QJ QdPa Qa2 Qoo Qel Qbg Qci.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,
QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Run))as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))as C.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad&_)|(raw&V&B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yus s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad&_)|(amt&_&B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YOg _ _=>set(b:=YOg)in*end.
destruct(Qel.YmY _ _ _ _ _ _ _ _ B2)as[(Bad&_)|(pc&ls&rt&val&mid& (vs&Args&Look&_) &Get&_&Tail)];[discriminate Bad|].
assert(Cb:code b=Yi)by exact C.
rewrite Cb in Look;pose proof(YbQ 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(Qel.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Left|(last&_&Right)]];[discriminate Bad| |pose proof(Qci.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qel.YGK _ _ _ _ _ _ Left)as(_& ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdPb.

Module QdPc.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QagN Qcmn Qcmj QbNx QbNv Qauo Qaad Qgm QDi Qai QG Qaf QbV Qaj Qay Qaak QY QZ Qak QgO QRg QAa QaK QgB.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcmo QbOC QasJ Qhm QiQ Qa0 QdY QaN QaIk Qds Qaa QYj Qcmk Qcml QdPZ QjF QJ QdPa Qa2 Qoo Qel Qbg Qci QdPb Q0C QdNJ.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yas out(While withdrawal_guard withdrawal_iteration)x/\
withdrawal_complete_tables_layout x bo arr idx w/\Ya x(strlit "wd")rows/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site&W&Rows&Nw&j&Iw&Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yc7p s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(YkmF _ _ _ I _ _ Base Step Run)as[(Bad&_)|(s&flag& (Site&W&Rows&Nw&j&Iw&Bound) &G&Nz&Tick&Lex)];[discriminate Bad|].
pose proof(Yc7p s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QdPc.

Module QdPd.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Import QU9 QdLq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QdPI QdPc QdPb Qa2 Qoo Qel Qci Qg6 QbOC.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start YiU u ->reached YiU u wb s ->
Yl s=Yl u ->Ya s(strlit "pl")pl ->YbP u bo arr pl rows n bs cell ->YcG u bs ->
lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YR0 YeaJ YiU start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyP u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&
hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Csx:code s=Yi)by exact(YP _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(Qel.lreach_seq _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|apply Qel.YGK in In as(Bad&_);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg25 start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtI start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhE _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(Qoo.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in*end.
destruct(Qel.lreach_seq _ _ _ _ _ Rest3)as[(E&_)|[In|(last&_&Later)]];[discriminate E| |pose proof(Qci.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAs mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8d input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:YiwQ b w).
{ apply(Ynh mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(Yiwa s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Ynh u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)In).
Qed.
End QdPd.

Module QdPe.
Import QagW.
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
Import Qex Qa1 QaD5 QdI QiZ Qay QcX Qgv Qfo QPr Q6M.
Import Parameters.

Import Qa8A Qafy Qa88 Qa0 QPr Q6M Qafz Qag0 Qeg QaD Qag3 Qag2 QaD3 Qxd.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag4 Qds QaP Qay QaZ Qak.
Import ast.
Import Qad Qag5 QaI3 QaS2 Qae QaI1 QyZ QfE Qcb QaO Qa1 Qag QqY Qag6 QlJ Qah Qj2 Qag7 Qm2 Qag8 QagZ.

Import Qaga Qcq1 Qcq3 Qcpu Qcq0 Qcpx.


Import Qcq4 Qcpt Qcps QdMm Qay.


Import Qa2 QJ Qaw QagZ Qaga.


Import Qck Qax QQO QdPI QbOC.
Local Abbreviation enc:=(Yh guestFn_process_withdrawals).
Local Abbreviation bl:=(Yh guestFn_create_ether).
Definition YkxP(p:prog 64):bool:=match p with
|DecCall a _ f[Var Local k] (Seq(panLang.Call _ g _) (DecCall j _ h _ _))=>bool_decide(a=strlit "a" /\ f=strlit "get_account" /\ k=strlit "addr" /\ g=strlit "acct_copy" /\ j=strlit "nb" /\ h=strlit "u256_add")
|_=>false end.
Definition YkxQ(f:funname):=bool_decide(f=strlit "create_ether").
Definition YkxR(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YkxQ f|_=>false end.
Definition YkxS f:=Ykwt f.
Example wc_checks:
forallb(YqF YkxP YkxQ)(functions guestAst)=true/\
forallb(YaG(YhU YkxP(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU YkxP(fun _=>false))(fun _=>true)enc=true/\
forallb(YaG YkxR YkxS)(functions guestAst)=true/\
forallb(YaG(fun _=>false)YkxS)(functions guestAst)=true/\
excludes_site(fun _=>false)YkxS enc=true/\
List.filter YkxR(Qci.subs enc)=[withdraw_credit_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YkxT {F}(s t:state 64 F):
code s=Yi ->reached enc s bl t ->
exists u ls rt,lreach enc s withdraw_credit_call u/\
QJ.entry_call u(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]bl ls rt/\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct wc_checks as(D&P&Top&T&Fm&H&Only).
destruct(Yf8 YkxP(fun _=>false)YkxQ D P enc s t bl C Top eq_refl At eq_refl)
as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold YkxQ in N;apply bool_decide_spec in N;subst f.
assert(Mk:YkxR p=true)by(destruct p;try contradiction;destruct Here as(-> &_);reflexivity).
pose proof(YMG YkxR YkxS enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter YkxR(Qci.subs enc)))by(apply List.filter_In;split;[exact(Qci.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_& <-).
exists u,ls,rt;auto.
Qed.
End QdPe.

Module QdPf.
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
Import QhI QkL QK9 QNi Qpw Qyf QmM QxR Qyc QwV QtV QxY QJu Qrp Q21 QjF QJ QQ QN QT Qaa Qc9.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Definition wd_clear:=[(strlit "destroy_storage",YklZ)].
Definition wd_cost P(p:prog 64):option N:=option_map QkL.rc(QmM.cost(QkL.known(Ydo P)sharp_rows)Yg4 40 p[]).


Definition wd_credit_price:N:=186512071819953123387.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:
List.Forall(YbV root start)P ->wd_cost P p=Some n ->Yb2 root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(QmM.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(QmM.Yajj root start Yuj Yg4 YOv Ykdz sharp_rows _ 40 _ o(YYo F) (YLV _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):
mapped s ->cheap_destroys credit_body s ->YbL s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(YbV credit_body s)wd_clear).
{ constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(D u At r t k). }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QdPf.

Module QdPg.
Import Qbf Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qa9 Qbk QG Qay QQ Qa1 Qaa QaT Qdb.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan QaB Qd6 Qcr Qca.
Import alignment.
Import QgB.
Import extra.
Import option.
Import Qcc Qar QrN.
Import asm.
Import list.
Import alist.
Import QcB Qh8.
Import ffi.


Import QKd QeE QGN.

Import Qh5.

Import QRg QYF Qds QZM QZB Qrr QS0 Q0k QWd QeG QLG Q0l Qa2 QdHA Qtf QZZ QY9 QRu.

Import Q0N.


Import QPi QZE QVP QVI QZR QMJ Q00 Q0M Qh8 QfP Q1n QVr QeQ Qwt Qrm Qb0 Qam QcH Qab QaM QaV QeD Qd6 Qem Qdf QqK Qac QPl Qbo Qdb Qbl Qdq Qev Qdw Qlz QgE Qbt Qnl Qic QaO QuB QT Qah QU Qcc Qan QmK QQ Qaf Qc1 QJ QN QdS QjY Qay Qgm QDi Qas Qaq Qdc Qcj Qb1 QaW Qbd Qbb QaH QgO QaC Qcr QY QZ QbV Qar QG Qaa Qcd QcL QhF QV5 QeW QoG Qa5 Qad Qai QaQ Qq4 QbQ QdE QIZ Qax Qa9 QbA QcM Qol Qcl Qbs Qjb Qae Qm1 QtY Qwh Qqe QaS Qcs QCh Qre Qvb Q1o Q1E QlK Qbk.
Import HostMemory.
Import QP2 Q0B QQV.

Import Qez QrN Qd7 QPi Q1i QYj Q0C Qg6 QeP QjI Qbj.


Import QU9 QdLq.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QdIh QdHB Qkx QdPI QdPK QdM3 QI5 QdPL Qaa QFx QdD QbO Qco Qjw Qb1 Qrm QdIV Qao QhV QFJ QLL QdHW QMJ.
Local Opaque evaluate.
Import Qcc QQ Qab.
Theorem YkxU input ctxt s0 k high u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->
Yb1 start high ->Yf4 start(high+1) ->
reached QG.entry_call start wb u ->high+1<=clock u ->
exists bo arr pl rows n bs cell,Ya u(strlit "pl")pl/\YbP u bo arr pl rows n bs cell/\YcG u bs.
Proof.
intros D start U0 P0 Seeds Txs At Cut.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(YkF7 start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(high+1<=clock caller-1)in Cut.
destruct(YkAw bb(strlit "process_withdrawals")YiU caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(YaE _ _ _ _(Yac _ _ _ _ R1))as T5.
destruct(Yk8x input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk95 input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiU caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.

pose proof(proj1(proj2(proj2(proj1(proj1 Cs)))))as Link.
exists bo,arr,pl,rows,n,bs,cell.
split;[|split;[exact(YyP caller(set_locals ls(dec_clock caller))bo arr pl rows n bs cell Ms eq_refl Cu)|exact(Ynh caller(set_locals ls(dec_clock caller))bs eq_refl Link)]].
unfold YN in Site;cbn in Site;destruct Site as(_& <-).
destruct Enter as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pls;rewrite Pls in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
Qed.
End QdPg.

Module QdPh.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ.
Definition YkxV(f:mlstring):bool:=negb(named(List.map strlit["clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"destroy_account";"destroy_storage";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"increment_nonce";"modify_state_commit";"move_ether";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_selfdestruct";"op_staticcall";"process_create_message";"process_message";"process_message_call";"run_frames";"set_account_balance";"set_code";"set_delegation";"start_child"])f).
Import QaX Q21 QXb.
Definition YkxW:=[strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals"].
Example top_paths:forallb(Ywg YkxW YkO YkxV)(functions guestAst)=true/\
excludes_site YkO YkxV QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition YkxX(start e:S):=exists h,reached QG.entry_call start YV h/\reached YV h clear_storage e.
Definition outside_price(start:S)p(s:S):=forall e,reached p s clear_storage e ->
YkxX start e \/Qc9.YbL e YLn YklZ.
Definition outside_body(start:S)p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Definition YkxY(start:S):=outside_price start QG.entry_call start.
Theorem YkxZ start:mapped start ->
outside_body start(Yh guestFn_process_transaction) ->
outside_body start(Yh guestFn_process_unchecked_system_transaction) ->
(forall s,reached QG.entry_call start wb s ->cheap_destroys wb s) ->
YkxY start.
Proof.
intros M Tx Sys Wd e Path.
destruct(YtY YkxW YkO YkxV(proj1 top_paths)_ _ _ _(proj1 M) (proj2 top_paths)Path ltac:(vm_compute;reflexivity))
as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcR.YbK _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold YkxW,named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- pose proof(QdHW.Y1n x _ args b ls rt(Yh guestFn_process_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Tx _ Body e Inside).
- pose proof(QdHW.Y1n x _ args b ls rt(Yh guestFn_process_unchecked_system_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Sys _ Body e Inside).
- pose proof(QdHW.Y1n x _ args b ls rt(Yh guestFn_process_withdrawals)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
right;exact(Wd _ Body e Inside).
Qed.
End QdPh.

Module QdPi.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ.
Definition Ykxa:=[strlit "create_ether"].
Definition Ykxb(f:mlstring):bool:=named(List.map strlit["_decode_step";"_decode_witness_node";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"_rlp_validate_items_body";"add_balance_change";"add_code_change";"add_nonce_change";"add_storage_write";"alloc";"bal_ensure_account";"bal_list_remove_idx";"bal_remove_change";"bswap64";"compact_to_nibbles";"create_ether";"decode_account_from_leaf";"decode_witness_to_mpt";"get_code";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"htab_union_into";"idx_start_account";"idx_start_storage";"incorporate_tx_into_block";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"lst_new";"lst_push";"lst_upsert_idx";"memcpy";"memeq";"memzero";"merge_tx_into_block";"mpt_fail";"mul64x64";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"nodedb_lookup";"process_withdrawals";"record_pre_state_read";"remove_storage_write";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"st_le32";"st_le64";"state_fresh_tx";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_eq";"u256_from_be";"u256_mul";"update_builder_from_tx";"ws_account_leaf";"ws_get_account_optional";"ws_get_code";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"])f.
Example wd_paths:forallb(Ywg Ykxa YkO Ykxb)(functions guestAst)=true/\
excludes_site YkO Ykxb wb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Facts.
Hypothesis Yc3:covered_starts Yf2.
Hypothesis YfK:covered_starts YE3.
Theorem Ykxc:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->
cheap_destroys wb sys).
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)(YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+2)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
assert(Seeds:Yb1(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(Yos 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.

destruct(YkxU input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold Yf2 in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkF7 _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)YiU caller)by exact(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ At)).
assert(Body:reached YiU caller wb sys).
{ rewrite Eq;unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yl sys=Yl caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(Yhw 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yl caller=Yl(Yhw 2 sys))by exact(eq_sym Frame).
refine(cheap_through Ykxa Ykxb wb sys(proj1 wd_paths)(proj2 wd_paths)C _).
intros f q x args1 b ls1 rt1 N Ac Here En.
unfold Ykxa,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Ac))as Mx.
pose proof(QdHW.Y1n x _ args1 b ls1 rt1(Yh guestFn_create_ether)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as Ebody;subst b.
pose proof(QcR.YbK _ _ _ _ _ _ _ _ _ Ac Here En)as Path.
set(st:=set_locals ls1(dec_clock x))in*.
destruct(YkxT sys st C Path)as(en&locals&ret&L&Ent&Esite).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl
(YyP _ _ _ _ _ _ _ _ _ Ms Back Prior)
(Ynh _ _ _ Back Link)L locals ret Ent)as Cheap.
rewrite Esite;exact Cheap.
Qed.
End Facts.
End QdPi.

Module QdPj.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Lemma Yb3i(start s:S)p u:
reached QG.entry_call start driver s ->reached driver s p u ->
p=driver \/p=Seq Yca stop \/p=Yca \/p=stop \/
exists h,reached QG.entry_call start YV h/\reached YV h p u.
Proof.
intros Root Path;induction Path as[|q t p u Before IH Child];[now left|].
destruct IH as[->|[->|[->|[->|(h&At&Way)]]]].
- change(child_run(Dec(strlit "go")One(Const(n2w 1)) (Seq Yca stop))t p u)in Child.
inversion Child;subst;right;left;reflexivity.
- inversion Child;subst;[right;right;left|right;right;right;left];reflexivity.
- unfold Yca in Child;inversion Child;subst.
+right;right;right;right;exists(dec_clock t);split;[exact(Yn _ _ _ _ _ _ Root(reached_child _ _ _ _ _ _ Before Child))|apply reached_root].
+right;right;left;reflexivity.
- inversion Child.
- right;right;right;right;exists h;exact(conj At(reached_child _ _ _ _ _ _ Way Child)).
Qed.
Lemma outside_driver start:outside_body start driver.
Proof.
intros s Root e Way;left;destruct(Yb3i start s _ _ Root Way)as[E|[E|[E|[E|J]]]];try discriminate E;exact J.
Qed.
Theorem Ykxd:
covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_transaction)) ->
covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_unchecked_system_transaction)) ->
covered_starts(fun _ _ s0 k=>YkxY(set_clock k s0)).
Proof.
intros Tx Sys;refine(YbZ _ _ _(YaA _ _ Yc3
(YaA _ _ Tx(YaA _ _ Sys(Ykxc Yc3 YfK))))).
intros input ctxt s0 k((M&_) &T&S0&W);exact(YkxZ _ M T S0 W).
Qed.
End QdPj.

Module QdPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import Qacf QT QN QU QaZ Qak Qaw QdG QGw Qag QaP Qdh QaRJ QQ QY QaRI Qgu Qgp Qac.
Import lemmas.
Import SourceSemantics.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu Qgu Qc0 QbF.
Import Base.
Import Parameters.
Import panSem.
Import Qiq Qgu QT Qax QaT Qck QmN Qbl QcT QQ QaL QfM Qai Qcz Qac Qag Qaf Qao QJ QcP Qb7 QbH QN QG QjX Qav.

Import Qj3 QdG QcGa Qd5G QaY Qea QjH QqR QZ Qnu QU Qak QaD.
Import panLang.
Open Scope N_scope.

Local Abbreviation YjW:= (Yh guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=
match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
|_=>false end.
Local Definition startup_call_mark p:=Yb5y(strlit "frame_start")p.
Local Definition startup_tail_mark p:=Yb61 p||Yhqi p.
Local Example startup_origins_checked:
YBf startup_body_mark Ymj startup_name/\
YBf startup_call_mark startup_tail_mark Ymj/\
excludes_site(YhU startup_body_mark Ymj)(fun _=>true)QG.entry_call=true/\
excludes_site(YhU startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\
startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=
match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:
List.forallb startup_call_mark(YeZ invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark YjW=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:
Yhqi p=true ->p=Qgu.YWI.
Proof.
unfold Yhqi;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb62 in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Definition prologue_name(f:funname) :=bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark(p:prog 64) :=
match p with Seq _(Dec k _ _(Seq(If _(Dec v _ _ _)_)_)) =>
bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v")
|_=>false end.
Local Definition invokes_prologue(p:prog 64) :=
match p with Call _ f _|DecCall _ _ f _ _=>prologue_name f|_=>false end.
Local Definition prologue_call:prog 64:=match YjW with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:
YBf prologue_mark Ymj prologue_name/\
excludes_site(YhU prologue_mark Ymj)(fun _=>true)QG.entry_call=true/\
prologue_mark QG.entry_call=false/\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:YeZ invokes_prologue QG.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:
unique_route[declaration_tail;declaration_tail;seq_first]invokes_prologue YjW prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi evaluate.

Theorem Ykxe {F}(start entry:state 64 F):
code start=Yi ->reached QG.entry_call start YjW entry ->
exists caller,Yl entry=Yl caller/\clock entry+1<=clock caller/\
(reached QG.entry_call start Ycg caller \/
(reached QG.entry_call start Qgu.YWI caller/\reached Qgu.YWI caller YjW entry)).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Yf8 _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs&_&_&Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc5 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb62 in Exact.
change(p=start_call)in Exact;subst p.
destruct(Yf8 _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb65 in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call Yu8)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qgu.YWI in InTail.
inversion InTail;subst;split;[exact Path|].
eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge].
Qed.

Import QbC.
Theorem Ykxf {F}(start en:state 64 F):
code start=Yi ->reached QG.entry_call start prologue en ->
exists entry,reached QG.entry_call start YjW entry/\
Yl en=Yl entry/\clock en+1<=clock entry/\reached YjW entry prologue en.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0&P0) &E0&Off0&Mk).
destruct(Yf8 _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)
as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc5 invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(YeF _ _ _ _ _ _ prologue_route_checked Code At)as(entry&Origin&Follow).
assert(Same:Yl s=Yl entry/\clock s=clock entry).
{ destruct Follow as(b1&u1&B1&R1&b2&u2&B2&R2&b3&u3&B3&R3&_& <-).
cbn in B1;injection B1 as<-;cbn in B2;injection B2 as<-;cbn in B3;injection B3 as<-.
cbn[Yh guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs&_&_&Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
split;[rewrite<-(proj2 Same);change(clock s-1+1<=clock s);lia|].
exact(reached_child _ _ _ _ _ _(YdO _ _ _ _ _ Follow)Edge).
Qed.
End QdPk.

Module QdPl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgu QdPj.
Definition Ykxg(p:prog 64):bool:=match p with
|Seq(panLang.Call(Some(None,None))f[])(panLang.Return(Const _))=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition before_child(f:mlstring):bool:=negb(named(List.map strlit["generic_call";"generic_create";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"start_child"])f).
Example child_paths:forallb(Ywg[strlit "run_frames"]Ykxg before_child)(functions guestAst)=true/\
excludes_site Ykxg before_child QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma child_price(start s:S):mapped start ->
reached QG.entry_call start YWI s ->
outside_price start YWI s.
Proof.
intros M R e At.
destruct(YtY _ _ _(proj1 child_paths)_ _ _ _(proj1 M) (proj2 child_paths)R ltac:(vm_compute;reflexivity))
as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdHW.Y1n x _ args b ls rt driver(path_mapped _ _ _ _ M Ac)En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(outside_driver start _(QcR.YbK _ _ _ _ _ _ _ _ _ Ac Here En)e(Yn _ _ _ _ _ _ Inside At)).
Qed.
End QdPl.

Module QdPm.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbE7 Qci QdPj.
Definition harmless f:=YkxV f&&negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"verify_stateless_new_payload"])f).
Lemma Ykxh:forallb(YaG YkO harmless)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition routes p names:=forallb(fun q=>negb(YkO q))(Qci.subs p) &&
forallb(fun f=>harmless f||named names f)(Qci.callees p).
Local Opaque harmless YkO.
Definition route_price(start:S)p(s:S)f:=forall q x args b ls rt,
lreach p s q x ->YN q f args ->QJ.entry_call x f args b ls rt ->
outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:YkO clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names:mapped s ->routes p names=true ->
(forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(YfWv _ _ _ _ Visit)as[L|(q&x&f&args&b&ls&rt&L&H&E&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YJU _ _ _ _(lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
pose proof(Yeq _ _ Ykxh x f args b ls rt C E A)as Ex.
pose proof(YaT _ _ Ykxh b(set_locals ls(dec_clock x))_ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:
mapped start ->reached QG.entry_call start p s ->
(exists ps sh,FLOOKUP Yi f=Some(ps,(b,sh))) ->
outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(Yn _ _ _ _ _ _ R(Yac _ _ _ _ L))as A.
pose proof(QdHW.Y1n x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _(QcR.YbK _ _ _ _ _ _ _ _ _ A H E)).
Qed.


Lemma route_depth0_prepare start:mapped start ->
outside_body start(Yh guestFn_set_delegation) ->
outside_body start(Yh guestFn_depth0_prepare).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_depth0_prepare)s[strlit "set_delegation"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "set_delegation") (Yh guestFn_set_delegation)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_frame_prologue start:mapped start ->
outside_writer start(Yh guestFn_frame_prologue)(strlit "move_ether") ->
outside_body start(Yh guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_frame_prologue)s[strlit "move_ether"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->
outside_body start(Yh guestFn_frame_prologue) ->
outside_body start(Yh guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_frame_start)s[strlit "frame_prologue"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "frame_prologue") (Yh guestFn_frame_prologue)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_process_message start:mapped start ->
outside_body start(Yh guestFn_frame_start) ->
outside_body start(Yh guestFn_depth0_prepare) ->
outside_body start(Yh guestFn_process_message).
Proof.
intros M H1 H2 s R.
refine(outside_routes start(Yh guestFn_process_message)s[strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "run_frames") (Yh guestFn_run_frames)M R ltac:(vm_compute;do 2 eexists;reflexivity) (outside_driver start)).
- exact(delegate_body _ _ _(strlit "frame_start") (Yh guestFn_frame_start)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(delegate_body _ _ _(strlit "depth0_prepare") (Yh guestFn_depth0_prepare)M R ltac:(vm_compute;do 2 eexists;reflexivity)H2).
Qed.
Lemma route_process_create_message start:mapped start ->
outside_writer start(Yh guestFn_process_create_message)(strlit "create_finish") ->
outside_body start(Yh guestFn_process_message) ->
outside_writer start(Yh guestFn_process_create_message)(strlit "increment_nonce") ->
outside_writer start(Yh guestFn_process_create_message)(strlit "destroy_storage") ->
outside_body start(Yh guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start(Yh guestFn_process_create_message)s[strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message") (Yh guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->
outside_body start(Yh guestFn_process_create_message) ->
outside_body start(Yh guestFn_process_message) ->
outside_body start(Yh guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start(Yh guestFn_process_message_call)s[strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_create_message") (Yh guestFn_process_create_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
- exact(delegate_body _ _ _(strlit "process_message") (Yh guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
Qed.
Lemma route_process_transaction start:mapped start ->
outside_writer start(Yh guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->
outside_body start(Yh guestFn_process_message_call) ->
outside_writer start(Yh guestFn_process_transaction)(strlit "increment_nonce") ->
outside_writer start(Yh guestFn_process_transaction)(strlit "create_ether") ->
outside_writer start(Yh guestFn_process_transaction)(strlit "set_account_balance") ->
outside_body start(Yh guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start(Yh guestFn_process_transaction)s[strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message_call") (Yh guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->
outside_body start(Yh guestFn_process_message_call) ->
outside_body start(Yh guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start(Yh guestFn_process_unchecked_system_transaction)s[strlit "process_message_call"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_message_call") (Yh guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
End QdPm.

Module QdPn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdk Qnc QcP QbE Qck QaEz Qaf Qao QaT Qax Qfa QaL Qam QCW Qag QaF3.
Local Opaque evaluate Yi guestAst.
Lemma Ykxi {F}(s t:state 64 F)v:evaluate(Yb9z,s)=(Some(panSem.Return v),t) ->Yy t=Yy s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem Ykxj {F}(start en:state 64 F):code start=Yi ->
reached QG.entry_call start YaY en ->exists prep,reached QG.entry_call start preparation prep/\reached preparation prep YaY en/\Yy en=Yy prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Yf8 _ _ _ D P QG.entry_call start en YaY C eq_refl eq_refl Site eq_refl)
as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybpz p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc5 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(Yki _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(Yki _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(Yki _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(Yki _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|];split.
- eapply reached_child;[|exact Edge].
eapply reached_child;[|exact X5].
eapply reached_child;[|exact X6].
eapply reached_child;[|exact X7].
eapply reached_child;[apply reached_root|exact X8].
- change(Yy s=Yy u8).
assert(G5:Yy s=Yy u5)by(unfold YbA4 in X5;inversion X5;subst;reflexivity).
assert(G6:Yy u5=Yy u6)by(unfold YbA5 in X6;inversion X6;subst;reflexivity).
assert(G7:Yy u6=Yy u7).
{ pose proof(YP _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9z,One)))by(vm_compute;reflexivity).
unfold Y8l in X7;inversion X7;subst;
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Ykxi _ _ _ H)end. }
assert(G8:Yy u7=Yy u8)by(inversion X8;subst;reflexivity).
now rewrite G5,G6,G7,G8.
Qed.
End QdPn.

Module QdPo.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbE7 Qci QdPj QVj QU QdPm QdPn QaL Qdk Qtm Qd5w QcU9.
Definition Ykxk(f:funname):=bool_decide(f=strlit "destroy_storage").
Lemma Ykxl:forallb(YqF YkO Ykxk)(functions guestAst)=true/\
forallb(YaG(YhU YkO(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU YkO(fun _=>false))(fun _=>true)QG.entry_call=true/\
YkO QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykxm(start e:S):mapped start ->
reached QG.entry_call start clear_storage e ->
Y2N e ->Qc9.YbL e YLn YklZ.
Proof.
intros M R(tx&tab&Ts& (_&Slot) &Root).
destruct Ykxl as(D&P&Top&Off).
destruct(Yf8 YkO(fun _=>false)Ykxk D P QG.entry_call start e clear_storage(proj1 M)Top Off R destroy_matches)
as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold Ykxk in N;apply bool_decide_spec in N;subst f.
destruct(Yklf u _ _ _ _(YP _ _(proj1 M)_ _ Path)En)as(_&a&A).
refine(Ykhu e inner_limit(path_mapped _ _ _ _ M R)_ ltac:(vm_compute;reflexivity)).
exists tx,tab,a;refine(conj Ts(conj Slot(conj _(or_introl Root))));rewrite E;exact A.
Qed.
Theorem Ykxn:covered_starts(fun _ _ s0 k=>YiQn(set_clock k s0)1).
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3)YfK)).
intros input ctxt s0 k((D&Facts) &Meter&_).
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock k s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
exact(proj2(YjXr input ctxt s0 k 0 D U1 P1 Res(fun _=>conj Sys Tx))(N.le_0_l _)).
Qed.
Theorem Ykxo:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)YaY).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3(Yqv 1 _ Ykxn))).
intros input ctxt s0 k((M&_) &Writers)depth Site.
destruct(Ykxj _ _(proj1 M)Site)as(prep&At&Step&Same).
refine(outside_routes _ YaY depth[strlit "set_delegation"] (path_mapped _ _ _ _ M Site)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
intros q x args b ls rt L H E e R.
pose proof(Yac _ _ _ _ L)as Lex.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Lex))as Mx.
pose proof(QdHW.Y1n x _ args b ls rt Ycs Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
pose proof(QcR.YbK _ _ _ _ _ _ _ _ _ Lex H E)as V.
destruct(Writers _ _ _(Yos 1 _ _ _ _ At)(Yos 1 _ _ _ _ Step)Same(Yos 1 _ _ _ _ V))as(_&_&_&Empty&_).
right;refine(Ykxm _ _ M(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ V R))_).
exact(Empty _(Yos 1 _ _ _ _ R)ltac:(change(1<=clock e+1);lia)).
Qed.
End QdPo.

Module QdPp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d QagM Qaag QbWi Quw Qbp Qb2c QcE0 QcE1 QcE6 QbX7 QaC Qrr QcN QcE7 Qb2d QVs Qwn QdZ QcH QSM Qb2Z QbWh.
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Definition Ykxp(flag:bool)(p:prog 64):bool:=match p with
|Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=edit_name flag)
|_=>false end.
Section Edit.
Variable flag:bool.
Local Abbreviation cut:= (before_mark(Ykxp flag)Ypd).
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YOi allowed cut=true/\
(keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. destruct flag;vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=(if flag&&negb balance then[edit_args balance]else[]) /\
FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(YqC balance,One)).
Proof. destruct flag,balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:
code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->
QJ.entry_call caller(edit_name balance)args body ls rt ->
body=YqC balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.

Theorem Ykxq target(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycx bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YhC tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price Ypd s ->caller_path(Ykxp flag)target e Ypd s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached YfP price(YqC balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(YqC balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YJ<=w2n bo ->
(forall b len a,regions b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory v a=memory u a) ->watch u ->watch v) ->
(forall u v r,reached YfP price YrA u ->evaluate(YrA,u)=(Some(panSem.Return r),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAx _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAY _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YWr start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)
as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(Ycx bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YhC tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlC cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeU cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y6E(Ykxp flag)Ypd s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yl z)eq_refl).
pose proof(Yc2 _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(YfB _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct(flag&&negb balance)%bool;[destruct Actual as[Eq|[]]|contradiction].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YiH _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaO _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrA,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(Yemq bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(YbQ 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold YhC,Yd6,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y2x _ s pair(proj1 Ms)YOi allowed Calls _ _(proj1 edits_checked)s last _
(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydtb;exact(YcsO cut s pair p Sp).
Qed.

End Edit.
End QdPp.

Module QdPq.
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


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d Quw.
Local Abbreviation mark:=(Yfe "acct").
Import Qb2d QdPp.
Section Site.
Variable flag:bool.
Variable target:prog 64.
Local Example shape_checks:first_before mark(Ykxp flag)YsG=Some second_account_site/\
arithmetic_prefix mark YsG=true/\spine_slot mark(strlit "sender")YsG=true/\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]Ypd.
Proof. destruct flag;vm_compute;repeat split;reflexivity. Qed.

Import Qb2c QSM QcN.
Theorem Ykxr input ctxt s0 k out p e lower key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YsG p ->
caller_path(Ykxp flag)target e YsG p ->lower<=clock e ->
Ya p(strlit "sender")key ->
exists bound,reached YsG p Ypd bound/\
caller_path(Ykxp flag)target e Ypd bound/\
Ya bound(strlit "sender")key/\
forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),
w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->Ycx bs pl rows n bo arr tx log buf regions p ->
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Ycx bs pl rows n bo arr tx log buf regions bound/\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\
(forall b len a,regions b len ->YB b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhC tx storage p ->YhC tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First&Pure&Slots&Shape).
destruct(Ywy mark(Ykxp flag)_ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y6A _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YO7(Ykxp flag)target e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]Ypd eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YEf input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+intros storage Below Above Empty.
assert(Ee:YhC tx storage en).
{ change(YhC tx storage s);unfold YhC,Yd6,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia)Below Above Ee).
Qed.

End Site.
End QdPq.

Module QdPr.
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
Import QagM Qbg QaB QT Qaag QU QQ Qab Qaf QJ Qac Qfd Qbo QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QagN QdL Qbo QcK QZ QbWh Qzw Qlk QdPV QjF QdLq Qax Qci Qaa Quf.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition Ykxs f:=copy_allow f||in_list point_reach f.
Example edit_closed:forallb(YaG YkO Ykxs)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykxt {F} p(s t:state 64 F):code s=Yi ->excludes_site YkO Ykxs p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaT _ _ edit_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Theorem Ykxu {F} root(start b t:state 64 F)balance hp:
mapped start ->reached root start(YgPa balance)b ->Yo b hp ->w2n hp<=w2n Yz ->
YgPc b balance ->reached(YgPa balance)b clear_storage t ->
exists mid,reached root start YwG mid/\reached YwG mid clear_storage t/\
YdVl b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yz/\
Ya mid(strlit "a")hp/\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Copy&Rest)]];[discriminate Bad|exfalso;refine(Ykxt _ _ _(proj1 Mb)_ Bad);vm_compute;reflexivity|].
destruct(YdVn b u hp Mb H Hi Copy)as(A&Room&G&Old).
destruct(seq_head _ _ _ _ _ Rest)as[(Bad&_)|[Bad|(mid&Put&Commit)]];[discriminate Bad|exfalso;refine(Ykxt _ _ _(proj1(YQ _ _ _ _ Copy Mb))_ Bad);destruct balance;vm_compute;reflexivity|].
assert(Width:forall v,eval u(YgPY balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(Yc1 b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn[YDN]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(YgPb u _ _ v Ev);lia. }
set(off:=YgPX balance);assert(Small:off<=8)by(unfold off,YgPX;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yq;pose proof(w2n_lt Yz);lia).
destruct(YLh _ _ u mid None _ 32(Ybd u _ hp(n2w off)A)
ltac:(rewrite At;pose proof(w2n_lt Yz);lia)Width Put)as(Gm&Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(Yc1 b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)
as(pc&ls&sh&val&z&_&_&_&Bind).
pose proof(proj1(YeWu u mid _ _ Put))as L.
split;[unfold Ya;rewrite L;exact A|rewrite L,Bind;cbn[YDN];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End QdPr.

Module QdPs.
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


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d QbWh QagM Qaag QbWi Quw Qbp QSM Qb2c QcE0 QjF QaM QdPr Qlk QdLq Qci Qaa.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Ykxv input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out(YqC balance)s ->
(forall en nib,reached Yas out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
reached(YqC balance)s clear_storage t ->lower<=clock t ->
exists mid,reached(YqC balance)s YwG mid/\
reached YwG mid clear_storage t/\
Ycx bs pl rows n bo arr tx log buf regions mid/\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\
(forall b len a,regions b len ->YB b len a ->memory mid a=memory s a) /\
Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhC tx storage s ->YhC tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YqC balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(step_call(strlit "a")One(strlit "get_account") [Var Local(strlit "addr")] (YgPa balance)s YkO clear_storage t ltac:(destruct balance;vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Run)
as[(pc&ls&rt&Ent&At0)|(pc&ls&rt&value&z&Ent&Get&Shape&Ret&Rest)].
{ pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Ms)Ent)as E;change(pc=Yh guestFn_get_account)in E;subst pc.
exfalso;refine(Ykxt _(set_locals ls(dec_clock s))_(proj1 Ms)_ At0);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Self(bound_run _ _ _ _ _ _ _ _ _ Ent))as Enter.
pose proof(reached_child _ _ _ _ _ _ Self(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Get Shape Ret))as Next.
destruct Ent as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with reached _ ?st _ _=>set(b:=st)in*end.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(YaE _ _ _ _ Rest)as Rem;change(clock t<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))
as(Lz&Cz&Kz).
assert(Amount:YgPc b balance).
{ intros Bal x X;apply(YgPf start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(Ykxu _ s b t balance h Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yo mid top)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbh.reached_byte_order _ _ _ _ At);symmetry;exact(Qbh.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid;split;[exact At|split;[exact Commit|split]].
- exact(YZA b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+intros base len a Inside W. destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_&_&Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside(conj Left Right)).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(Yemq bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QdPs.

Module QdPt.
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
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby QG Qau Qq4 Qou QaZH Qd6 Qg9 QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah Qgm Qb2 QgO Qaad Qaae QiX Qab Qaai Qaak Qay Qak QY QAa Qbo Qa1 QRg QVj Qaaj Qbg Qag QbL QgB QdPU QdLq QjF Qlk Quf Qax Qaf Qaa Qci Qc9.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qar QDi Qgm Qcr QaC QgO Qb1 Qdc Qbt QcF Qbd QaW Qae Qad QZ Qbs Qcl Qaq QY QaH.
Open Scope N_scope.
Import QGN Qcj Qas QbA Qbb Qa5 QbR QbQ Qez Qb2y Qh5 Qe9 Qd7 QS1 Qdf Qhv QauA QQ.
Import Parameters.

Import QEU QGJ.
Import Ast.
Import QcE2 QiX QEY QT Qez Qac QN QJ QU Qcw Qaz QaQ Qab QcE3 QcE4 QAa Qbo QaB Qeb QaW Qaf Qay.
Import extra.
Import QcE5 Q6x QbP8 QVj QcN Qaak Qag Qaag QRg Qaw QaB QcK QgB QcE6 QdPV.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Theorem Ykxw(s e:state 64 F)val:
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
reached commit s clear_storage e ->Y2N e.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q(Lu&Cu&J&Cap&Sl&Rt)A V Run.
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Lft|(u&Write&Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
destruct(Yd4k s u(strlit "set_account") (Var Local(strlit "addr")) (Var Local(strlit "a")) (Yh guestFn_set_account)key val(proj1 M)ltac:(vm_compute;reflexivity)A V Write)
as(en0&fin0&rv0&Exec0&K0&Val0&Entry0&Exit0).
assert(Me0:mapped en0)by(change(mapped(Yl en0));rewrite Entry0;exact M).
destruct(YaD(YDV TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en0 fin0 rv0 eq_refl Exec0)as(u0&Put0&End0).
pose proof(eq_trans Exit0(YjD _ _ _ _ End0))as Out0.
destruct(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en0 Entry0(conj Lu(conj Cu(conj J(conj Cap(conj Sl Rt))))))as(L0&C0&J0&Cap0&Sl0&Rt0).
destruct(ordinary_sender_write_call en0 u0 bs pl rows n bo arr tx log buf cell dir floor extra(Var Local(strlit "addr"))(Var Local(strlit "a"))key val
Me0 L0 C0 Low Past Tx Floor Cell Buf Code J0 Cap0 K0 Val0 Q Put0)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl0)as(Sv&Root).
pose proof(YQ _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _=>
destruct(step_call key0 sh0 f0 xs0 tail0 u YkO clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)
as[(body&ls&rt&Ent&At)|(pc&ls&sh&v&mid& (vs&Args&L&_) &Call&_&_&Tail)]end.
{ pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yh guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
pose proof Lv as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybl _ _ _ _ _ Tr InPeer)as(xs&q0&ys&Eq& (Access&Field) &_).
assert(Up:Y2N b).
{ exists tx,storage;unfold Yan,Yd6,Yj;change(globals b=globals u)in G;change(memory b=memory u)in Mem;change(memaddrs b=memaddrs u)in D.
rewrite G,Mem,D;change(FLOOKUP(globals(Yl u))(strlit "ts")=Some(ValWord tx) /\
(memaddrs(Yl u)(tx+n2w 32)%w/\memory(Yl u)(tx+n2w 32)%w=Word storage) /\memory(Yl u)(storage+n2w 56)%w=Word(n2w 0)).
rewrite Out0;refine(conj Ts(conj(conj Access Sv)_));exact(eq_trans Root Rt0). }
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad&_)|[Test|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YQ _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad&_)|(q&x&Edge&Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YUu _ _ _ _ _ Later)as[(Bad&_)|(body&ls1&rt&Ent&At)];[discriminate Bad|].
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq1;change(body=Yh guestFn_destroy_account)in Eq1;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad&_)|[First|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YQ _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YUu _ _ _ _ _ First)as[(Bad&_)|(bb&ls2&rt2&Ent2&At2)];[discriminate Bad|].
destruct(Yklf(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> &_).
destruct(YjVF(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_& ->).
exact Up.
Qed.
End SenderCommit.
End QdPt.

Module QdPu.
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


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d QbWh QagM Qaag QbWi Quw Qbp QSM Qb2c QcE0 QcE1 QcE6 QbX7 QaC Qrr QcN QdPs QdPt QdPr QdLq Qlk QaM Qci QVj.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Ykxx input ctxt s0 k out price s t lower balance bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price(YqC balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached Yas out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->YhC tx storage s ->
reached(YqC balance)s clear_storage t ->lower<=clock t ->Y2N t.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(Yn _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ykxv input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)
as(mid&Visit&Commit&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YWr start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(YaE _ _ _ _ Run);lia)Bo)
as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Yva input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(Yn _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp(Yn _ _ _ _ _ _ Site Visit)))as Mm.
destruct(seq_head _ _ _ _ _ Commit)as[(Bad&_)|[Call|(u&Exec&Done)]];[discriminate Bad| |exfalso;refine(Ykxt _ _ _(proj1(YQ _ _ _ _ Exec Mm))_ Done);vm_compute;reflexivity].
destruct(YUu _ _ _ _ _ Call)as[(Bad&_)|(body&ls&rt&Ent&At)];[discriminate Bad|].
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mm)Ent)as E;change(body=Yh guestFn_modify_state_commit)in E;subst body.
destruct Ent as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,V;rewrite A,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Arg:Ya(set_locals ls(dec_clock mid))(strlit "addr")key/\Ya(set_locals ls(dec_clock mid))(strlit "a")copied).
{ unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <-;split;reflexivity. }
exact(Ykxw bs pl rows n bo arr tx log buf cell dir floor regions key storage(set_locals ls(dec_clock mid))t copied Mm
ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q
(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage mid(set_locals ls(dec_clock mid))eq_refl
(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))) (proj1 Arg) (proj2 Arg)At).
Qed.
End QdPu.

Module QdPv.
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


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Import Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Q9d QcE8 QcED QcEF QSM QbX7 QcEB QcEG QcEI Qd0 QhQ QdPq QdPp QdPu Qb2d QbWh QVj.
Definition edit_f(flag:bool):=if flag then strlit "set_account_balance" else strlit "increment_nonce".
Definition edit_x(flag:bool):list(exp 64):=if flag then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Theorem Ykxy flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycx bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\YhC tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP p ->
caller_path(Ykxp flag)target e YfP p ->lower<=clock e ->
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->
reached YfP p body(set_locals ls(dec_clock e)) ->
QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->
reached body(set_locals ls(dec_clock e)) (Yh guestFn_destroy_storage)t ->lower<=clock t ->Y2N t.
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp&Cp&Ep)PathB Ent Destroy TimeT.
destruct(YO7(Ykxp flag)target e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")YaeK YsG eq_refl Path)as(pc&ls0&rt0&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yai p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9d.check_decl Look)as ->.
set(en:=set_locals ls0(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9d.YenX p vs check ls0 rt0 C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt0);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz&Cz&Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
assert(Re:reached YfP p YsG bound)
by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
assert(High:forall b len,regions b len ->w2n bs<=w2n b)by(intros b len[[_ Hi]|[-> ->]];lia).
destruct(Ykxr flag target input ctxt s0 k out bound e lower key D U P Out(Yn _ _ _ _ _ _ Site Re)Tail Cut Sb)
as(q&Seen&Way&Send&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor regions SB ltac:(lia)Low Buf ltac:(lia)High Q Lz Cb)as(Lq&Cq&_&Saved).
pose proof(Saved storage ltac:(lia)Above Ez)as Eq.
pose proof(Yn _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YWr start p lower bo M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)
ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)
as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root YfP p))as(Jp&_);rewrite J in Jp;injection Jp as<-.
destruct(Ykxq flag target(fun _=>True)input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above High
ltac:(auto)ltac:(auto)ltac:(auto) (conj Lq(conj Cq Eq))Logic.I)as((Le&Ce' &Ee) &_).
assert(Name:Ya e(strlit "sender")key).
{ unfold Ya;rewrite(QRY.Yxv _ _ _ _ _(strlit "sender")Way ltac:(destruct flag;vm_compute;reflexivity));exact Send. }
pose proof(YP _ _ C _ _(cut_path_reaches _ _ _ _ _ Path))as CodeE.
destruct(QcE8.sender_edit_entry flag e(edit_x flag)body ls rt key CodeE eq_refl Name Ent)as(-> &Addr).
set(ent:=set_locals ls(dec_clock e))in*.
exact(Ykxx input ctxt s0 k out p ent t lower flag bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Out Site PathB Bo(proj1(Names _ _ PathB))ltac:(intros en1 nib At1 Nib NB b len O;specialize(High b len O);lia)
SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Addr Le
(withdrawal_scan_catalog_frame e ent _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ce')Above Ee Destroy TimeT).
Qed.
End QdPv.

Module QdPw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL QVj QsI QjV Qky Qjd Qb3A QbJ QZ QY.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcG1 Qa2 QdG2 QdPp QdPv Q9A Qn1 QdZ.
Section Edit.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Fixpoint edit_spine(p:prog 64):bool:=match p with
|Seq a b=>if Ykxp flag p then negb(mentions f b)else negb(mentions f a)&&edit_spine b
|Dec _ _ _ b=>edit_spine b
|DecCall _ _ g _ b=>negb(bool_decide(g=f))&&edit_spine b
|_=>false end.
Lemma Ykxz {F}(en e:state 64 F)p q args:
edit_spine p=true ->lreach p en q e ->YN q f args ->
exists tail,caller_path(Ykxp flag)(Seq(panLang.Call(Some(None,None))f args)tail)e p en.
Proof.
revert en;induction p;intros en Check At Here;cbn[edit_spine]in Check;try discriminate Check.
all:lazymatch type of At with
|lreach(Seq ?a ?b)_ _ _=>
destruct(Ykxp flag(Seq a b))eqn:H in Check;
[apply negb_true_iff in Check;
destruct(lreach_seq _ _ _ _ _ _ _ At Here)as[First|(z&Run&Bad)];
[|rewrite(Yk3A _ _ _ _ _ _ Bad Here)in Check;discriminate];
unfold Ykxp in H;destruct a;try discriminate H;
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end;
destruct(lreach_plain _ _ _ _ _ First)as(-> & ->);destruct Here as(-> & ->);exists b;apply at_mark;exact H
|apply andb_true_iff in Check as(No&Next);apply negb_true_iff in No;
destruct(YKL _ _ _ _ _ _ _ At Here No)as(z&Run&Rest);
destruct(IHp2 z Next Rest Here)as(tail&Way);exists tail;eapply after_seq;eassumption]
|lreach(Dec _ _ _ _)_ _ _=>
destruct(lreach_dec _ _ _ _ _ _ _ _ _ At Here)as(v&Read&Sh&Rest);
destruct(IHp _ Check Rest Here)as(tail&Way);exists tail;eapply after_dec;[reflexivity|exact Read|exact Sh|exact Way]
|lreach(DecCall _ _ _ _ _)_ _ _=>
apply andb_true_iff in Check as(No&Next);
destruct(YgU _ _ _ _ _ _ _ _ At)as[(-> &_)|(pc&ls&rt&val&mid&Call&Run&Sh&Rt&Rest)];
[destruct Here as(-> &_);apply negb_true_iff in No;assert(X:bool_decide(f=f)=true)by(apply bool_decide_spec;reflexivity);congruence|
destruct(IHp _ Next Rest Here)as(tail&Way);exists tail;eapply after_bind;[reflexivity|exact Call|exact Run|exact Sh|exact Rt|exact Way]]
end.
Qed.
End Edit.
Section Site.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Lemma Yi8E {F}(en e:state 64 F)q args:
lreach Yal en q e ->YN q f args ->
exists mid tail,evaluate(Qc1.fresh_tx_call,en)=(None,mid) /\args=edit_x flag/\
caller_path(Ykxp flag)(Seq(panLang.Call(Some(None,None))f args)tail)e(Yde false)mid.
Proof.
intros Path Here.
assert(All:allcalls f Yal=[edit_x flag])by(destruct flag;vm_compute;reflexivity).
pose proof(YfB _ _ _ _ _ _ Path Here)as A;rewrite All in A;destruct A as[Eq|[]].
rewrite Yh9W in Path.
destruct(YKL _ _ _ _ _ _ _ Path Here ltac:(destruct flag;vm_compute;reflexivity))as(mid&Run&Rest).
destruct(Ykxz flag mid e(Yde false)q args ltac:(destruct flag;vm_compute;reflexivity)Rest Here)as(tail&Way).
exists mid,tail;exact(conj Run(conj(eq_sym Eq)Way)).
Qed.
End Site.
End QdPw.

Module QdPx.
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
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw.

Import QcEF QcEt QcFM QcE8 QcFN Qb2s Qay QcFP QcFQ QcFI QbX0 QcFO QgE QXf QPn QQK Qcj Q46 QcFK QcFJ QpR Qlz QPB QLK QjY QcF6 QcF3 Qcf QcFL Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import QLG Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbL Qad.

Import QcEL QJQ Qam Qn1 Qcc Qc1 QaB Qay Qdb Qai QcFM QcEV QcEU Qcf QcFR QcFd.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QdPp QdPv QcR QVj.
Section Site.
Variable flag:bool.
Local Example edit_price_path:
first_before(Yfe "price")(Ykxp flag)(Yde false)=Some YfP.
Proof. destruct flag;vm_compute;reflexivity. Qed.

 
Theorem Yky0 tail body ls rt t input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yf3 first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) ->
reached QG.entry_call start Yal en ->
evaluate(Qc1.fresh_tx_call,en)=(None,m) ->
caller_path(Ykxp flag) (Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)e(Yde false)m ->lower<=clock e ->
mapped first ->Yn4 start first bo arr ->w2n ws+8<=w2n bs ->
w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->
QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->
reached body(set_locals ls(dec_clock e)) (Yh guestFn_destroy_storage)t ->lower<=clock t ->Y2N t.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Ent Destroy TimeT.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycu _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(YhoY _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter)
by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhmw start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(Ywy(Yfe "price") (Ykxp flag)_ _ _ _ _ Path edit_price_path)as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(YhoZ input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))
as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Yde false)m)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
set(target:=Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)in*.
assert(To:reached YfP p body(set_locals ls(dec_clock e))).
{ eapply QcR.YbK with(f:=edit_f flag)(args:=edit_x flag)(rt:=rt);[eapply reached_child;[exact(cut_path_reaches _ _ _ _ _ Tail)|apply seq_left_run]|split;reflexivity|exact Ent]. }
exact(Ykxy flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage
D U P Ro Site Tail Time BoP J Sponge ltac:(lia)Arr Fl ltac:(lia)Low Size Code Fit Qs Sender Above(conj Ls(conj C Empty))To Ent Destroy TimeT).
Qed.
End Site.
End QdPx.

Module QdPy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6V Qcc Qcr QeQ QG Qdw Qb5 Qa7 Qdq Qahk QqF QpM QF0 Qca QrW Qa9 Qah QQ Qaj Qaf QJ QN QT Qab Qaa QU Qau Qai Qan Qaz QaC QY Qlr Qanu Qana QuS Qac Qbr QaN.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import QbC QxN QbX8 Qb2K Qea Qah Qpp QqU Qb0 QaY QG QQ QN QT QJ QaM Qai Qab Qgx Qaa Qag Qa7.
Import alignment.
Import Qdw Qdq Qev QRd QcD.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qan Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag QaB Qge QaY Q7I Qgt Qb5 QeD.
Import words alignment.
Import QEU QEY Qsd Qsr Qd7 Qdf Qe9 QnR Qgg Qf7 QcB Qan QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz QaH Qcw QaO QGJ Q26 Q5I Qu2 QSr Q3R QdJ Q27 Q33 QgK Qbh Qb2.

Import Q3S Qpl Q5Y Q4V Qmo QbR Qs7 ProtectedGlobal Qa3 QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QpN Qd6 Q7q QXf Q6x Q28 Q7d Q46 QVR Qfd Q76 QOd QbJ Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD Qb2a QEH Q9d Quw Qb2d Qkd QcDz QcEJ Q8o QSM QeE Qa9 QNy Qb2L QcEL QcEM QnS Qca QcEN Qxr QCM QCA Qfe Qb5 Qlz QQS Qjd Qb26 Qb27 Qb1x Qb2E Qb2e Qb2U QQK QRY QcEO Qb2s QcFR QpR QcF6 QcFI QPB QbX0 QcFO QIb QcFf QcFh QcFg QWP Qcf Qb36 QcFi QSz QxN Qlr QqU QHa QcFo QcFq QF7 QaE Qat Qag Qgx Qav Qcz QcG QbV QZ Qbk Qb5z Qpp QZm QZQ Qa4 Qah QLK QYb QaY QbE Qbr QaT QNH Qb1J Qb1I Qch Qao QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qdq Qb0 Qrm QmK Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 QiK QRF Qb1 Qar Qez QeJ QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO QJQ Qn1 Qc1 Qa7 QaN Qdi Qam.

Import Qpp QxN QL2 QTM Qdw Q9A.


Open Scope N_scope.

 
Theorem Yky1 input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yal sc ->lower<=clock sc ->
exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaV b/\lower<=clock b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\
globals sys=globals b/\memory sys=memory b/\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbP b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.

destruct(YJu start sc M Site)as(init&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Ti.
destruct(Yhoy input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))
as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yh guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaV b(Yh guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaV b Yj2 b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(YaE _ _ _ _ Rsys)as Tsb.
destruct(Yhov input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QdPy.

Module QdPz.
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
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QT Qah QU Qcc Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiK.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.

Import QG Qai Qah QJ Qaf QT QN Qaj Qau QQ QaL QaF Qaa Qac Qcy Qam Qab QaM QU Qew QdK Qan Qaz Qby Qer QeC QaB QkN Qcn Qwo QbPv Qxl QvQ QwL Qis QjC QjJ Qnh QjS QeA Qb5 Qb0 Qdw Qa9 Qca Qaq Qdq Qev QfA Qjj QbRP QbRO QtI Qcc QwO QfP Q0n QcDy QZr QiK QpN QWP Q9A QpR QPB QIb QcFo QSE Qlr QqU QRd QcFy QcFz Qv9 QIW Qug QFP QcH6 Q4B QcH7 QbWY QIZ QcHC QLW QTl QcHE QcHF QcHG QcHH Qc2t.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QNh QcHI QcHJ QlU Qc2u QcC1 QdPy QbXE QcBo.
Definition Yky2(start en:state 64 HostMemory.HostMemory)lower:=
exists b bo arr pl rows n bs ws,
let guard:=Yf3 b bo arr pl rows n bs ws in
(forall init,reached QG.entry_call start(Seq Yek Yfp)init ->guard init) /\
(forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower<=clock v ->guard u ->guard v) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start Ydv iter ->YyJ iter) /\
mapped b/\Yn4 start b bo arr/\w2n ws+8<=w2n bs/\
w2n YG<=w2n bs/\w2n bs+80<=w2n bo/\w2n bo<=w2n arr/\w2n(YE bs)+64<=w2n arr+128/\guard en.
Theorem Yky3 input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yhu start(lower+1) ->reached QG.entry_call start Yal en ->lower+1<=clock en ->
Yky2 start en(lower+1).
Proof.
intros D start U P Res64 Ren Time.
assert(Res:YhsN(fun ws=>w2n YG<=w2n ws)start(lower+1)).
{
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res64 b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTB input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQn YkN sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhi0 input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room
(fun j=>Yhhg YkN sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
}

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yky1 input ctxt s0 k en(lower+1)D U P Ren Time)
as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekL input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y8Y input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhp1 input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexi input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yf3 b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YP6 b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&BodyGap&Spans).

destruct(YW1 start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXh input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yak _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydj Yn5=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ymz input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yak _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydj Yn5=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj2,b)=(None,bret) ->lower+1<=clock bret ->
(Yf3 b bo arr pl rows n bs ws b/\YjN b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
Yf3 b bo arr pl rows n bs ws bret/\YjN bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj2 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y13 input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkH b Yjl h ->evaluate(Ygr,h)=(None,hret) ->lower+1<=clock hret ->
(Yf3 b bo arr pl rows n bs ws h/\YjN h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->
Yf3 b bo arr pl rows n bs ws hret/\YjN hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjl h Ygr h).
{ change(reached(Seq Ygr YhJ)h Ygr h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y13 input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->lower+1<=clock init ->
Yf3 b bo arr pl rows n bs ws init/\YjN init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)
by(intros init R Ti;exact(Yhs6 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl
(conj Gb(conj(Yexw b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->Yf3 b bo arr pl rows n bs ws init)
by(intros init R;exact(proj1(JointAt init R(Y8x start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfp)init ->
Yf3 b bo arr pl rows n bs ws init/\YjN init bs bo)
by(intros init R;pose proof(JointAt init R(Y8x start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhrr start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfG start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yal x ->lower+1<=clock x ->
Yf3 b bo arr pl rows n bs ws x/\YjN x bs bo).
{ intros x Rx Tx.
exact(Yexv start b x(lower+1)bo arr pl rows n bs ws M B U P InitC
(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yal u ->evaluate(Yal,u)=(Some(panSem.Return rv),v) ->
lower+1<=clock v ->Yf3 b bo arr pl rows n bs ws u ->Yf3 b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
exists b,bo,arr,pl,rows,n,bs,ws.
refine(conj Init(conj Body(conj(fun iter T R=>proj1(Spans iter T R))(conj(path_mapped _ _ _ _ M Rb)(conj Seed(conj Low(conj Sponge(conj BsBo(conj BoArr(conj _(proj1(StateAt en Ren Time)))))))))))). lia.
Qed.
End QdPz.

Module QdQ0.
 
Import QBA Qbp QaA QdQ Qbf QaL QcI Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Parameters.
Import Qa9 Qbk Qf2 QG QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp Qbl Qc6 QdS QeK QcC Qek.
Import lemmas.
Import Qau QY Qaw Qdm Qan Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr QaM Qhf Qhn Qcq Qav QhC Qhx Qhy Qge QaB Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw Q5V Q5O QgK Qx1 Q6t QQd QKQ QOf QPd QAI Qdn Qmb QJ7 Qabn Q7P Qxz Qpx Qzo Qac0 Q6U Qfc Qe3 Qr6 QNE QvT Q5X QE7 Qjs Qdk QL8 Qf8 Qbn QWn QacT Qks Qyh QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 QaF Qacc QaiR Qayg Qd8 QbM QaiQ QaiN QaiO Qd4 QU6 Qda Qayf QavQ Qacd Qayh QL9 Qcg Qayi Qpm Qayj Qap QSH Qabq.

Import QKg Q8W.

Import Qiy Qace QVa Qb7 QjP Q8d Qeh QYo Qacs QwR Qayk Qnr QbF QbI Qayl QGt Qaym Qff Qayn.
Import extra.
Import option.
Import Qat QaE Qc7 Ql5 Qc5 QaO QbX Qbu Qauw QcW QbG Q90 QYe Qcc Qez Qar Qi1 Qfd Qtc QrN Q6H Qayz QazF QazG QCb QcN QazH Qa2 QaK QgH Qi3 Qan8 QaG.
Import asm.
Import list.
Import alist.
Import QcL Qci QcR QzB Qgy QeZ QnO Qd3 Qxi Qf4 Qxk QFn QazL Qfi Qcp QeP QjI QiH Qly Q5r Qb0K Qb0L Q6m.

Import Q8E QaiF Qud QvI QaiG Q4x Qck QdO QcP QgN Qfa QlR QaP Qba Qa6 Qfk Qhq Qm2 Qoz Qbc QoJ QmI Qdt QiS QdU Qdd QmJ QkH Qfl Qpy QdL QaRY QaRZ QrM QgS QSU.

Import Qjy Qcn Qde Qb0N.

Import QaD QbL QaZ QfU QcX Qgs QsP QmW QjW Qhu QZy QZK QcD Qe6 Qfu Qzr QcK QaF2 QwM Q1W QA4 QVi QiT QCW QdG Qgp Qbz QiU QcA Qaal QgM Qbi Qta Q6k Qac1.

Import Qzt Q8P QuJ Qe5 QD1 QBO QbS QcV Qqw QAo QqF QaNU QaNV Qw5 Qabp QaNS QTh QTk QT1 Q41 QrA Qb8 QaNZ Qb0O QaY7 QHj Q1w QLu QaYA Qi2 QaYD QrW Qb0P QP4 QaYO Qb0Q Qb0R Qb0S QMt Qx8 Qjp Qxt QwX Qq2 Qnd QQl QcB Qjb Qh8 QxE QZn Qb0T Qac2 QD9 Qa0 Qo9 QPA QaF1 QaF0 QgV QMm QfW Qsh.
Import ffi.
Import Qky QEg Q5W Qabo QaKQ Qc1 QPJ QaN5 Qgb QaRC QaRD QaRE QzI Qve QaRG Q9F QaRW QaRX QNK QzF QaHH Qow QaRF QjD QlA QaRc QaYB Q2Q Qabm Q0c QeS QnF Qim QbJ Qdo QbK.

Import Qgh QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qm3 Qk7 QoE Qnb QfR Qdl QnD QpE Qp9 QfI QdY Qn3 Ql8 Qjm Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qpr Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 Qcb QjX QmN Qla Qlm QiY Qcv Qcs QfQ QfM Qqh Qor QqD QvE QiO Qft QyH QqZ Qql QuX Qwz.

Import QlJ Qdy Qfo QDP QAq Qiw QrC QFD QCf Qy5 QDl QBG Qmd QD2.

Import QjY QBs Q4U QgT QdT Qlf.

Import QlC Qml Qmm Qi9 QfK Qdj QdM QlE Qih Qjn Qgf QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio QWO QWl Ql2 QJC Q3p.

Import Qlb.


Import QoK QFL QIk Qkc Qf7 Qgg Qj0 QaY3 QaY4 QaY5.

Import QaM QNF QKd.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjg Qol QhF Qar QY QNG QKQ Qcc QbC Qax Qbh QaC QNQ QGJ Qcd Qfy QcSY QeW QcSg QQd Qaq Qas Qm1 Qaz QOf QPd Qbp Qcj QCb QcL QcM Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.





Import QjY Qaz.















Import Qc1.











Import QbD QLA QiB QpH QpM QF0 Qxj Qx1 QAI Qdn QaV QBs Qu0 Qai QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 Qcw QgK Qsm Qbo Qn4 QFb QiL QaM QNF QcSf QcSh Qb0Y QZ6 QZT Qb0W QcSi.
Local Opaque Yi guestAst.
Strategy opaque[Yrp sys_allowed].

Import QaY Qa7 Qbv QD9 Qb3o Qfk Qdn QcI QuJ QcT8 QYW QJt QcoE Qea Qd1u.
Definition Yky4(start:state 64 HostMemory.HostMemory)msg site q sc els e u ls rt val mid c:=
In site[Yhe;YcS] /\q=site/\reached QG.entry_call start site sc/\Ya sc(strlit "m")msg/\
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Yhm els One/\
e=set_locals els(dec_clock sc) /\reached site sc Yhm e/\Ya e(strlit "msg")msg/\
follows_route YoZ Yhm e YdI u/\follows_route[seq_first;conditional_yes]YdI u create_branch u/\
reached QG.entry_call start create_branch u/\reached YdI u create_branch u/\Ya u(strlit "msg")msg/\
QJ.entry_call u(strlit "account_deployable")YD5(Yh guestFn_account_deployable)ls rt/\
evaluate(Yh guestFn_account_deployable,set_locals ls(dec_clock u))=(Some(panSem.Return val),mid) /\
reached create_branch u QcI.creation_body c/\Yl c=Yl mid/\clock c<=clock mid/\
Ya c(strlit "msg")msg/\reached QG.entry_call start QcI.creation_body c.
Theorem Yky5(start c:state 64 HostMemory.HostMemory):mapped start ->
reached QG.entry_call start QcI.creation_body c ->
exists msg site sc els e u ls rt val mid,Yky4 start msg site site sc els e u ls rt val mid c.
Proof.
intros Map Rc;pose proof(proj1 Map)as C.
destruct(YiNs _ _ _ _ _ start c creation_callers C Rc)as(p&v&m&lc&In0&Rv&Mv&Mc&Ec&Eqc&VC).
destruct In0 as[<-|[]].
rename m into msg.
destruct(YeF _ _ _ _ start v create_route_checked C Rv)as(e&Re&Steps).
destruct(YiNs _ _ _ _ _ start e route_callers C Re)as(site&sc&m&els&In2&Rsc&Msc&Me&Enter&Ee&CE).
pose proof(YcSL _ _ _ _(strlit "msg")e v create_route_checked ltac:(vm_compute;reflexivity)(YP _ _ C _ _ Re)Steps)as Lm.
assert(m=msg)by(unfold Ya in Mv,Me;rewrite Mv,Me in Lm;injection Lm as E0;exact(eq_sym E0)).
subst m.
change(follows_route(YoZ++[seq_first;conditional_yes;binding_tail;seq_second])Yhm e creation_call v)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YUP e u p(YP _ _ C _ _ Re)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdI u)by exact(Yn _ _ _ _ _ _ Re(YdO _ _ _ _ _ Prefix)).
pose proof(YGz[seq_first;conditional_yes][binding_tail;seq_second]YdI u creation_call v Suffix)as(q&b&Pick&Rest).
pose proof Pick as Shape;rewrite(proj2 YqO)in Shape.
destruct Shape as(q1&u1&D1&E1&q2&u2&D2&E2&Q&T);cbn[descend]in D1,D2;injection D1 as<-;injection D2 as<-;subst q u2.
assert(b=u)by(inversion E1;subst;inversion E2;subst;reflexivity).
subst b.
pose proof(YdO _ _ _ _ _ Pick)as Inner.
pose proof(Yn _ _ _ _ _ _ Ru Inner)as Rb.
destruct Rest as(cont&z& [= <-] &Bind&f&y& [= <-] &Guard&_&T);subst y.
change(child_run create_branch u YJd z)in Bind;change(child_run YJd z creation_call v)in Guard.
destruct(Yl4 _ _ _ _ _ _ _ _ u z YbVv(YP _ _ C _ _ Rb)Bind)as(pc&ls&rt&val&mid&EnterD&RunD& ->).
assert(Tail:reached create_branch u creation_call v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Guard]).
unfold YJd in Guard;inversion Guard;subst.
lazymatch goal with E:evaluate(If YCq YsT panLang.Skip,_)=(None,_) |- _=>apply YbVu in E;subst end.
pose proof(Qci.entry_body u _ _ _ _ _(YP _ _ C _ _ Rb)EnterD)as Body;change(pc=Yh guestFn_account_deployable)in Body;subst pc.
assert(Mu:Ya u(strlit "msg")msg)
by(unfold Ya in Mv|- *;cbn[set_var set_locals locals]in Mv;rewrite FLOOKUP_UPDATE in Mv;exact Mv).
exists msg,site,sc,els,(set_locals els(dec_clock sc)),u,ls,rt,val,mid.
unfold Yky4.
assert(Late:clock(set_locals lc(dec_clock(set_var(strlit "dep")val(set_locals(locals u)mid))))<=clock mid)by(change(clock mid-1<=clock mid);lia).
repeat match goal with|- _/\ _=>split end;try assumption;try reflexivity.
exact(Yn _ _ _ _ _ _ Tail VC).
Qed.
End QdQ0.

Module QdQ1.
 
 
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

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
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.

Import alignment.
Import QgH QPS Q9M QTN QZh QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QaK Qiy Qak QaG QbI.

Import QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln.

Import Qaf QkT QgI QRx QdW.

Import Qcyq.

Import QcyI Qclt Qcyr Qcys QcGQ QgH Qer.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK.

Import Qew QmU Qb8 QbnM.

Import Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt.

Import QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr.
 
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QuR Qd1u QYW Qpx QuJ Qdn Qfk QcI Qbv QmI QcM Qbz.
 
 

Import Qd2W QczP Qczo QcyO QczX QfT Qoi QmF QdV Qj5 Qas Qbh Qd2X QaN Qmb QCW Qt5 Qfa Qcze Qd2V Qd2E QPS Qd2a.
Local Opaque evaluate Yi guestAst.
 
Import QdQ0 QsI QVj.
Theorem Yky6 input ctxt s0 k lower(c:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->Yhu start(lower+1) ->
lower+1+1<=clock c ->reached QG.entry_call start QcI.creation_body c ->
exists sc bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base,
YNi start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base.
Proof.
intros D start U P Systems Txs Rest TimeP R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yky5 start c M R)as(msg&site&sc&els&e&u&lsd&rtd&val&mid&
In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc).
assert(ToP:reached site sc QcI.creation_body c).
{ exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Steps)(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Pick)DC))). }
pose proof(YaE _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (Yn _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YQx input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YOp input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD9 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNN input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P
(fun m0 Hm=>YXJ input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm)
(YjKa input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))
Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)
as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
exists sc,bo,arr,pl,rows,n,bs,ws,msg,tx,log,buf,dir,floor,fence,first,packet,stop,base;exact Entry.
Qed.
Import QeM QeO Qfm QiJ QBx Qde QvD Qcn Qai Qcf Qau.
Theorem Yky7:covered_starts(fun _ _ s0 k=>forall c,reached QG.entry_call(set_clock k s0)QcI.creation_body c ->Y2N c).
Proof.
refine(YbZ _ _ _(YaA _ _ Yhr(YaA _ _(Yqv 3 _ Yc3)(Yqv 3 _ YfK)))).
intros input ctxt s0 k(D&Facts&Meter&_)c Root.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+3)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(Yky6 input ctxt s0(k+3)1(Yhw 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (Yos 3 _ _ _ _ Root))
as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Cold&_) &_).
exact(Y8q _ _ _ Cold).
Qed.
End QdQ1.

Module QdQ2.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbE7 Qci QdPj QVj QU QdPm QdPn QaL Qdk Qtm Qd5w QcU9 QdPo QdQ1 QcI QdG2 QjV Quf Qag QaH QcN QY.
Local Abbreviation creation:=(Yh guestFn_process_create_message).
Lemma creation_direct_memory(c x:S)q args:mapped c ->
lreach creation c q x ->YN q(strlit "destroy_storage")args ->
Yy x=Yy c.
Proof.
intros M L H.
cbv[Yh guestFn_process_create_message body]in L.
destruct(QjV.YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&_&_&Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(QdHW.Y1n c _ _ b ls rt Yb9z M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(QdG2.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&_&_&Tail).
destruct(QdG2.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z&_&Later)].
- destruct(QdG2.lreach_plain _ _ _ _ _ First)as(_& ->).
exact(Ykxi _ _ _ Run).
- pose proof(QdG2.Yk3A _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Theorem direct_creation_destroy:covered_starts(fun _ _ s0 k=>
outside_writer(set_clock k s0)creation(strlit "destroy_storage")).
Proof.
refine(YbZ _ _ _(YaA _ _ Yc3 Yky7)).
intros input ctxt s0 k((M&_) &Empty)c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(Yac _ _ _ _ L)as Lex.
pose proof(YP _ _(proj1 Mc)_ _ Lex)as Cx.
destruct(Yklf x args b ls rt Cx E)as(-> &_).
destruct(YjVF(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_& ->).
pose proof(Yn _ _ _ _ _ _ R(QcR.YbK _ _ _ _ _ _ _ _ _ Lex H E))as Site.
right;refine(Ykxm _ _ M Site _).
destruct(Empty c R)as(tx&tab&Ts& (Access&Slot) &Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ Yan x tx 32 tab/\Yd6 x tab).
unfold Yan,Yd6,Yj;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End QdQ2.

Module QdQ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL QVj QsI QjV Qky Qjd Qb3A QbJ QZ QY.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcG1 Qa2 QdG2.
Local Abbreviation increment:=(Yts(strlit "increment_nonce")[Var Local(strlit "target")]).
Local Abbreviation clear:= (Yts(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YhpO)).
Theorem Yky8 {F}(en site:state 64 F)msg tx fence q args:
mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->
lreach creation_body en q site ->YN q(strlit "increment_nonce")args ->
exists z,reached creation_body en YhpO z/\
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],z)=(None,site) /\
reached creation_body en(Seq increment Ye1)site/\
args=[Var Local(strlit "target")] /\
Yy z=Yy en/\memaddrs z=memaddrs en/\be z=be en/\
forall key,Yj en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path Here.
change(lreach(DecCall(strlit "snapshot")One(strlit "state_snapshot") []target_decl)en q site)in Path.
destruct(YgU _ _ _ _ _ _ _ _ Path)as[(-> &_)|(p&ls&rt&value&mid&Ent&Snap&S1&S2&DecPath)].
{ destruct Here as[X _];discriminate. }
assert(Step:child_run creation_body en target_decl(set_var(strlit "snapshot")value(set_locals(locals en)mid))).
{ cbv[creation_body Yh guestFn_process_create_message body];econstructor;eassumption. }
destruct Ent as(vs&Args&Look&Tick).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(YbQ 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D&_&B&_).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
destruct(QdG2.lreach_dec _ _ _ _ _ _ _ _ _ DecPath Here)as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(Ye9 v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear YhpO)caller)
by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(QdG2.YKL _ _ _ _ _ _ _ SeqPath Here eq_refl)as(z&Clear&Rest).
assert(Rz:reached creation_body en YhpO z)by(eapply reached_child;[exact Rc|econstructor;exact Clear]).
unfold YhpO in Rest.
destruct(QdG2.YKL _ _ _ _ _ _ _ Rest Here eq_refl)as(marked&ExecuteMark&Next).
destruct(QdG2.lreach_seq _ _ _ _ _ _ _ Next Here)as[Plain|(y&_&Bad)].
2:{ pose proof(QdG2.Yk3A _ _ _ _ _ _ Bad Here)as X;vm_compute in X;discriminate. }
destruct(QdG2.lreach_plain _ _ _ _ _ Plain)as(-> & ->).
destruct Here as[_ Eq];subst args.
assert(AtMark:reached creation_body en(Seq increment Ye1)marked)by(eapply reached_child;[exact Rz|econstructor;exact ExecuteMark]).
destruct(Y5L caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YC3 en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YO9(set_locals env(dec_clock caller))fin v Md(Y8q _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact ExecuteMark|split;[exact AtMark|split;[reflexivity|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YIq d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yj mid msg 32=Word w)in ReadCell;unfold Yj in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yj en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdQ3.

Module QNc.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import Qao QjF QOo.
 
Local Abbreviation destruct_body:=(Yh guestFn_op_selfdestruct).
Local Abbreviation finish_body:=(Yh guestFn_finish_child).
Definition destruct_reach:=Eval vm_compute in Yud destruct_body.
Definition finish_reach:=Eval vm_compute in Yud finish_body.
 
Definition cut_before l f:=no_destroy l f&&negb(bool_decide(f=strlit "modify_state_commit")).
Lemma destruct_through {F}(s:state 64 F):code s=Yi ->
(forall x args b ls rt c,reached destruct_body s c x ->YN c(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->
cheap_destroys destruct_body s.
Proof.
intros C All;refine(cheap_through[strlit "move_ether"](cut_before destruct_reach)destruct_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
Lemma finish_through {F}(s:state 64 F):code s=Yi ->
(forall x args b ls rt c,reached finish_body s c x ->YN c(strlit "set_code")args ->QJ.entry_call x(strlit "set_code")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->
cheap_destroys finish_body s.
Proof.
intros C All;refine(cheap_through[strlit "set_code"](cut_before finish_reach)finish_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
End QNc.

Module QMc.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import Qa2 Qao QaU Qbq QQ.
 
Fixpoint Ykl1(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>Ykl1 a&&Ykl1 b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>Ykl1 b
|Call(Some(_,Some _))_ _=>false
|_=>true end.






 
End QMc.

Module QdQ4.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qax Quf QjF QGf QOo Qlk QMc QdW Qa2 Qao QaU Qbq QQ QN Qcx.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
 
Lemma call_marked f c args:YN c f args ->invokes f c=true.
Proof. intro H;destruct c;cbn in H;try contradiction;destruct H as[->_];apply bool_decide_spec;reflexivity. Qed.
Lemma run_code {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->code s=Yi ->code t=Yi.
Proof. intros E C;rewrite<-C;exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ E)))))))). Qed.
Section Down.
Variables(mark:prog 64->bool)(allowed:funname->bool).
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Context {F:Type}.
Lemma outside_run p(s:state 64 F)q u:code s=Yi ->excludes_site mark allowed p=true ->mark q=true ->reached p s q u ->False.
Proof. intros C X Q R;pose proof(YaT mark allowed closed p s q u C X R);congruence. Qed.
Lemma down_dec v sh e b(s:state 64 F)q u:mark(Dec v sh e b)=false ->mark q=true ->reached(Dec v sh e b)s q u ->
exists val,eval s e=Some val/\reached b(set_var v val s)q u/\fst(evaluate(Dec v sh e b,s))=fst(evaluate(b,set_var v val s)) /\reached(Dec v sh e b)s b(set_var v val s).
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst.
match goal with H:eval s e=Some ?v0|-_=>rename v0 into val;rename H into Ev end;exists val;split;[exact Ev|split;[exact Later|split;[|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Ev;rewrite(proj2(bool_decide_spec _)eq_refl).
match goal with|-_=fst(evaluate(?p,_))=>destruct(evaluate(p,set_var v val s))as[r0 t0]eqn:Run;change(evaluate(p,set_locals(locals s|+(v,val))s)=(r0,t0))in Run end.
rewrite Run;reflexivity.
Qed.
Lemma down_seq a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yi ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed a=true ->
exists m,evaluate(a,s)=(None,m) /\reached b m q u/\fst(evaluate(Seq a b,s))=fst(evaluate(b,m)).
Proof.
intros R C N Q X;destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(m&Run&In)];[destruct(outside_run _ _ _ _ C X Q In)|].
exists m;split;[exact Run|split;[exact In|]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Run.
assert(Fix:fix_clock s(None,m)=(None,m))by(rewrite<-Run;apply fix_clock_evaluate);rewrite Fix;reflexivity.
Qed.
Lemma down_left a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yi ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed b=true ->reached a s q u.
Proof.
intros R C N Q X;destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(m&Run&In)];[exact In|].
destruct(outside_run b m _ _(run_code _ _ _ _ Run C)X Q In).
Qed.
Lemma down_call key sh f args b(s:state 64 F)q u:reached(DecCall key sh f args b)s q u ->code s=Yi ->mark(DecCall key sh f args b)=false ->mark q=true ->allowed f=true ->
exists val m,reached b(set_var key val(set_locals(locals s)m))q u/\code m=Yi/\fst(evaluate(DecCall key sh f args b,s))=fst(evaluate(b,set_var key val(set_locals(locals s)m))).
Proof.
intros R C N Q A;destruct(step_call _ _ _ _ _ _ mark _ _ N Q R)as[(body&ls&rt&En&In)|(body&ls&rt&val&m&En&Run&S1&S2&In)].
- destruct(outside_run body(set_locals ls(dec_clock s))_ _ C(Yeq mark allowed closed s f args body ls rt C En A)Q In).
- exists val,m;split;[exact In|split;[exact(run_code _ _ _ _ Run C)|]].
destruct En as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate,Run.
rewrite(proj2(bool_decide_spec _)S1),(proj2(bool_decide_spec _)S2).
match goal with|-_=fst ?e'=>destruct e' as[r0 t0]eqn:Last end.
reflexivity.
Qed.
Lemma down_if e a b(s:state 64 F)q u:mark(If e a b)=false ->mark q=true ->reached(If e a b)s q u ->
exists w,eval s e=Some(ValWord w) /\reached(if negb(bool_decide(w=n2w 0))then a else b)s q u/\
fst(evaluate(If e a b,s))=fst(evaluate(if negb(bool_decide(w=n2w 0))then a else b,s)) /\reached(If e a b)s(if negb(bool_decide(w=n2w 0))then a else b)s.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst;eexists;split;[eassumption|split;[exact Later|split;[|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];match goal with H:eval _ e=_|-_=>rewrite H;cbn[ValWord];destruct(negb _);reflexivity end.
Qed.
Lemma down_handled dst tag key h f args(s:state 64 F)q u:reached(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s q u ->
code s=Yi ->mark(panLang.Call(Some(dst,Some(tag,(key,h))))f args)=false ->mark q=true ->excludes_site mark allowed h=true ->
exists body ls rt,QJ.entry_call s f args body ls rt/\reached body(set_locals ls(dec_clock s))q u/\reached(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s body(set_locals ls(dec_clock s)).
Proof.
intros R C N Q X;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst;[do 3 eexists;split;[eassumption|split;[exact Later|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]|].
match goal with H:evaluate(_,_)=(Some(Exception _ _),_) |-_=>pose proof(run_code _ _ _ _ H C)as Cu end.
refine(match outside_run _ _ _ _ _ X Q Later with end);exact Cu.
Qed.
End Down.




 
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Definition create_family:=Eval vm_compute in Yud create_body.
Example create_family_checked:forallb(YaG code_call(in_list create_family))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.


Example setter_allowed:in_list create_family(strlit "set_code")=true.
Proof. vm_compute;reflexivity. Qed.
End QdQ4.

Module QdQ5.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qax Quf QjF QGf QOo Qlk QMc QdW Qa2 Qao QaU Qbq QQ QN Qcx.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
Import QdQ4.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Lemma slot_here {F}k w(s:state 64 F):Ya(set_var k(ValWord w)s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma slot_next {F}k x v w(s:state 64 F):k<>x ->Ya s x w ->Ya(set_var k v s)x w.
Proof. intros N H;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]. Qed.
Ltac slot:=repeat first[eassumption|apply slot_here|apply slot_next;[discriminate|]].
 
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Definition finish_family:=Eval vm_compute in Yud finish_code.
Definition no_create f:=in_list finish_family f&&negb(bool_decide(f=strlit "create_finish")).
Example no_create_checked:forallb(YaG code_call no_create)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma loaded_word {F}(s:state 64 F)x base off val:eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w off)]))=Some val ->Ya s x base ->
exists w,val=ValWord w/\Yj s base off=panSem.Word w.
Proof.
intros E H.
assert(A:eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])=Some(ValWord(base+n2w off)%w)).
{ exact(QU.Ybd s x base(n2w off)H). }
assert(W:exists w,val=ValWord w).
{ cbn[eval]in E;change(match eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])with Some(Val(Word w0))=>mem_load One w0(memaddrs s)(memory s)|_=>None end=Some val)in E||idtac.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
cbn in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
injection E as<-;match goal with|-exists w,Val ?m=_=>let q:=fresh in destruct m as[q];exists q;reflexivity end. }
destruct W as(w& ->);exists w;split;[reflexivity|exact(Ymk s _ _ _ A E)].
Qed.
Lemma cmp_equal {F}(s:state 64 F)e k w:eval s(panLang.Cmp asm.Equal e(panLang.Const k))=Some(ValWord w) ->
exists x,eval s e=Some(ValWord x) /\w=if bool_decide(x=k)then n2w 1 else n2w 0.
Proof.
intro E;cbn[eval]in E;destruct(eval s e)as[val|]eqn:V;[|discriminate E].
destruct val as[m| |];try discriminate E;destruct m as[x].
exists x;split;[reflexivity|];injection E as<-;try reflexivity;unfold asm.word_cmp;cbn;reflexivity.
Qed.
Local Ltac settle B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:negb b=true)by exact B;rewrite E in H;clear E end.
Local Ltac settle_no B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:b=true)by exact B;rewrite E in H;cbn[negb]in H;clear E end.
Definition first_part:prog 64:=match finish_code with
Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a _))))))))))) =>a|_=>panLang.Skip end.
End QdQ5.

Module QdQ6.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qax Quf QjF QGf QOo Qlk QMc QdW Qa2 Qao QaU Qbq QQ QN Qcx.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
Import QdQ4.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Import QdQ5.
Local Abbreviation finish_code:=(Yh guestFn_finish_child).




 
End QdQ6.

Module QdQ7.
Import Qux Qdr.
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
Import extra.
Import alist.
Import QaA Qgd Qb2 QIF QbiQ Qb6 Qqp QbfY Qbii QbfZ Qar QY QT QU QrX QaC Qcb QQ Qab QJ QaV Qac Qni QCo QcYO QcUv QcQH QhH QiD Qaa QaI QN Qaq QHJ Qbp Qct QmR Qk6 Qas Q6Z QcM QfJ.
Import words alignment.

Import QbL9 Q5u QcH Qpe QbLB QbL Qaf Qyg Qac Qbo QbLA QHJ Qad Qaip Qay Qwx Qdr QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae QcYJ QcYK QcYL QcYN QcYP QcUv QhH QEl Qar Qcd Qai QaC QgZ Qa8.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qah Qcav Q3L Qbk QJU QJb QaT Qax Quf Qbii Qa9 QRv QdF Qef QjF QOo Qlk QdPX QNc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
 
Local Abbreviation root:=(Yh guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation guard_step:=(If Y4M YHD panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
 
Section Middle.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached YiD s(Yh guestFn_jset)x ->
Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->
Yj x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Lemma setter_middle u:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->
evaluate(guard_step,s)=(None,u) ->P s ->P u.
Proof.
intros Ts Hash Code Len Test Ps.
pose proof(reached_root YiD s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run guard_step account_step s))as Guard.
destruct(Yqd _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached YiD s YHD s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y4M YHD panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfsk s u hp tx hash ptr n M H Max Ts Hash Code Len Install)
as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YQ _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot
(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(change(scratchStart<=w2n a0)in A0;lia))Ps)Ev).
Qed.
End Middle.
 
Definition updates_mark(p:prog 64):bool:=Ypv p YiD.
Definition code_reach:=Eval vm_compute in Yud root.
Example updates_shape:YiD=Seq guard_step account_step.
Proof. reflexivity. Qed.
Example code_cut_checked:
forallb(cut_entry updates_mark YkO(cut_before code_reach))(functions guestAst)=true/\
Ye7 updates_mark YkO(cut_before code_reach)root=true/\
Ye7 updates_mark YkO(cut_before code_reach)(Yh guestFn_destroy_storage)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example code_selected:YeZ updates_mark root=[YiD;YiD].
Proof. vm_compute;reflexivity. Qed.
Example updates_separate:forallb(YaG updates_mark(in_list code_reach))(functions guestAst)=true/\
forallb(fun f=>membc f code_reach)(Qci.callees root)=true/\
forallb(fun g=>forallb(fun f=>membc f code_reach)(Qci.callees(Qci.bodyof g)))code_reach=true/\
forallb(separated updates_mark(in_list code_reach))(Qci.subs root)=true/\
forallb(fun g=>forallb(separated updates_mark(in_list code_reach))(Qci.subs(Qci.bodyof g)))code_reach=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example updates_marked:updates_mark YiD=true.
Proof. vm_compute;reflexivity. Qed.


Example Ykhs:forallb(YaG YkO(cut_before code_reach))(functions guestAst)=true/\excludes_site YkO(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example code_hash_checked:forallb(fun d=>negb(cut_before code_reach(fst d))||keeps_key(strlit "empty_code_hash")(cut_before code_reach)(fst(snd(snd d))))(functions guestAst)=true/\keeps_key(strlit "empty_code_hash")(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example route_marks:YkO(Seq guard_step account_step)=false/\YkO(Yh guestFn_destroy_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:Ygu).


End TrackCache.
End QdQ7.

Module QdQ8.
Import Qux Qdr.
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
Import extra.
Import alist.
Import QaA Qgd Qb2 QIF QbiQ Qb6 Qqp QbfY Qbii QbfZ Qar QY QT QU QrX QaC Qcb QQ Qab QJ QaV Qac Qni QCo QcYO QcUv QcQH QhH QiD Qaa QaI QN Qaq QHJ Qbp Qct QmR Qk6 Qas Q6Z QcM QfJ.
Import words alignment.

Import QbL9 Q5u QcH Qpe QbLB QbL Qaf Qyg Qac Qbo QbLA QHJ Qad Qaip Qay Qwx Qdr QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae QcYJ QcYK QcYL QcYN QcYP QcUv QhH QEl Qar Qcd Qai QaC QgZ Qa8.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qah Qcav Q3L Qbk QJU QJb QaT Qax Quf Qbii Qa9 QRv QdF Qef QcR QjF QOo Qlk QdPX QNc Qux Qdr Qb6 QDI QbUm Qar QY QT QU QZ QbA4 QaC QQ QwZ QJ QCo QhH Qvu QN Qbp Qct Qae QmR Qk6 Qas Q6Z QcM QfJ QbiT Qbfx QbiQ QdW QaV Qkt QaU Qbq Qa2 Qao Qcx QaF Qap QcUv QGf QMc QdQ4 QdQ5 QdQ6 QdQ7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
 
 
Example hash_name_kept:forallb(fun d=>negb(in_list code_reach(fst d))||keeps_key(strlit "empty_code_hash")(in_list code_reach)(fst(snd(snd d))))(functions guestAst)=true/\keeps_key(strlit "empty_code_hash")(in_list code_reach)setter=true.
Proof. vm_compute;split;reflexivity. Qed.


Example updates_inside:excludes_site updates_mark(in_list code_reach)(If Y4M YHD panLang.Skip)=true/\excludes_site updates_mark(in_list code_reach)(writer_body code_rest)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition after_alloc:prog 64:=match setter with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition after_hash:prog 64:=match after_alloc with Seq _ b=>b|_=>panLang.Skip end.
Example updates_later:updates_mark setter=false/\updates_mark after_alloc=false/\updates_mark after_hash=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma setter_shaped {F}(e u:state 64 F):code e=Yi ->FLOOKUP(locals e)(strlit "amount")=None ->
(forall v,FLOOKUP(globals e)(strlit "empty_code_hash")=Some v ->shape_of v=One) ->reached setter e YiD u ->amount_shaped u.
Proof.
intros C NoAmount Hash R.
pose proof(Yak _ _(proj1 hash_name_kept)setter e _ u C(proj2 hash_name_kept)R)as(_&Keep).
destruct(step_call _ _ _ _ _ e updates_mark _ u(proj1 updates_later)updates_marked R)as[(b&ls&rt&En&In)|(b&ls&rt&hv&m&En&Run&Sh&_&R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(Yeq _ _(proj1 updates_separate)e _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(run_code _ _ _ _ Run C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ u R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(m2&Hashed&R2&_).
assert(C2:code m2=Yi)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(down_call updates_mark _(proj1 updates_separate)_ _ _ _ _ _ _ u R2 C2(proj2(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(ev&m3&R3&C3&_).
match type of R3 with reached _ ?st _ _=>assert(u=st)as Same end.
{ destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
change(child_run(Seq(If Y4M YHD panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")ev(set_locals(locals m2)m3))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later). }
assert(L1:FLOOKUP(locals m2)(strlit "amount")=None/\FLOOKUP(locals m2)(strlit "h")=Some hv).
{ match type of Hashed with evaluate(?q,?st)=_=>
pose proof(Ylt(strlit "amount")q eq_refl _ _ _ Hashed Logic.I)as A1;pose proof(Ylt(strlit "h")q eq_refl _ _ _ Hashed Logic.I)as A2 end.
rewrite A1,A2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact NoAmount|reflexivity]. }
split;[|split].
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "amount")=Some v)in V;rewrite(proj1 L1)in V;discriminate V.
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "h")=Some v)in V;rewrite(proj2 L1)in V;injection V as<-;exact Sh.
- intros v V;rewrite Keep in V;exact(Hash v V).
Qed.
 
Definition setter_mark(p:prog 64):bool:=Ypv p setter.


Definition no_setter f:=in_list finish_family f&&negb(bool_decide(f=strlit "create_finish")||bool_decide(f=strlit "set_code")).








Lemma excluded_inside {F} mark allow root(h:state 64 F)c x:forallb(YaG mark allow)(functions guestAst)=true ->code h=Yi ->
excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(YC7 mark allow Table p s q u(YP _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->YN c f args ->allow f=true.
Proof.
destruct c;cbn[YN excludes_site];try contradiction;intros Ok[<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.


Section TrackCache.
Context(cacheTag:Ygu).


End TrackCache.
End QdQ8.

Module QdQ9.
Import Qux Qdr.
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
Import extra.
Import alist.
Import QaA Qgd Qb2 QIF QbiQ Qb6 Qqp QbfY Qbii QbfZ Qar QY QT QU QrX QaC Qcb QQ Qab QJ QaV Qac Qni QCo QcYO QcUv QcQH QhH QiD Qaa QaI QN Qaq QHJ Qbp Qct QmR Qk6 Qas Q6Z QcM QfJ.
Import words alignment.

Import QbL9 Q5u QcH Qpe QbLB QbL Qaf Qyg Qac Qbo QbLA QHJ Qad Qaip Qay Qwx Qdr QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae QcYJ QcYK QcYL QcYN QcYP QcUv QhH QEl Qar Qcd Qai QaC QgZ Qa8.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qah Qcav Q3L Qbk QJU QJb QaT Qax Quf Qbii Qa9 QRv QdF Qef QcR QjF QOo Qlk QdPX QNc Qux Qdr Qb6 QDI QbUm Qar QY QT QU QZ QbA4 QaC QQ QwZ QJ QCo QhH Qvu QN Qbp Qct Qae QmR Qk6 Qas Q6Z QcM QfJ QbiT Qbfx QbiQ QdW QaV Qkt QaU Qbq Qa2 Qao Qcx QaF Qap QcUv QGf QMc QdQ4 QdQ5 QdQ6 QdQ7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Import Qva QbI QdQ8.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
 
Lemma code_hash_word input ctxt s0 k p(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p s ->forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One.
Proof.
intros D R v V.
destruct(YqJ _ _ _ _(strlit "empty_code_hash")R(YZg input ctxt s0 k D _ ltac:(right;left;reflexivity)))as(w&W).
rewrite W in V;injection V as<-;reflexivity.
Qed.
Section TrackCache.
Context(cacheTag:Ygu).


End TrackCache.
End QdQ9.

Module QdQA.
 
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yts(strlit "increment_nonce")[Var Local(strlit "target")])Ye1).

Import QmR Qk6 Qcl9 QuR QdQ3 Qlk QdPX QjF QdQ9 Qa2 Qa9 Qao.
Lemma nonce_locals ls rt(key:word 64):
lookup_code Yi(strlit "increment_nonce") [ValWord key]=Some(Yh guestFn_increment_nonce,(ls,rt)) ->
FLOOKUP ls(strlit "amount")=None/\ FLOOKUP ls(strlit "h")=None.
Proof.
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Decl;destruct(_&&_)%bool;[|discriminate].
intros[= <- <-];split;vm_compute;reflexivity.
Qed.
Theorem priced_creation_nonce stamp input ctxt initial k(entry marked:S)q args b ll rt msg bs pl rows n bo arr tx log buf fence first owns world kb X st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yem st ->reached Yem st creation_body entry ->
Ya entry(strlit "msg")msg ->YBX entry bs tx log msg fence first owns ->
Yaw entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->
lreach creation_body entry q marked ->YN q(strlit "increment_nonce")args ->
QJ.entry_call marked(strlit "increment_nonce")args b ll rt ->
Ydp stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
cheap_destroys b(set_locals ll(dec_clock marked)).
Proof.
intros D start U P Init Route Msg
(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Here Enter Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Init)Route)as M.
destruct(Yky8 _ _ _ _ _ _ _ M Msg Storage Path Here)as(z&AtZ&Execute&AtMark& -> &Data&Dom&Byte&Named).
clear Path Here.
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
destruct(Y5L z marked _ _ Execute)as(pc&ls&sh&rv&fin& (argv&Actual&Lookup&Tick) &Body&Shape& ->).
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
assert(Amount:amount_shaped u).
{ split;[|split].
- intros v L;change(FLOOKUP ll(strlit "amount")=Some v)in L;rewrite(proj1(nonce_locals _ _ _ Look))in L;discriminate.
- intros v L;change(FLOOKUP ll(strlit "h")=Some v)in L;rewrite(proj2(nonce_locals _ _ _ Look))in L;discriminate.
- exact(code_hash_word input ctxt initial k _ u D(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ Route V))). }
exact(attempt_writer_destroys stamp nonce_rest account_reach(fun _=>false)nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through)))
X world kb input ctxt initial k st u key 0 bs pl rows n bo arr tx log buf msg fence first
D Init(Yn _ _ _ _ _ _ Route V)U P Mm Amount Tu Arg(or_intror Ku)J Sponge(fun _ _ _=>N.le_0_l _)
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
End QdQA.

Module QdQB.
 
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yts(strlit "increment_nonce")[Var Local(strlit "target")])Ye1).

Import QmR Qk6 Qcl9 QuR QdQ3 Qlk QdPX QjF QdQ9 Qa2 QdQA QdPm QdQ1 QdQ0 Qd2E QeM QeO Qfm QiJ QBx Qde QvD Qcn Qai Qcf Qau QaY QbC Qa9 Qao.
Theorem covered_creation_nonce:covered_starts(fun _ _ s0 k=>
outside_writer(set_clock k s0)creation_body(strlit "increment_nonce")).
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3) (YaA _ _(Yqv 3 _ Yc3)(Yqv 3 _ YfK)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+3)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(Yky6 input ctxt s0(k+3)1(Yhw 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (Yos 3 _ _ _ _ Root))
as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry).
destruct Entry as(_&Sp&Pl&_& (BL&Lb&Ba&Atx&_) &_&Key&_&_&_&Msg&Seed&Links&_& (ws0&kb&X&Old) &_).
destruct(YXS bs pl rows n bo arr tx log buf msg fence first ws0 kb X(Yhw 3 c)Old)as(stamp&Pin).
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites0))as(U0&P0).
destruct(Yky5 _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(Y8J _ _(proj1 M0)(Yn _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Steps)(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Pick)DC)))as Route.
assert(LX:w2n log+YJ<=w2n tx)by lia.
right;exact(priced_creation_nonce stamp input ctxt s0 k c x q args b ll rt msg bs pl rows n bo arr tx log buf fence first base ws0 kb X st
D U0 P0 Init Route Msg(Yhr8(Yhw 3 c)c _ _ _ _ _ _ _ eq_refl Seed) (YG3(Yhw 3 c)c eq_refl eq_refl eq_refl Links)BL ltac:(lia)ltac:(lia)ltac:(lia)L H E(pinned_frame stamp(Yhw 3 c)c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Pin)e R).
Qed.
End QdQB.

Module QdQC.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbE7 Qci QdPj QVj QU QdPm QdPn QaL Qdk Qtm Qd5w QcU9 QdPo QdQ2 QdQB.
Definition Yky9 p f:=covered_starts(fun _ _ s0 k=>outside_writer(set_clock k s0)p f).
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem YkyA:
Yky9(Yh guestFn_frame_prologue)(strlit "move_ether") ->
Yky9(Yh guestFn_process_create_message)(strlit "create_finish") ->
Yky9 tx(strlit "clear_account_preserving_balance") ->
Yky9 tx(strlit "increment_nonce") ->
Yky9 tx(strlit "create_ether") ->
Yky9 tx(strlit "set_account_balance") ->
covered_starts(fun _ _ s0 k=>YkxY(set_clock k s0)).
Proof.
intros Move Finish Clear Nonce Credit Balance.
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(YbZ _ _ _(YaA _ _ Yc3
(YaA _ _ Move(YaA _ _ Finish(YaA _ _ Ykxo
(YaA _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k((M&_) &V&F&D&N&C).
pose proof(route_process_message _ M(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
apply Ykxd.
- refine(YbZ _ _ _(YaA _ _ Yc3(YaA _ _ Call
(YaA _ _ Clear(YaA _ _ Nonce(YaA _ _ Credit Balance)))))).
intros input ctxt s0 k((M&_) &P&C&N&E&B);exact(route_process_transaction _ M C P N E B).
- refine(YbZ _ _ _(YaA _ _ Yc3 Call)).
intros input ctxt s0 k((M&_) &P);exact(route_process_unchecked_system_transaction _ M P).
Qed.
End QdQC.

Module QdQD.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbE7 Qci QdPj QVj QU QdPm QdPn QaL Qdk Qtm Qd5w QcU9 QdPo QdQ1 QcI QdG2 QjV Quf Qag QaH QcN QY.
Local Abbreviation creation:=(Yh guestFn_process_create_message).
Import Qdn QdCz QdCe.
Local Abbreviation ending:=(strlit "create_finish").
Lemma YkyB(c x:S)q args:
lreach creation c q x ->YN q ending args ->
exists u,reached creation c Yjk u/\lreach Yjk u q x.
Proof.
intros L H;cbv[Yh guestFn_process_create_message body]in L.
destruct(QjV.YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&Sh&Shape&Lex)].
{ destruct H as[Bad _];discriminate. }
destruct(QdG2.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&Read&Good&Tail).
destruct(QdG2.YKL _ _ _ _ _ _ _ Tail H eq_refl)as(w&Clear&A).
destruct(QdG2.YKL _ _ _ _ _ _ _ A H eq_refl)as(y&Mark&B).
destruct(QdG2.YKL _ _ _ _ _ _ _ B H eq_refl)as(z&Inc&C).
destruct(QjV.YgU _ _ _ _ _ _ _ _ C)as[(-> &_)|(p&loc&sh&child&last&En&Child&Hc&Hs&End)].
{ destruct H as[Bad _];discriminate. }
exists(set_var(strlit "child")child(set_locals(locals z)last));split;[|exact End].
apply Yac;cbv[Yh guestFn_process_create_message body].
eapply lrs;[|eapply l_cont;[exact En|exact Child|exact Hc|exact Hs]].
eapply lrs;[|eapply l_seqr;exact Inc].
eapply lrs;[|eapply l_seqr;exact Mark].
eapply lrs;[|eapply l_seqr;exact Clear].
eapply lrs;[|eapply l_dec;[exact Read|exact Good]].
eapply lrs;[apply lr0|eapply l_cont;eassumption].
Qed.
Definition finish_names:=[strlit "set_code"].
Definition YkyC f:=harmless f||bool_decide(f=strlit "create_finish")||bool_decide(f=strlit "set_code").
Example finish_closed:forallb(Ywg finish_names YkO YkyC)(functions guestAst)=true/\
excludes_site YkO YkyC Yjk=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Abbreviation setter:=(Yh guestFn_set_code).
End QdQD.

Module QdQE.
Import QdCo QQg QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.
Import QgH QPS Q9M QTN QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyI QcyM QclS Qclm QWz QczO Qcm5 Qaf QkT QgI QRx QdW QczN QcG Qdx Qcs Ql3 Qcq QcyN QczP QczQ QczM Qcm4 QczR Qoi QnJ QlG QmL QfT QwD Qj5 QdV QcM QhF Ql7 Qb9 Qn7 QcL QaH Qas Qa5 Qio Qcj Qbb QaA QaW Qbd QaR QZ QbN Qax QfO Qft QaS QcY QaI Qcyv Qcyt Qcyr QczS Qczg Qczh Qcyu Qckx Qclg Qckg QuL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK Qer.

Import Qew QeC Qt5 QmF Qb8 Qan Qcm Qba Qb5q Qb5u Qckw.


Import Qczj Qczl QciE Qcho QAF Qcyw Qdk Qjs QMV QaF Qczi Qfn QcSJ Qxs.
 
Import QaF3 QQg Qcyt Qd2V Qd2E Qd2Z Qd2a Qd2f Qd2B QdBz Qczm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example depth_floor_checks:YjS[]YaY=true/\YhI YaY=true/\excludes_site YlQ Yl2 YaY=true.
Proof. vm_compute;auto. Qed.
 

Import Qckx Qckw QdCn QdCH QdCF Qcyu Qn7 QrP QhH QIR QZ5 Ql7 QcM QhF Qfy QcW Qas Qckr.
Theorem YkyD input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p depth finish h done last:S)child v ret bank:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
reached QG.entry_call start Yax p ->
YCr start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->
YBy start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->
YEI p dir arr tx owns ->
reached preparation p YaY depth ->Yy depth=Yy p ->
evaluate(YaY,depth)=(Ydt true v,finish) ->cut<=clock finish ->
reached Yax p Yj0 h ->Yl h=Yl finish ->
Ya h(strlit "msg")msg ->Ya h(strlit "prep_reservoir")bank ->
evaluate(Yj0,h)=(Some(panSem.Return ret),done) ->Yl last=Yl done ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last/\Yy2 last msg.
Proof.
intros D start U P Rp Orders Open ReadsP To Entry Body Cut Hh Hf MsgH Bank Handle End.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof(path_mapped _ _ _ _ Mp Hh)as Mh.
destruct Open as(Origin&Names& (Layout&Link&Handles&Linked&Msg&_) &Live&Fields& (Env&Empty&Zero&Place) &Fee&Bag).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(LogTx:w2n log+YJ<=w2n tx)by lia.
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I;apply Protect;left;exact I).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(StateP:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p)
by exact(conj Live(conj Fields(conj Fee(conj Bag Active)))).
pose proof(Yn _ _ _ _ _ _(YrH p)To)as Depth.
pose proof(Yn _ _ _ _ _ _ Rp Depth)as Rd.
pose proof(path_mapped _ _ _ _ Mp Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbh.reached_byte_order _ _ _ _ Depth)as Byte.
destruct(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p depth Pack Region Room BsLog LogTx Mp Entry Dom Byte StateP)
as(LiveD&FieldsD&FeeD&BagD&ActiveD).
pose proof(f_equal fst Entry:memory depth=memory p)as MemD.
pose proof(f_equal snd Entry:globals depth=globals p)as GlD.
destruct(YES start depth(proj1 M)Rd)as(_&rec&Cur&Order).
pose proof Layout as(_&_&rec1&Cur1&Gap).
assert(rec1=rec)by(rewrite GlD,Cur1 in Cur;now injection Cur).
subst rec1.
assert(Cap:w2n rec<=w2n(child+n2w 112)%w).
{ destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SrcD:QuR.wrapper_packet_origin start cut YaY depth msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Depth))))))). }
destruct(Qd2B.creation_depth_live input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish true v child(w2n rec)
D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)BsLog LogTx ltac:(lia)SrcD Rd Order Cap Rec Body Cut Room Span Protect ActiveD
ltac:(unfold Yj;rewrite MemD;exact Env)ltac:(unfold Yj;rewrite MemD;exact Empty)ltac:(unfold Yj;rewrite MemD;exact Zero)
(YIn p depth msg ltac:(unfold Yj;now rewrite MemD)Place)
BsKey KeyLog FeeD(proj1(proj1 FeeD))BagD LiveD FieldsD)as(_& (LiveF&_) & ((Links&Journal) &St) &_&_&FrameMsg&Band).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish h Hf LiveF)as LiveH.
assert(LinksH:Yaw h)by exact(Yce finish h Hf Links).
assert(NamesH:Ybt h log)by exact(Names _ _ Hh).
assert(NamesF:Ybt finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(ActiveT:Yam finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(Yej finish bs tx msg fence first _ owns(proj1(proj1 LiveF))Sub).
destruct(YjKd finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveT Src LogTx NamesF St Journal)
as(address&Fresh).
pose proof Fresh as(prior& (rn&State) &Below).
assert(Rows:Yrl finish bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior)
by(exists rn,[];exact State).
pose proof(f_equal(@globals _ _)Hf:globals h=globals finish)as Gh.
pose proof(f_equal(@memory _ _)Hf:memory h=memory finish)as MemH.
assert(Limit:YyI h dir(w2n tx)).
{ destruct ReadsP as(parts&records&zones&ix&Frozen&Pieces).
pose proof Frozen as(hf&DirF&_).
pose proof(proj1 DirF)as Pf.
pose proof(proj1(proj1 Live))as(hc&_&_&_&Phc&_&HcHi&_).
assert(HfHi:w2n hf<=w2n Yz)by(pose proof(eq_trans(eq_sym Pf)Phc)as Eh;injection Eh as ->;exact HcHi).
pose proof(proj1(proj1 LiveF))as(top&_&_&_&Ptop&_).
assert(Grow:w2n hf<=w2n top).
{ assert(A0:YaJ(w2n hf)(globals depth))
by(rewrite GlD;exists hf;split;[exact Pf|change(w2n hf<=w2n Yz)in HfHi;lia]).
destruct depth_floor_checks as(X&Y&Z).
destruct(YjKj YaY depth finish _ _(proj1 Md)X Y Z A0 Body Logic.I)as(q&Pq&Lq&_).
pose proof(eq_trans(eq_sym Ptop)Pq)as Eq0;injection Eq0 as<-;exact Lq. }
assert(TopH:Yo h top)by(unfold Yo;rewrite Gh;exact Ptop).
apply(YhbK h dir(w2n tx)parts records zones ix).
refine(YOo p h dir _ _ _ _ _ hf top Frozen Mp Pf TopH Grow(YbD _ _ _ _ Hh) (reached_byte_order _ _ _ _ Hh)_ _ _).
- exact(YjKX Yax Yj0 p h(strlit "bal_accounts")ltac:(cbn;tauto)ltac:(cbn;tauto) (proj1 Mp)Hh).
- exact(YjKX Yax Yj0 p h(Yag false)ltac:(cbn;tauto)ltac:(cbn;tauto) (proj1 Mp)Hh).
- intros b len Pc a C;destruct(Pieces b len ltac:(exists hf;exact(conj Pf Pc)))as(Ow&Lo&Hi&_).
rewrite MemH,<-MemD;apply Band;split;[destruct C;lia|split;[destruct C;lia|exists b,len;exact(conj Ow C)]]. }
assert(Data:replay_data bo arr pl rows n bs msg tx log buf dir fence first h).
{ split;[exact LinksH|split;[exact Limit|split]].
- apply Yisq;exact(YBr finish h tx log Hf Journal).
- exists address,prior;exact(conj(YIL finish h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Rows)Below). }
assert(Ev:YF h child).
{ unfold YF;rewrite Gh.
rewrite(YbG _ _(@YmP _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body);exact ActiveD. }
destruct(YjLI start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Protect Room Geo h done child bank ret
Mh Rec Ev MsgH Bank Data Handle LiveH)as(LiveE&LinksE).

destruct(YjkI bo arr pl rows n bs msg tx log buf address fence first h done child bank ret floor
Mh Rec Ev MsgH Bank LinksH Geo(YjkF _ _ _ _ _ _ _ _ _ _ _ _ _ finish h Hf Fresh)Handle)as(EmptyRows&LastCell).
split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns done last End LiveE)|].
split.
2:{ refine(YIn p last msg _ Place).
change(Yj(Yl last)msg 32=Yj p msg 32);rewrite End.
change(Yj done msg 32=Yj p msg 32);rewrite LastCell.
unfold Yj;rewrite MemH,<-MemD;exact(FrameMsg 32 ltac:(lia)). }
refine(Yjlz done last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo End _).
split;[split;[exact LinksE|exact(Yjm1 done _ _ _ _ _ _ _ _ _ _ _ _ _ BsKey EmptyRows(proj1(proj2 LiveE)))]|].
split;[exact(proj1 LiveE)|].
destruct FieldsD as(_&_&_&dst&Addr&Query).
exists dst,owns;split;[|exact(conj(proj1(proj1 LiveE))Query)].
rewrite LastCell;unfold Yj;rewrite MemH;exact(eq_trans(FrameMsg 32 ltac:(lia))Addr).
Qed.
End QdQE.

Module QdQF.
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

Import Qclc QciB QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh.

Import Qcld Qclf Qckx Qckw Qcks QcjN QvL QlD Qia Qj1 Qjf Qie Qcj7 QKw Qar QaA QbG QdC Qaz QY Qb3 QbY Qclg Qpk.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.




Local Abbreviation Data:=(YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbM bs tx log bo arr floor.

Lemma YkyE(s:S):
mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s(fun t=>Yj t msg 32=Yj s msg 32).
Proof.
intros M Low Base(Heads&_)Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key&HeadWord&Now).
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaK pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(K:Yj ep msg 32=Yj a msg 32).
{ eapply Yiuu;[exact owns|exact Geo|exact Ma|exact(Yce pre a Eq Caller)|
exact(Yh2 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))|exact Epi]. }
unfold Yj in*;rewrite(YNS ep b Root),K,(f_equal(@memory _ _)Eq:memory a=memory pre),Now;exact(eq_sym HeadWord).
Qed.
Theorem YkyF(s t:S)rv:
mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yj t msg 32=Yj s msg 32.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
s t rv(fun v=>Yj v msg 32=Yj s msg 32)M Live Sites ltac:(intros x y E W;unfold Yj;now rewrite(f_equal(@memory _ _)E:memory y=memory x)) (YkyE s M Low Base Heads Key)Run Cut).
Qed.
End Driver.
End QdQF.

Module QdQG.
Import QZ QciA QcUt Qxh QU QN QaJ QaX QJ Qab Qf4.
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

Import Qclc QciB QcH Qc4 Qd1 QhB QwA QbpB Q5R Qdh.

Import Qcld Qckx Qckw Qcks QcjN QvL QlD Qia Qj1 Qjf Qie Qcj7 QKw Qar QaA QbG QdC Qaz QY Qb3 QbY Qclg Qclf Qap Qu1 Qah Qpk.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.




Local Abbreviation Data:=(YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbM bs tx log bo arr floor.

Theorem YkyG(s t:S)rv:
mapped s ->Data s ->YzJ s \/YAj s ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros M Initial Early Run.
set(W:=fun u:S=>Yj u msg 32=Yj s msg 32).
assert(Same:forall x y,Yl y=Yl x ->W x ->W y).
{ intros x y Eq;unfold W,Yj;now rewrite(f_equal(@memory _ _)Eq:memory y=memory x). }
destruct(YaN YI driver s)as(k&Work).
destruct Early as[Stopped|Ready].
{ destruct(proj2(YexM s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E eq_refl).
- apply(Same fin t Back);unfold W,Yj;rewrite(YNS ep fin Root);exact(Same s ep E eq_refl). }
refine(proj2(Yexa s t rv k W M Ready Run Work Same _ _ eq_refl)).
- intros x y Mx Root;unfold W,Yj;now rewrite(YNS _ _ Root).
- intros en last err v Eq Arg Body Pre.
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybh en)by(change(Ybh(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Ytt en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
pose proof(proj1(proj1(proj2 Initial)))as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&MF&FH&_);change(w2n hp<=scratchStart)in Max.
unfold W,Yj;rewrite Words by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);exact Pre.
Qed.
End Driver.
End QdQG.

Module QdQH.
Import Qcli QdQF QdQG QgZ Qgd QcfO.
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

Import Qckb Qci8 QbG QaA QcgV QkO Qe7 Qvd Qr3 QuN QrT Qfn.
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


Import Qt5 Qcj7 Qr0 QkO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QuI Quv Qur Qut Qwy Qd0 QciB QYs QmF QdV Qas QuL QfT Qci9 QcjN Qb5u Qb5q QlD Qckf QrH QYt QnJ Qcgn Qckg Qclh Qclg Qckx Qfn.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).


Local Abbreviation GW start wide:=(Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).

Local Abbreviation Data:=(YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem YkyH input ctxt s0 k(s t:S)rv:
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
Data t/\Yj t msg 32=Yj s msg 32.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
split.
- exact(reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before).
- pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(YzJ s \/YAj s))as[Early|Later].
{ exact(YkyG bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room s t rv Map(Before Early)Early Run). }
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
exact(YkyF start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide
(Base _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map BKey Base W(Sites wide Base Heads)Heads
Key Run Cut).
Qed.
End Driver.
End QdQH.

Module QdQI.
Import QdQH.
Import panLang.
Import Qchn Qwy QcjN QcjK QciB Qb5u Qb5q Qcjf Qby Qcjb QiK QgZ Qcr QaC Qao QnP QcjQ Qcjg Q91 QaU QJ Qag Qfc Qcjh Qbpz QcSJ Qgd QS4 Q1h QMP QHL QiD QaI Qcji Qcho Qxs QMV QBD Qdk QaL Qct Qr0 QaF Qar Qcjj QqP QhQ Qcka QckU Qd0 Qan Qaz QzG QEp Qcje QAF QrN QPQ QMA QP8 QCu QdC QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qfc QdQ Qe3 Qa7 QaL Qav3 Qh4 QiI QaR QiC Qyk QaA QbG Qar QgE Qad Qu1 Q77 QY Qab QZ Qbp QfP Qae Qai Qcf Qaj QT QN QU QaQ Qas Qbt QaI Qbj Qks QcJ.
Import HostMemory.
Import QbJh QMv Qn7 QuL Qchm Qah Qm1 Qax Qcc QWJ QeW QbR Qci8 Q6Q QcZS Qcc7 Qcc8 Qcij Qckg Qckh QTT QMD Qcky QcjC Qcl1 Qckm QbI Qau Qcl4 QcJZ QTm QQg QNS Qni QIR QhH QLM Qqy Qbv QxJ Qauq QaF2 QaY QCR Qgd QdC Qcl8 QcR QcI Qcl9 QCy Qct QiD Qb3o QaL QclA Qclb QCu QCo.

Import QcG1 QB4 QaN QjP Qdn Qfn Qcl0 Qcll QclV Qcla Qclx Qt5 QmF Qclz QfT Qcly Qcm0 Qcm1 QclB Qcm3 QlG QmL Qcm9 Qclo Qoi QcmA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YkyI input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after head finish:S)out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yb1 start lower ->YhA start pl ->Ybc start pl ->
w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
YbM bs tx log bo arr floor ->
(forall p s,reached Yax after p s ->Ybt s log) ->
Ygm start Yax after ->
reached QG.entry_call start Yax after ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->
reached Yax after driver head ->
evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->
(~YzJ head ->~YAj head ->
ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head) ->
process_cache_exit start finish bs arr tx msg fence first packet/\
((YzJ head \/YAj head ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->
Qckx.YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish/\Yj finish msg 32=Yj head msg 32).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect DriverAt DriveBody DriveCut LiveHead Drive.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ AtAfter DriverAt))as HeadMap.
destruct AfterOrigin as(output&InitOut&FromOut).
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
(Yn _ _ _ _ _ _ AtAfter DriverAt)DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_&LBound&_);lia) (Geo)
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
Drive Sites).
refine(YkyH lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))
Before Protect LiveHead DriveBody DriveCut
Drive Sites).
Qed.
End QdQI.

Module QdQJ.
Import QdCn QdQI QQg QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.
Import QgH QPS Q9M QTN QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyI QcyM QclS Qclm QWz QczO Qcm5 Qaf QkT QgI QRx QdW QczN QcG Qdx Qcs Ql3 Qcq QcyN QczP QczQ QczM Qcm4 QczR Qoi QnJ QlG QmL QfT QwD Qj5 QdV QcM QhF Ql7 Qb9 Qn7 QcL QaH Qas Qa5 Qio Qcj Qbb QaA QaW Qbd QaR QZ QbN Qax QfO Qft QaS QcY QaI Qcyv Qcyt Qcyr QczS Qczg Qczh Qcyu Qckx Qclg Qckg QuL QxV Qln.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK Qik Qer.

Import Qew QeC Qt5 QmF Qb8 Qan Qcm Qba Qb5q Qb5u Qckw.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Reads.
Context {reads:ReadPieces}.
Import Qcyt Qd2V Qd2E Qd2Z Qd2a Qd2d Qd2e Qd2f Qd2g Qd2h Qczi.

 

Import Qckx Qcks QiI Qb6 QdC.
Theorem YkyJ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s last:S)child ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yb1 start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
Yiu start(lower+1) ->
ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->
reached QG.entry_call start Yax p ->
YCr start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->
YBy start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->
Ybz p msg ->Ybg p child msg ->YEI p dir arr tx owns ->
evaluate(preparation,p)=(None,s) ->reached Yax p prepared s ->
evaluate(prepared,s)=(Some(panSem.Return ret),last) ->lower+1<=clock last ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last/\Yy2 last msg.
Proof.
intros D start U P Seeds Setters Auth Transfers Roots Debits Rp Orders Open Order Links Area Prep PS Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp PS))as Ms.
destruct(prepared_run s last ret Ms Run)as(z&x&y&head&finish&out&Rx&Store&Same&Snap&Txs&Call&Hf&Ch&Rh&Drive&Ef&Tf).
pose proof(Yn _ _ _ _ _ _ PS Rx)as PX.
pose proof(Yn _ _ _ _ _ _ PS Rh)as PH.
pose proof(Yn _ _ _ _ _ _ Rp PH)as At.
pose proof(evaluate_clock _ _ _ _ Drive)as Td.
assert(CutF:lower+1<=clock finish)by lia.
assert(CutH:lower+1<=clock head)by lia.
assert(CutY:lower+1<=clock y)by lia.
destruct(YjOU input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child
D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs Call Hf CutY)as(Live&Fee&St&Words).
pose proof(Yn1 start lower(lower+1)ltac:(lia)Auth)as Auth1.
destruct(YjOV input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child
D U P Seeds(YiT _ _ Setters)Auth1 Transfers Rp Orders Open Links Prep PX Store Same Snap Txs Call Hf CutY)
as(Active&Height&Link112&HeadLinks).
destruct(YjOW input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child
D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs Call Hf CutY Area)as(Limit&CacheLayout).
destruct(YjOY input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child
D U P Seeds Setters Auth Transfers At Rp Orders Open Order Links Prep PX Store Same Snap Txs Call Hf CutY CutH Limit CacheLayout)as(_&Warm&Protected).
destruct Open as(Origin&Names&_&_& (_&_&_& (dst&NameP&QueryP)) & (_&_&Zero&Place) &_).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len I;apply Protect;left;exact I).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(Only:forall ev,YF head ev ->ev=child).
{ intros ev Act;unfold YF in Act,Active;rewrite Active in Act;injection Act as E0;exact(eq_sym E0). }
pose proof(QuR.wrapper_under_output input ctxt s0 k(lower+1)Yax p msg packet D Origin)as Under.
destruct(YkyI input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p head finish out
D M U P Seeds Digit Nib SpPl PlBs KeyLog Geo Names Under Rp Room Protect PH Drive CutF Live)as(Exit&Data).
{ intros _ _;unfold ordinary_reservation_inputs.
split;[exact Limit|split;[exact Warm|split;[exact(Yce head(Yc4 head)eq_refl(proj1 Fee))|split;[exact CacheLayout|split;[|split;[|split;[exact Protected|exact(conj Roots Debits)]]]]]]].
- intros ev Act;rewrite(Only ev Act);split;[exact Link112|split;[exact HeadLinks|unfold Ybi;rewrite Height;reflexivity]].
- right;assert(NameH:Yj head msg 32=Word dst)by(rewrite Words by(unfold message_offsets;cbn;auto);exact NameP).
split.
+intros key At0;rewrite NameH in At0;injection At0 as<-;exact(Place dst NameP).
+exists dst,owns;exact(conj NameH(conj(proj1(proj1 Live))QueryP)). }
assert(Early:YzJ head \/YAj head ->
YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns head).
{ intros _;split.
- split;[exact(proj1 Fee)|].
refine(YjKe head bs pl rows n bo arr tx log buf msg fence first owns(proj1(proj1 Live))Sub Src BsKey ltac:(lia)_ St(proj2 Fee) (proj1(proj2 Live))).
exact(Names _ _ PH).
- split;[exact(proj1 Live)|].
exists dst,owns;split;[|exact(conj(proj1(proj1 Live))QueryP)].
rewrite Words by(unfold message_offsets;cbn;auto);exact NameP. }
destruct(Data Early)as(EndData&EndWord).
split;[|split;[exact(Yjlz finish last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo Ef EndData)|]].
2:{ refine(YIn p last msg _ Place).
change(Yj(Yl last)msg 32=Yj p msg 32);rewrite Ef.
change(Yj finish msg 32=Yj p msg 32);rewrite EndWord;apply Words;unfold message_offsets;cbn;auto. }
destruct EndData as(Pre&Reg&_).
refine(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish last Ef _).
exact(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first finish Pre)Exit)).
Qed.
End Reads.
End QdQJ.

Module QdQK.
Import QdQE QdQJ QQg.
 
 
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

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
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.

Import alignment.
Import QgH QPS Q9M QTN QZh QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QaK Qiy Qak QaG QbI.

Import QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln.

Import Qaf QkT QgI QRx QdW.

Import Qcyq.

Import QcyI Qclt Qcyr Qcys QcGQ QgH Qer.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK Qik.

Import Qew QmU Qb8 QbnM.

Import Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt.

Import QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr.
 
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QuR Qd1u Qd2V Qd2E QYW Qpx QuJ Qdn Qfk QcI Qbv QmI QcM Qbz.
 
 

Import Qd2W QczP Qczo QcyO QczX QfT Qoi QmF QdV Qj5 Qas Qbh Qd2X QaN Qmb QCW Qt5 Qfa Qcze QdC1 Qd2a.
Local Opaque evaluate Yi guestAst.
 

Import QdC2 QdCm.

Import Qckx QdCn QdCo QdCx QdCp QdCe QdCy Q3L QcR Qd4Q QvD QaM QbJj Qabs Qczm Qczi Qczj Ql7 QhF Qfn Qbd Ql3 Qb5u Qax Qxs Qcs QcY QbN Qdx QcG QaH QczQ QcyN Qczg Qczl Qczh Qcm4 Qcyw QczM QczR QczO QczN Qcm5 Qbb Qft QfO Qb9 Qclg QmL QlG QcSJ QciE Qckg QwD Qcho Qckw QaS Qb5q Qcq Qio QaI Qa5 QaW Qcj QcL.
Section Reads.
Context {reads:ReadPieces}.
Import Qd2V Qd2E Qd2a QdBz QdC0.
 
Theorem YkyK input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p last:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yb1 start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
Yiu start(lower+1) ->
ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->
reached QG.entry_call start Yax p ->
YCr start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->
YBy start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->
Ybz p msg ->Ybg p child msg ->YEI p dir arr tx owns ->
evaluate(Yax,p)=(Some(panSem.Return(ValWord child)),last) ->lower+1<=clock last ->
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last/\Yy2 last msg.
Proof.
intros D start U P Seeds Setters Auth Transfers Roots Debits Rp Orders Open Order Links Area Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Site:reached Yax p(Seq preparation prepared)p).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
pose proof Run as Whole.
change(evaluate(Seq Skip(Seq preparation prepared),p)=(Some(panSem.Return(ValWord child)),last))in Run.
rewrite Y6c,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,p))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
2:{ pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
exact(YkyJ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p mid last child(ValWord child)
D U P Seeds Setters Auth Transfers Roots Debits Rp Orders Open Order Links Area E Post Run Cut). }
injection Run as -> ->.
assert(Msg:Ya p(strlit "msg")msg)by(destruct Open as(_&_& (_&_&_&_&Named&_) &_);exact Named).
destruct(Yfp3 p last(ValWord child)msg Msg(proj1 Mp)E)
as(caller&fin&At&Frame&Snap&Named& (bank&Name&Cell) &Catch&End).
destruct(Yfp2 caller fin(ValWord child) (YP _ _(proj1 Mp)_ _ At)Catch)
as(depth&finish&exn&h&Entry&In&Throw&H&Loc&Handler&Back).
assert(Fr:Yl depth=Yl p)by congruence.
pose proof(Yn _ _ _ _ _ _ At In)as To.
pose proof(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ At Handler))as Hh.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Prep To))as Time.
rewrite Whole,Throw in Time;cbn[snd]in Time.
refine(YkyD input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth finish h fin last child exn(ValWord child)bank
D U P Rp Orders Open Area To(f_equal Yy Fr)Throw(N.le_trans _ _ _ Cut Time)Hh H _ _ Back End).
- unfold Ya in*;rewrite Loc by discriminate;exact Named.
- unfold Ya in*;rewrite Loc by discriminate;exact Name.
Qed.
End Reads.
Theorem YkyL input ctxt s0 k lower(w last:S)lw rt child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yb1 start(lower+1) ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->Yhu start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
Yiu start(lower+1) ->
ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->
reached QG.entry_call start Ye1 w ->Ya w(strlit "msg")msg ->
QJ.entry_call w(strlit "process_message")[Var Local(strlit "msg")]Ych lw rt ->
let en:=set_locals lw(dec_clock w)in
Ya en(strlit "msg")msg ->
evaluate(Ych,en)=(Some(panSem.Return(ValWord child)),last) ->lower+1<=clock last ->
exists sc c bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,
reached QG.entry_call start YcS sc/\
reached QG.entry_call start QcI.creation_body c/\
caller_path(Yn0(strlit "process_message"))Ye1 w QcI.creation_body c/\
YNi start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\
(forall b len,base b len ->wide b len) /\
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start last/\YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last/\Yy2 last msg.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rw Mw Enter en Men Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YbK Ye1 w Ye1 w _ _ Ych lw rt(reached_root _ _)ltac:(split;reflexivity)Enter)as WP.
change(reached Ye1 w Ych en)in WP.
pose proof(Yn _ _ _ _ _ _ Rw WP)as Ren.
destruct(YjLD en last msg child(YP _ _(proj1 M)_ _ Ren)Men Run)
as(o&ls&rt1&ch&t&fin&OpenAt&Mo&Mso&Ent&Open&EP&Tail&FrEnd& ->).
set(p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t))in*.
pose proof(Yn _ _ _ _ _ _ Ren OpenAt)as Ro.
pose proof(Yn _ _ _ _ _ _ Ren EP)as Rp.
pose proof(YaO _ _ _ _ EP)as Tr.
rewrite Run,Tail in Tr;cbn[snd]in Tr.
pose proof(Yjly start p fin child(proj1 M)Rp Tail ltac:(lia))as Tl.
destruct(created_message_opened input ctxt s0 k lower w o t p lw ls rt1 child msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open eq_refl Mso Mw Men Mo WP EP Rw)
as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&
Rsc&_&_&Rc&Path&Entry&Inc&OpenS&_&_&_&Warm&Reads).
pose proof(YjON _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
pose proof OpenS as(_&_& (_&_&_&Links&_) &_).
destruct(YkyK input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin child
D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS Warm Links Reads Tail ltac:(lia))as(Live&LinksE&PlaceE).
exists sc,c,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,base,wide.
refine(conj Rsc(conj Rc(conj Path(conj Entry(conj Inc(conj _ _)))))).
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide fin last FrEnd Live).
- destruct Orders as(_&_&_&_&Geo&_).
split;[|exact(YIn fin last msg ltac:(unfold Yj;now rewrite(f_equal(@memory _ _)FrEnd:memory last=memory fin))PlaceE)].
exact(Yjlz fin last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo FrEnd LinksE).
Qed.

Import QvD Qcf Qln Qd5m.
Theorem YkyM input ctxt s0 k cut(w last:S)lw rt child msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->cut+1<=clock start ->
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
reached QG.entry_call start Ye1 w ->Ya w(strlit "msg")msg ->
QJ.entry_call w(strlit "process_message")[Var Local(strlit "msg")]Ych lw rt ->
let en:=set_locals lw(dec_clock w)in
Ya en(strlit "msg")msg ->
evaluate(Ych,en)=(Some(panSem.Return(ValWord child)),last) ->cut+1+1<=clock last ->
exists sc c bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,
reached QG.entry_call start YcS sc/\
reached QG.entry_call start QcI.creation_body c/\
caller_path(Yn0(strlit "process_message"))Ye1 w QcI.creation_body c/\
YNi start(cut+1+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\
(forall b len,base b len ->wide b len) /\
Qr0.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start last/\YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last/\Yy2 last msg.
Proof.
intros D start Hist Bound U P.
destruct(Ycu _ _ _ U P)as(U2&P2).
destruct(proj2 Hist cut U P)as(((_&_&Later) &Inside) &_).
destruct(Inside ltac:(lia))as((_& (Sys&Tx&Rest&_) &_) &Setters&Auth&_).
destruct(proj2 Hist(cut+1)U2 P2)as((_&High) &_).
destruct(High Bound)as((Seeds&_) &_&NextAuth&_).
destruct(Later(cut+1+1+1)ltac:(lia))as(Roots&Debits).
exact(YkyL input ctxt s0 k(cut+1)w last lw rt child msg D U2 P2 Seeds Sys Tx Rest(YiT _ _ Setters)
NextAuth(proj1 Hist _ U2 P2)Roots Debits).
Qed.
End QdQK.

Module QdQL.
Import QdQK QQg.
 
 
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA.

Import Q1t QxU.

Import QYY QaA Qar Qaz.

Import QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC QuR.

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
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QuR QxV Qln.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QMv QMA QuL Qn7.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QUd QVO QaU QdG QUa Qaq Qap.

Import alignment.
Import QgH QPS Q9M QTN QZh QM4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qae QaK Qiy Qak QaG QbI.

Import QaC Qr0 QHL QMP Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln.

Import Qaf QkT QgI QRx QdW.

Import Qcyq.

Import QcyI Qclt Qcyr Qcys QcGQ QgH Qer.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdK Qik.

Import Qew QmU Qb8 QbnM.

Import Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt.

Import QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr.
 
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QuR Qd1u Qd2V Qd2E QYW Qpx QuJ Qdn Qfk QcI Qbv QmI QcM Qbz.
 
 

Import Qd2W QczP Qczo QcyO QczX QfT Qoi QmF QdV Qj5 Qas Qbh Qd2X QaN Qmb QCW Qt5 Qfa Qcze QdC1 Qd2a.
Local Opaque evaluate Yi guestAst.
 

Import QdC2 QdCm.

Import Qckx QdCn QdCo QdCx QdCp QdCe QdCy Q3L QcR Qd4Q QvD QaM QbJj Qabs Qczm Qczi Qczj Ql7 QhF Qfn Qbd Ql3 Qb5u Qax Qxs Qcs QcY QbN Qdx QcG QaH QczQ QcyN Qczg Qczl Qczh Qcm4 Qcyw QczM QczR QczO QczN Qcm5 Qbb Qft QfO Qb9 Qclg QmL QlG QcSJ QciE Qckg QwD Qcho Qckw QaS Qb5q Qcq Qio QaI Qa5 QaW Qcj QcL.
Section Reads.
Context {reads:ReadPieces}.
Import Qd2V Qd2E Qd2a QdBz QdC0.
 
End Reads.
Import QvD Qcf Qln Qd5m.
Definition YkyN(s:S):=exists child msg bo arr pl rows n bs ws tx log buf dir floor fence first packet stop(wide:word 64->N->Prop),
Ya s(strlit "child")child/\Ya s(strlit "msg")msg/\ YH child/\
YbM bs tx log bo arr floor/\Ybt s log/\wide packet(w2n stop-w2n packet) /\w2n msg+176<=w2n packet/\
YEV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide s/\Yy2 s msg.
Lemma YkyO input ctxt s0 k cut(s:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
reached QG.entry_call start Yjk s ->cut+1+1<=clock s ->
YkyN s.
Proof.
intros D start Hist U P At Time.
pose proof(YaE _ _ _ _ At)as Bound.
destruct(Yjm4 input ctxt s0 k cut s D U P At ltac:(lia))
as(w&lw&rt&msg&child&last&Rw&Mw&Entry&Men&Run&Fr& ->).
change(cut+1+1<=clock last)in Time.
change(clock last<=clock(set_clock k s0))in Bound.
destruct(YkyM input ctxt s0 k cut w last lw rt child msg D Hist ltac:(lia)U P Rw Mw Entry Men Run Time)
as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&
Rsc&Rc&Path&EntryC&Inc&Live&Links&Place).

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YjON _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide EntryC Inc)as Orders.
destruct Orders as(_&_&_&Protect&Geo&_&_&Room&_).
set(en:=set_var(strlit "child")(ValWord child)(set_locals(locals w)last))in*.
assert(Edge:child_run Ye1 w Yjk en).
{ assert(OneRet:rt=One).
{ destruct Entry as(vs&_&Look&_);unfold lookup_code in Look.
rewrite(YP _ _(proj1 M)_ _ Rw),process_decl in Look;destruct(_&&_)%bool in Look;[now injection Look|discriminate Look]. }
subst rt;exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run eq_refl eq_refl). }
pose proof EntryC as(_&_&_&_&_&_&_&_&_&_&_& (_&J&_) &_).
exists child,msg,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,wide.
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mw|].
refine(conj Fr(conj Geo(conj _(conj(Protect _ _(or_intror(conj eq_refl eq_refl))) (conj Room(conj _ _)))))).
- exact(Ymb QcI.creation_body c Yjk en log(YP _ _(proj1 M)_ _ Rc)ltac:(split;reflexivity) (reached_child _ _ _ _ _ _(Qka.cut_path_reaches _ _ _ _ _ Path)Edge)J).
- exact(Yjlz last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo eq_refl Links).
- exact(YIn last en msg eq_refl Place).
Qed.
End QdQL.

Module QdQM.
Import Qux Qdr.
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
Import extra.
Import alist.
Import QaA Qgd Qb2 QIF QbiQ Qb6 Qqp QbfY Qbii QbfZ Qar QY QT QU QrX QaC Qcb QQ Qab QJ QaV Qac Qni QCo QcYO QcUv QcQH QhH QiD Qaa QaI QN Qaq QHJ Qbp Qct QmR Qk6 Qas Q6Z QcM QfJ.
Import words alignment.

Import QbL9 Q5u QcH Qpe QbLB QbL Qaf Qyg Qac Qbo QbLA QHJ Qad Qaip Qay Qwx Qdr QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae QcYJ QcYK QcYL QcYN QcYP QcUv QhH QEl Qar Qcd Qai QaC QgZ Qa8.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qah Qcav Q3L Qbk QJU QJb QaT Qax Quf Qbii Qa9 QRv QdF Qef QcR QjF QOo Qlk QdPX QNc Qux Qdr Qb6 QDI QbUm Qar QY QT QU QZ QbA4 QaC QQ QwZ QJ QCo QhH Qvu QN Qbp Qct Qae QmR Qk6 Qas Q6Z QcM QfJ QbiT Qbfx QbiQ QdW QaV Qkt QaU Qbq Qa2 Qao Qcx QaF Qap QcUv QGf QMc QdQ4 QdQ5 QdQ6 QdQ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qqg Qap QCd Qcb QQ Q6z Qaf QJ Qyg Qac Qbo QN QHJ Qad Qay Qae.
Import lemmas.
Import extra.
Import Qux Qdr.
Import asm.
Import alignment.
Import alist.
Import QaA Qb2 Qjg QIF Qbig QbiP Qbzq QhF Qw3 Qqp Qfn QbfZ Qar QT QU Qjd QrX QaC Qcb Qme Qd5 QQ Qab Qmt QJ Qac QvV QhH QbMH QqP QaI QN Qaq QHJ Qad Qct Qae QmR Qk6 Qas Q6Z QcM QfJ QdQ8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
 
Local Abbreviation setter:=(Yh guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma code_prefix {F}(s en:state 64 F):mapped s ->reached setter s YiD en ->
exists ab als art hv z u mb mls mrt mv mid,
QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]ab als art/\evaluate(ab,set_locals als(dec_clock s))=(Some(panSem.Return hv),z) /\
evaluate(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")],set_var(strlit "h")hv(set_locals(locals s)z))=(None,u) /\
QJ.entry_call u(strlit "memeq")[Var Local(strlit "h");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)]mb mls mrt/\
evaluate(mb,set_locals mls(dec_clock u))=(Some(panSem.Return mv),mid) /\
en=set_var(strlit "eq")mv(set_locals(locals u)mid) /\
reached setter s(after_alloc)(set_var(strlit "h")hv(set_locals(locals s)z)) /\reached setter s after_hash u.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct(step_call _ _ _ _ _ s updates_mark _ en(proj1 updates_later)updates_marked R)as[(b&ls&rt&En&In)|(b&ls&rt&hv&z&En&Al&Sh&Sr&R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(Yeq _ _(proj1 updates_separate)s _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _(reached_root setter s)(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Al Sh Sr))as T1.
pose proof(run_code _ _ _ _ Al C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ en R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(u&Hashed&R2&_).
pose proof(reached_child _ _ _ _ _ _ T1(seq_right_run _ _ _ u Hashed))as T2.
assert(C2:code u=Yi)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(step_call _ _ _ _ _ u updates_mark _ en(proj2(proj2 updates_later))updates_marked R2)as[(b2&ls2&rt2&En2&In)|(b2&ls2&rt2&mv&mid&En2&Eq&_&_&R3)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b2 _ _ _ _ _ updates_marked In);[exact C2|].
refine(Yeq _ _(proj1 updates_separate)u _ _ _ _ _ C2 En2 _);vm_compute;reflexivity. }
assert(C3:code mid=Yi)by(exact(run_code _ _ _ _ Eq C2)).
exists b,ls,rt,hv,z,u,b2,ls2,rt2,mv,mid.
split;[exact En|split;[exact Al|split;[exact Hashed|split;[exact En2|split;[exact Eq|split;[|split;[exact T1|exact T2]]]]]]].
destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
change(child_run(Seq(If Y4M YHD panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")mv(set_locals(locals u)mid))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later).
Qed.
Theorem hash_at_updates {F}(s en:state 64 F)hp n st pad frontier:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "code_len")n ->Yb4 s st pad frontier ->
reached setter s YiD en ->
Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\
globals en=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
memaddrs en=memaddrs s/\be en=be s/\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a).
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(code_prefix s en M Run)as(body&ls&rt&val&z&u&mb&mls&mrt&mv&mid&En&Al&Hash&En2&Eq&Same&At&Visit).
destruct En as(vs&Args&Look&_).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en0)=_=>destruct(YdT en0 z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Hash with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Scr:Yb4 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb4;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Yc1 c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cu.
destruct En2 as(vs2&_&L&_);rewrite Cu in L.
pose proof(YPg(strlit "memeq")eq_refl vs2 mb mls mrt L(set_locals mls(dec_clock u))mid _ Cu Eq)as Obs.
rewrite Same;lazymatch goal with|-Ya ?x _ _/\_=>set(e1:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya e1 k w).
{ intros k w Ne H;unfold e1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Gu:globals u=globals c)by(exact(YfQP c u _ _(YP _ _(proj1 M)_ _ At)Hash)).
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals e1=globals u)by exact(f_equal snd Obs).
split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]].
split.
- intros k Neh Nee;unfold e1;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yo;rewrite Ge,Gu;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+rewrite Ge,Gu;exact G.
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory e1 a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct Scr as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfso c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YP _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yz);lia.
Qed.
Local Abbreviation guard_step:=(If Y4M YHD panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
Local Abbreviation root:=(Yh guestFn_set_code).
Section TrackCache.
Context(cacheTag:Ygu).
Lemma hash_bundle_any(s en:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ws0 kb X ptr len key st pad frontier:
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first in
w2n frontier<=w2n ws0 ->w2n ws0<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws0 kb X ->
mapped s ->Tables s ->Yaw s ->Ya s(strlit "code")ptr ->
Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->
Yb4 s st pad frontier ->w2n frontier<=w2n bs ->
reached setter s YiD en ->
exists hp,
account_snapshot s en bs tx/\
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws0 kb X/\
mapped en/\Tables en/\Yaw en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\
Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\
(forall a,Ycy hp 32 a ->YB hp 32 a) /\
YgrG s en bs tx msg fence first hp/\Yfu s en tx msg/\YqM s en bs tx msg/\
Yj4 s en/\YEo s en bs tx msg fence first.
Proof.
intros builder Tables Low0 Ws BL LT Seed M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
pose proof Run as Visit.
destruct(hash_at_updates s en hp len st pad frontier M H Cap Len Scratch Run)as(Hash&Narg&Loc&Top&Span&Gl&D&B&W).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ylo _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)
by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(YfwJ s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YMA s en bs tx msg fence first hp next
(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)
R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _)
(or_intror(Yka bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U)Links)as Le.
destruct(YgrH s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists hp;split.
{ refine(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws0 kb X s en hp Seed H D B _).
intros a A U;apply W;[lia|now left]. }
split.
{ destruct Seed as(Rx&item&address&L& (Placed&Prefix) &Gaps&Loc0&High&Rows&Saved).
split;[exact(Yej en bs tx msg fence first X _(P X Rx)(fun b k I=>or_introl I))|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Saved))))).
- refine(Yiam s en ws0 item kb bs pl rows n bo arr tx log builder msg fence first hp next
Ws Placed Prefix H Top Align ltac:(lia)_ D B _).
+intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+intros a A U;apply W;[lia|now left].
- exact(YhNg s en bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)hp next L
BL LT H Align ltac:(lia)Gl D B Above Rows). }
refine(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg
(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(YgkV s en bs tx msg fence first hp H Above))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YB.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
rewrite(Yns hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yc0 s hp p H Ptr)in Bound;lia].
Qed.
Theorem set_code_destroys_any input ctxt s0 k d lower(x:S)hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w 2701131776 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yem d ->reached Yem d root x ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->Ybt x log ->
Ycb x bs tx msg fence first key ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->
Yaw x ->late_run lower root x ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall u,reached root x YiD u ->amount_shaped u) ->
cheap_destroys root x.
Proof.
intros D start Base U P Rd Rx0 Before After Work Jx Made Code Len Addr Links LateX Seed Shaped e At.
pose proof(Yn _ _ _ _ _ _ Rd Rx0)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof Seed as(_&item&address&L& (Placed&Cache) &_&_&_& (_& (_&_&_&_&_&Rx&_) &_) &_).
destruct(Yk2 x ws bs item(proj1 Cache)Placed)as(Wbase&Span).
set(builder:=BuilderKeyBuffer buf).
pose proof Rx as(_&_&_&_&_&_&_&BL&_&_&_&_&Bs&Ts&_).
assert(Low:w2n YG<=w2n bs)by(pose proof(proj1 Work);lia).
pose proof(proj2(Yiag input ctxt s0 k x root x bs tx log D Root(reached_root _ _)Bs Ts(proj1 Jx)BL))as Gap.
assert(KeyRoom:w2n(YE bs)+59<=w2n tx)by lia.
 
destruct code_cut_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 Mx)Init Bad At)as(q&st&Q&There&From).
pose proof(Yc5 updates_mark _ _ _ _(proj1 Mx)There Q)as In;rewrite code_selected in In;assert(q=YiD)as ->by(destruct In as[<-|[<-|[]]];reflexivity);clear In.
rename st into en;rename There into Visit.
destruct(hash_bundle_any x en bs pl rows n bo arr tx log buf msg fence first ws kb X hp len key _ _ _
(proj1 Work)ltac:(lia)Before After Seed Mx Rx Links Code Len Addr(Yfst start x M Base Root)Low Visit)
as(hash&Snap&Held&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved).
assert(Initial:YiIM bs tx msg fence first x en hash).
{ split;[|exact Own].
refine(conj Le(conj(YK8 x en High)(conj _(conj Preserved C)))).
intros owns T;exact(Yd0 en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(TsE:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
pose(Hold:=fun u:S=>Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X).
pose(I:=fun u:S=>YiIM bs tx msg fence first x u hash/\Hold u).
assert(Current:forall u,I u ->Yam u bs pl rows n bo arr tx log builder msg fence first).
{ intros u(((_&_&Pu&_) &_) &_);exact(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx). }
pose proof(late_reached _ _ _ _ _ LateX Visit)as LateE.
rewrite updates_shape in From.
destruct(step_seq _ _ _ YkO(Yh guestFn_destroy_storage)e(proj1 route_marks)(proj2 route_marks)From)as[Inside|(u&Test&Rest)].
{ exfalso;pose proof(YaT _ _(proj1 Ykhs)_ _ _ _(proj1 Me)(proj2 Ykhs)Inside)as Z;vm_compute in Z;discriminate Z. }

assert(Middle:reached YiD en account_step u)by(exact(reached_child _ _ _ _ _ _(reached_root YiD en)(seq_right_run guard_step account_step en u Test))).
assert(Iu:I u).
{ refine(setter_middle en I tx hp len hash Me _ _ _ _ u TsE Hash Ptr Narg Test(conj Initial Held)).
- intros a b My E(Px&Hx);split;[|exact(pinned_frame cacheTag a b bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E Hx)];pose proof Px as((L0&_) &_).
apply(YiIN bs tx msg fence first x a b hash Px).
refine(conj(Yce a b E L0)(conj(YK8 a b(Ymx a b E))
(conj(Ya1 a b _ _ _ _ _ E)(conj _(Ygy a b _ _ E))))).
intros owns Rt b0 size O Lb a0 W;exact(f_equal(fun z:S=>memory z a0)E).
- intros a Pa;destruct(Current a Pa)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros a b p top Ma Frame Keys Keep Pa.
pose proof(Current a Pa)as Ra.
destruct Pa as(Px&Hx);split;[|exact(YiTW cacheTag a b bs pl rows n bo arr tx log buf msg fence first ws kb X p top Before After Frame Keys Hx)].
apply(YiIN bs tx msg fence first x a b hash Px).
destruct(YgrI a b bs pl rows n bo arr tx log builder msg fence first p top Frame Ra)as(P0&Rec&Rep).
refine(conj(Yty a b bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)
p top Ra Frame(proj1(proj1 Px)))(conj _(conj P0(conj _ Rec)))).
+apply YK8.
destruct Frame as[H T Al Span0 _ _ D0 _ _].
split;[exact Keep|split].
*intros k0 J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D0|intros low(q&Q0&Bound)].
exists top;split;[exact T|rewrite(Yc0 a p q H Q0)in Bound;lia].
+apply(YgkV a b bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a0 _;exact(table_older_words _ _ _ _ Frame a0).
- intros a b v tab desc Hit T K V Slot(Px&Hx)Body.
pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof Px as((La&_) &HashA).
assert(Ja:Ybt a log)by exact(Ymb root x _ a log(proj1 Mx)ltac:(split;reflexivity)Site Jx).
destruct(Yiaj cacheTag start x a b bs pl rows n bo arr tx log buf msg fence first tab hash desc v ws kb X
M(Yn _ _ _ _ _ _ Root Site)Rx La HashA Words Before After Ja Slot T K V Body Hx)as(E&Hy&_).
exact(conj(YiIN bs tx msg fence first x a b hash Px E)Hy). }

pose proof(Yn _ _ _ _ _ _ Visit Middle)as Site.
pose proof(Current u Iu)as Ru.
destruct Iu as(((Lu&_&Pu&_) &_) &Hu).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(YvE u bs pl rows n bo arr tx log builder msg fence first Ru Lu KeyRoom)as Ix.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&BsU&TsU&_).
destruct(Lu bs tx BsU TsU)as(F&Fields&_).
assert(New:Ybu u bs pl rows n bo arr tx log builder msg fence first)
by(exact(conj Ru(conj(proj2(proj2 Ix))(conj F Fields)))).
assert(Ku:Ycv bs tx msg fence first u key)by(right;exact(Yb9 x u bs tx msg fence first key Pu Made)).
assert(Ju:Ybt u log)by exact(Ymb root x _ u log(proj1 Mx)ltac:(split;reflexivity)Site Jx).
assert(Loc:Ya u(strlit "addr")key).
{ unfold Ya;rewrite(Ylt(strlit "addr")guard_step eq_refl _ _ _ Test Logic.I);exact Key. }
assert(Au:amount_shaped u).
{ destruct(Shaped en Visit)as(A1&A2&A3).
split;[|split];intros v V.
- rewrite(Ylt(strlit "amount")guard_step eq_refl _ _ _ Test Logic.I)in V;exact(A1 v V).
- rewrite(Ylt(strlit "h")guard_step eq_refl _ _ _ Test Logic.I)in V;exact(A2 v V).
- rewrite(Yap(strlit "empty_code_hash")(cut_before code_reach)(proj1 code_hash_checked)(guard_step,en)(proj1 Me)(proj2 code_hash_checked)_ _ Test)in V;exact(A3 v V). }

exact(attempt_writer_destroys cacheTag code_rest account_reach(fun _=>true)hash_tail(proj1 code_through)(proj1(proj2 code_through))(proj1(proj2(proj2 code_through)))(proj2(proj2(proj2 code_through)))
X ws kb input ctxt s0 k d u key lower bs pl rows n bo arr tx log buf msg fence first
D Rd(Yn _ _ _ _ _ _ Rx0 Site)U P Mu Au New Loc Ku(proj1 Ju)Low(late_reached _ _ _ _ _ LateX Site)Hu e Rest).
Qed.
End TrackCache.
End QdQM.

Module QdQN.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qax Quf QjF QGf QOo Qlk QMc QdW Qa2 Qao QaU Qbq QQ QN Qcx.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
Import QdQ4 QdQ5.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation setter:=(Yh guestFn_set_code).
 
Local Ltac settle B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:negb b=true)by exact B;rewrite E in H;clear E end.
Local Ltac settle_no B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:b=true)by exact B;rewrite E in H;cbn[negb]in H;clear E end.
Lemma kind_route_any {F}(s1:state 64 F)kind message child c u:code s1=Yi ->
Ya s1(strlit "kind")kind ->Ya s1(strlit "msg")message ->Ya s1(strlit "child")child ->code_call c=true ->
reached first_part s1 c u ->
exists d,reached first_part s1 create_body d/\reached create_body d c u/\Yl d=Yl s1/\
Ya d(strlit "child")child/\Ya d(strlit "msg")message/\kind=n2w 2/\Yj s1 child 160=panSem.Word(n2w 0).
Proof.
intros C1 Hk Hm1 Hc1 Q L1.
pose proof no_create_checked as T.
destruct(down_if code_call _ _ _ _ c u eq_refl Q L1)as(w1&G1&I1&Y1&P12).
assert(B0:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
assert(One0:(n2w 1:word 64)<>n2w 0)by(intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E).
destruct(cmp_equal _ _ _ _ G1)as(k0&K0&W1).
change(FLOOKUP(locals s1)(strlit "kind")=Some(ValWord k0))in K0;unfold Ya in Hk;rewrite Hk in K0;injection K0 as<-.
assert(K1:kind=n2w 2/\w1=n2w 1).
{ destruct(bool_decide(kind=n2w 2))eqn:Z;[apply bool_decide_spec in Z;split;assumption|exfalso].
subst w1;settle_no B0 I1.
refine(outside_run code_call _ T _ s1 c u C1 _ Q I1);vm_compute;reflexivity. }

destruct K1 as(-> &K1).
subst w1.
assert(B1:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
settle B1 I1;settle B1 P12.
destruct(down_dec code_call _ _ _ _ _ c u eq_refl Q I1)as(v12&_&R12&Y2&P13).
match type of R12 with reached _ ?st _ _=>set(s2:=st)in*end.
destruct(down_if code_call _ _ _ _ c u eq_refl Q R12)as(w2&G2&I2&Y3&P14).

destruct(cmp_equal _ _ _ _ G2)as(h0&H0&W2).
destruct(loaded_word _ _ child _ _ H0 ltac:(unfold s2;slot))as(h1&H1&Halt).
injection H1 as<-.
assert(C2:code s2=Yi)by exact C1.
assert(K2:h0=n2w 0/\w2=n2w 1).
{ destruct(bool_decide(h0=n2w 0))eqn:Z;[apply bool_decide_spec in Z;split;assumption|exfalso].
subst w2;settle_no B0 I2.
refine(outside_run code_call _ T _ s2 c u C2 _ Q I2);vm_compute;reflexivity. }
destruct K2 as(-> & ->).
settle B1 I2;settle B1 P14.
destruct(down_dec code_call _ _ _ _ _ c u eq_refl Q I2)as(v13&_&R13&Y4&P15).
match type of R13 with reached _ ?st _ _=>set(s3:=st)in*end.
assert(C3:code s3=Yi)by exact C1.

destruct(down_handled code_call _ T _ _ _ _ _ _ _ c u R13 C3 eq_refl Q ltac:(vm_compute;reflexivity))as(b&ls&rt&En&Hit&P16).
pose proof(Qci.entry_body _ _ _ _ _ _ C3 En)as Bd.
change(b=create_body)in Bd||(symmetry in Bd;change(b=create_body)in Bd);subst b.

assert(Ls:FLOOKUP ls(strlit "msg")=Some(ValWord message) /\FLOOKUP ls(strlit "child")=Some(ValWord child)).
{ destruct En as(vs&Args&Look&_).
assert(Hm:Ya s3(strlit "msg")message)by(unfold s3,s2;slot).
assert(Hc:Ya s3(strlit "child")child)by(unfold s3,s2;slot).
unfold Ya in Hm,Hc;cbn[extra.OPT_MMAP eval]in Args;rewrite Hm,Hc in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(create_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C3,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
split;reflexivity. }
exists(set_locals ls(dec_clock s3)).
split;[exact(Yn _ _ _ _ _ _ P12(Yn _ _ _ _ _ _ P13(Yn _ _ _ _ _ _ P14(Yn _ _ _ _ _ _ P15 P16))))|].
split;[exact Hit|split;[reflexivity|split;[exact(proj2 Ls)|split;[exact(proj1 Ls)|split;[reflexivity|exact Halt]]]]].
Qed.
End QdQN.

Module QdQO.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qax Quf QjF QGf QOo Qlk QMc QdW Qa2 Qao QaU Qbq QQ QN Qcx.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
Import QdQ4 QdQ5 QdQN.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation setter:=(Yh guestFn_set_code).
 

Definition on_path {F}(en:state 64 F)c u p s:Prop:=reached p s c u/\reached finish_code en p s.
Lemma path_dec {F}(en:state 64 F)c u v sh e b s:code_call(Dec v sh e b)=false ->code_call c=true ->on_path en c u(Dec v sh e b)s ->exists val,eval s e=Some val/\on_path en c u b(set_var v val s).
Proof.
intros N Q(R&P);destruct(down_dec code_call _ _ _ _ s c u N Q R)as(val&E&R1&_&P1).
exists val;split;[exact E|split;[exact R1|exact(Yn _ _ _ _ _ _ P P1)]].
Qed.
Theorem finish_route_any {F}(en:state 64 F)rec child c u:
code en=Yi ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->
code_call c=true ->reached finish_code en c u ->
exists d message,reached finish_code en create_body d/\reached create_body d c u/\Yl d=Yl en/\
Ya d(strlit "child")child/\Ya d(strlit "msg")message/\Yj en rec 16=panSem.Word(n2w 2) /\Yj en rec 40=panSem.Word message/\
Yj en child 160=panSem.Word(n2w 0).
Proof.
intros C Rec Ev Q R.
pose proof no_create_checked as T.
pose proof(conj R(reached_root finish_code en):on_path en c u finish_code en)as W0.
destruct(path_dec en c u _ _ _ _ en eq_refl Q W0)as(v1&E1&W1).
assert(v1=ValWord rec)by(change(FLOOKUP(globals en)(strlit "cur_cont")=Some v1)in E1;congruence);subst v1.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W1)as(v2&E2&W2).
assert(v2=ValWord child)by(change(FLOOKUP(globals en)(strlit "ev")=Some v2)in E2;congruence);subst v2.
clear W0 W1 E1 E2 R.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W2)as(v3&_&W3);clear W2.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W3)as(v4&E4&W4);clear W3.
destruct(loaded_word _ _ rec _ _ E4 ltac:(slot))as(kind& -> &Kind);clear E4.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W4)as(v5&E5&W5);clear W4.
destruct(loaded_word _ _ rec _ _ E5 ltac:(slot))as(message& -> &Msg);clear E5.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W5)as(v6&_&W6);clear W5.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W6)as(v7&_&W7);clear W6.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W7)as(v8&_&W8);clear W7.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W8)as(v9&_&W9);clear W8.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W9)as(v10&_&W10);clear W9.
destruct(path_dec en c u _ _ _ _ _ eq_refl Q W10)as(v11&_&W11);clear W10.
destruct W11 as(R11&Path).
match type of R11 with reached _ ?st _ _=>set(s1:=st)in*end.
assert(C1:code s1=Yi)by exact C.
pose proof(down_left code_call _ T _ _ _ c u R11 C1 eq_refl Q ltac:(vm_compute;reflexivity))as L1.
pose proof(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ s1))as Path1.

destruct(kind_route_any s1 kind message child c u C1 ltac:(unfold s1;slot)ltac:(unfold s1;slot)ltac:(unfold s1;slot)Q L1)as(d&V&W&Eq&Hc&Hm& -> &Halt).
exists d,message;split;[exact(Yn _ _ _ _ _ _ Path1 V)|].
split;[exact W|split;[exact Eq|split;[exact Hc|split;[exact Hm|split;[exact Kind|split;[exact Msg|exact Halt]]]]]].
Qed.
End QdQO.

Module QdQP.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8V QA9 QY QT QU Qwg QbQJ Qap Qbh QaF Qpe QQ Qab QOt QJ Qyg Qag QN Qay.
Import extra.
Import words.
Import QcX QY QT Qo0 QU QdI QZ Qap QQ QOt Qky Qaf QJ Qyg Qac Qbo QN Qad Qbp Qay Qae.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import QA9 Qbfx QT Qbh Qab QJ Qag Qaa Qad Qbp Qae QbiR QbiS Qax Quf QjF QGf QOo Qlk QMc QdW Qa2 Qao QaU Qbq QQ QN Qcx QY QaF QU Qac QdQ4 QdQ5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation setter:=(Yh guestFn_set_code).
 
Lemma guard_passed {F}e p(s m:state 64 F):(forall n,evaluate(p,s)=(None,n) ->n=s) ->evaluate(If e p panLang.Skip,s)=(None,m) ->
m=s/\exists w,eval s e=Some(ValWord w) /\(w<>n2w 0 ->evaluate(p,s)=(None,s)).
Proof.
intros P E;rewrite(evaluate_eqn _ _)in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|]eqn:V;[|discriminate E].
destruct val as[a|a|a];try discriminate E;destruct a as[w].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- rewrite(evaluate_eqn panLang.Skip _)in E;cbn[evaluate_body]in E;injection E as<-.
split;[reflexivity|exists w;split;[reflexivity|intro N;apply bool_decide_spec in Z;contradiction]].
- pose proof(P _ E)as ->;split;[reflexivity|exists w;split;[reflexivity|intros _;exact E]].
Qed.
Lemma raise_ends {F}t e(s m:state 64 F):evaluate(panLang.Raise t e,s)=(None,m) ->False.
Proof.
intro E;rewrite(evaluate_eqn _ _)in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c;try discriminate E end.
Qed.
Lemma down_bound {F} mark allowed(closed:forallb(YaG mark allowed)(functions guestAst)=true)key sh f args b(s:state 64 F)q u:
reached(DecCall key sh f args b)s q u ->code s=Yi ->mark(DecCall key sh f args b)=false ->mark q=true ->allowed f=true ->
exists body ls rt val m,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\
reached b(set_var key val(set_locals(locals s)m))q u/\reached(DecCall key sh f args b)s b(set_var key val(set_locals(locals s)m)).
Proof.
intros R C N Q A;destruct(step_call _ _ _ _ _ _ mark _ _ N Q R)as[(body&ls&rt&En&In)|(body&ls&rt&val&m&En&Run&S1&S2&In)].
- destruct(outside_run mark allowed closed body(set_locals ls(dec_clock s))_ _ C(Yeq mark allowed closed s f args body ls rt C En A)Q In).
- exists body,ls,rt,val,m;split;[exact En|split;[exact Run|split;[exact In|]]].
exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)).
Qed.
Lemma limit_checked {F}(x:state 64 F)n w:Ya x(strlit "n")n ->eval x(Cmp Lower(panLang.Const(n2w 65536))(Var Local(strlit "n")))=Some(ValWord w) ->
(w<>n2w 0 ->False) ->w2n n<=65536.
Proof.
intros Nx W No;destruct(N.le_gt_cases(w2n n)65536)as[L|G];[exact L|exfalso;apply No;intros ->].
cbn[eval]in W;unfold Ya in Nx;rewrite Nx in W;cbn[ValWord word_cmp]in W.
assert(B:word_lo(n2w 65536)n=true).
{ rewrite word_lo_w2n;change(w2n(n2w 65536:word 64))with 65536;apply N.ltb_lt;exact G. }
change(Some(ValWord(if word_lo(n2w 65536)n then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in W.
rewrite B in W;injection W as E.
try(apply(f_equal w2n)in E;vm_compute in E);discriminate E.
Qed.
Lemma down_seq_at {F} mark allowed(closed:forallb(YaG mark allowed)(functions guestAst)=true)a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yi ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed a=true ->
exists m,evaluate(a,s)=(None,m) /\reached b m q u/\reached(Seq a b)s b m.
Proof.
intros R C N Q X;destruct(down_seq mark allowed closed _ _ _ _ _ R C N Q X)as(m&E&In&_).
exists m;split;[exact E|split;[exact In|exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run a b s m E))]].
Qed.
Theorem create_tail_reached {F}(s u:state 64 F)c args child message:
mapped s ->YF s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->
reached create_body s c u ->YN c(strlit "set_code")args ->
exists n cc,reached create_body s YDy cc/\reached YDy cc c u/\
Ya cc(strlit "n")n/\w2n n<=65536/\Yj s child 128=panSem.Word n/\
Ya cc(strlit "msg")message/\YF cc child/\YRw s cc child.
Proof.
intros M A Kid Msg R Here.
pose proof(call_marked _ _ _ Here)as Q.
pose proof create_family_checked as T.
pose proof(proj1 M)as C.
destruct(down_dec code_call _ _ _ _ s c u eq_refl Q R)as(v1&_&R1&_&P1).
destruct(down_dec code_call _ _ _ _ _ c u eq_refl Q R1)as(v2&V2&R2&_&P2).
destruct(loaded_word _ _ child _ _ V2 ltac:(apply slot_next;[discriminate|exact Kid]))as(n& -> &Length).
change(Yj s child 128=panSem.Word n)in Length.
destruct(down_seq_at code_call _ T _ _ _ c u R2 ltac:(exact C)eq_refl Q ltac:(vm_compute;reflexivity))as(m3&E3&R3&P3).
apply guard_passed in E3;[|intros m E;apply guard_passed in E;[exact(proj1 E)|intros;exfalso;eapply raise_ends;eassumption]].
destruct E3 as(-> &_).
match type of R3 with reached _ ?st _ _=>set(x:=st)in*end.
assert(Cx:code x=Yi)by exact C.
destruct(down_seq_at code_call _ T _ _ _ c u R3 Cx eq_refl Q ltac:(vm_compute;reflexivity))as(m4&E4&R4&P4).
assert(Nx:Ya x(strlit "n")n)by(unfold x;apply slot_here).
assert(Hx:Ya x(strlit "msg")message)by(unfold x;apply slot_next;[discriminate|apply slot_next;[discriminate|exact Msg]]).
apply guard_passed in E4;[|intros;exfalso;eapply raise_ends;eassumption].
destruct E4 as(-> &w&W&No).
pose proof(limit_checked x n w Nx W(fun N=>raise_ends _ _ _ _(No N)))as Size.
pose proof(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2(Yn _ _ _ _ _ _ P3 P4)))as Site.
clear P1 P2 P3 P4 R1 R2 R3 V2 No W.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YRw s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.QA9.Move s child s x M eq_refl eq_refl eq_refl Ps)as Px.
destruct(down_bound code_call _ T _ _ _ _ _ _ c u R4 Cx eq_refl Q ltac:(vm_compute;reflexivity))as(p&ls&rt&val&z&En&Words&R5&P5).
destruct En as(vs&Args&Look&_).
rewrite Cx in Look.
pose proof(YbSq(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _ Cx Words)as Read.
match type of R5 with reached _ ?st _ _=>set(a:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx P5)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YRw s a child)by(exact(ProofBatch0100.QA9.Move s child x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a;apply slot_next;[discriminate|exact Nx]).
destruct(down_seq_at code_call _ T _ _ _ c u R5(proj1 Ma)eq_refl Q ltac:(vm_compute;reflexivity))as(b&Reg&R6&P56).
pose proof(Yn _ _ _ _ _ _ P5 P56)as P6.
pose proof(YQ _ _ _ _ Reg Ma)as Mb.
destruct(down_seq_at code_call _ T _ _ _ c u R6(proj1 Mb)eq_refl Q ltac:(vm_compute;reflexivity))as(cc&Bank&R7&P67).
pose proof(Yn _ _ _ _ _ _ P6 P67)as P7.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QA9.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg Logic.I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QA9.fee_fields s child q eq_refl b None cc Mb Pb Bank Logic.I)as Pc end.
exists n,cc;split;[exact(Yn _ _ _ _ _ _ Site P7)|split;[exact R7|]].
split;[|split;[exact Size|split;[exact Length|split;[|split;[exact(proj2 Pc)|exact(proj1 Pc)]]]]].
- unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylt(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylt(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na.
- unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ylt(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ylt(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
change(Ya a(strlit "msg")message);unfold a;apply slot_next;[discriminate|exact Hx].
Qed.
End QdQP.

Module QdQQ.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8V QA9 QY QT QU Qwg QbQJ Qap Qbh QaF Qpe QQ Qab QOt QJ Qyg Qag QN Qay.
Import extra.
Import words.
Import QcX QY QT Qo0 QU QdI QZ Qap QQ QOt Qky Qaf QJ Qyg Qac Qbo QN Qad Qbp Qay Qae.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import QA9 Qbfx QT Qbh Qab QJ Qag Qaa Qad Qbp Qae QbiR QbiS Qax Quf QjF QGf QOo Qlk QMc QdW Qa2 Qao QaU Qbq QQ QN Qcx QY QaF QU Qac QdQ4 QdQ5 QdQP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation setter:=(Yh guestFn_set_code).
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
 
Theorem install_target_any {F}(s v:state 64 F)c args bd env sh hp n:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->
Ya s(strlit "n")n ->w2n n<=65536 ->
reached YDy s c v ->YN c(strlit "set_code")args ->QJ.entry_call v(strlit "set_code")args bd env sh ->
let en:=set_locals env(dec_clock v)in
bd=setter/\Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\
w2n hp+w2n n<=w2n Yz/\
table_heap_frame s en hp(Yab hp(n+n2w 8)%w) /\
globals en=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w)) /\
YgrL s en/\
(forall addr,w2n Yz<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run Here Ent en.
pose proof(call_marked _ _ _ Here)as Q.
pose proof create_family_checked as T.
destruct(down_bound code_call _ T _ _ _ _ _ _ c v Run(proj1 M)eq_refl Q ltac:(vm_compute;reflexivity))as(body&ls&rt&val&z&En&Al&R1&At).
destruct En as(vs&Args&Look&_).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");panLang.Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(YdT st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yz).
{ specialize(Grow Fit);rewrite Yq in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
match type of R1 with reached _ ?st _ _=>set(c0:=st)in*end.
assert(CodeAt:code c0=Yi)by exact(YP _ _(proj1 M)_ _ At).
change(reached(Seq(panLang.Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(panLang.Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(panLang.Const(n2w 0)))))c0 c v)in R1.
destruct(down_seq_at code_call _ T _ _ _ c v R1 CodeAt eq_refl Q ltac:(vm_compute;reflexivity))as(u&Copy&R2&_).
assert(Cu:code u=Yi)by exact(run_code _ _ _ _ Copy CodeAt).
 
assert(Same:v=u/\args=deposit_setcode_args).
{ destruct(step_seq _ _ _ code_call c v eq_refl Q R2)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[E1 E2]|(p1&s1&E&Later)].
+split;[exact E2|]. rewrite E1 in Here;exact(eq_sym(proj2 Here)).
+exfalso;inversion E;subst.
match goal with H:QJ.entry_call u _ _ _ _ _|-_=>pose proof(Yeq code_call _ T u _ _ _ _ _ Cu H setter_allowed)as X9 end.
refine(outside_run code_call _ T _ _ _ _ _ X9 Q Later);exact Cu.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[rewrite E in Q;discriminate Q|inversion E]. }
destruct Same as(-> & ->).
destruct(Yc1 c0 u None _ _ Copy)as(bd0&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(Dst:Ya c0(strlit "stored_code")hp)by(unfold c0;apply slot_here).
assert(Nc:Ya c0(strlit "n")n)by(unfold c0;apply slot_next;[discriminate|exact Narg]).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c0)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YW9 st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yz);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c0)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(Yg0 u _ _ Read)as(key& ->).
destruct(YIq u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YNx st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c0 cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n Yz)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp(Yab hp(n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c0);[exact Du|exact Dz].
- transitivity(be c0);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
refine(conj eq_refl(conj eq_refl(conj eq_refl(conj Range(conj _(conj Gu(conj _ _))))))).
- eapply(Yd4r s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c0 in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End QdQQ.

Module QdQR.
Import Qux Qdr.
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
Import extra.
Import alist.
Import QaA Qgd Qb2 QIF QbiQ Qb6 Qqp QbfY Qbii QbfZ Qar QY QT QU QrX QaC Qcb QQ Qab QJ QaV Qac Qni QCo QcYO QcUv QcQH QhH QiD Qaa QaI QN Qaq QHJ Qbp Qct QmR Qk6 Qas Q6Z QcM QfJ.
Import words alignment.

Import QbL9 Q5u QcH Qpe QbLB QbL Qaf Qyg Qac Qbo QbLA QHJ Qad Qaip Qay Qwx Qdr QcQI Qb6 Qwu Qhh Qm5 Qaz QcQQ QdC Qab QaA Qb2 QY QT QU Qcx Qan QZ Qap QaF QQ QJ QaV Q2g QcQS QcQH QeN Qaa QaI QN Qaq QG Qbp Qct Qae QcYJ QcYK QcYL QcYN QcYP QcUv QhH QEl Qar Qcd Qai QaC QgZ Qa8.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qah Qcav Q3L Qbk QJU QJb QaT Qax Quf Qbii Qa9 QRv QdF Qef QcR QA9 QjF QOo QdPX QNc Qux Qdr Qb6 QDI QbUm Qar QY QT QU QZ QbA4 QaC QQ QwZ QJ QCo QhH Qvu QN Qbp Qct Qae QmR Qk6 Qas Q6Z QcM QfJ QbiT Qbfx QbiQ QdW QaV Qkt QaU Qbq Qa2 Qao Qcx QaF Qap QcUv QGf QMc QdQ4 QdQ5 QdQ6 QdQ7 QdQ8 QdQ9 QdQM QdQN QdQO QdQP QdQQ QbiS Qlk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yh guestFn_finish_child).
Local Abbreviation create_body:=(Yh guestFn_create_finish).
Local Abbreviation setter:=(Yh guestFn_set_code).
Import QdQD QjF QcPi Qckw QQg.
Example direct_finish_closed:excludes_site YkO YkyC create_body=true.
Proof. vm_compute;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:Ygu).
Theorem root_finish_destroys input ctxt s0 k dd lower(en:S)child bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w 2701131776 ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yem dd ->reached Yem dd create_body en ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->Ybt en log ->
Ya en(strlit "child")child/\ Ya en(strlit "msg")msg ->YF en child ->YH child ->Yaw en ->
install_key bs msg tx fence first en ->Yy2 en msg ->
late_run lower create_body en ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
cheap_destroys create_body en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn(Hc&Hm)A Fr Links Saved Placement Late Seed.
pose proof(Yn _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(cheap_through finish_names YkyC create_body en(proj1 finish_closed)direct_finish_closed(proj1 Me)_).
intros f c x args b ls rt N Ac Here En.
unfold finish_names,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.

pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&Gap&Fits&_&_&_&_&_&_&_&Fit).
destruct(create_tail_reached en x c args child msg Me A Hc Hm Ac Here)as(len&cc&V1&V2&Narg&Small&Size&Msg1&_&Fee).
pose proof(path_mapped _ _ _ _ Me V1)as Mcc.
assert(Hcc:Yo cc hp)by(unfold Yo;rewrite(proj1 Fee);exact H).
destruct(install_target_any cc x c args b ls rt hp len Mcc Hcc Cap Narg Small V2 Here En)as(-> &Code&Len&Bound&Heap&Gl& (m0&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg1,LocalMsg;rewrite Msg1 in LocalMsg;injection LocalMsg as<-.
set(x0:=set_locals ls(dec_clock x))in*.
assert(At:reached create_body en setter x0)by exact Inside.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
pose proof(YYY en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(YgrJ en cc x0 child _ Fee Gl High)as(Safe&Wd).
assert(Pass:Yb6 en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(Y5Y en x0 bs tx msg fence first _ _ Q0 Q0
(fun _ _ I=>or_introl I)Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct Saved as(key0&wide&Slot&Tables&Query).
destruct(Placement key0 Slot)as(Ak&Lk).
pose proof(Y5H en bs tx msg fence first wide key0 Tables Ak Lk Query)as Held.
assert(MsgSame:Yj x0 msg 32=Yj en msg 32).
{ destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].


unfold Yj;apply W0;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiTW cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(Yty en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:Ybt x0 log)by exact(Ymb create_body en _ x0 log(proj1 Me)ltac:(split;reflexivity)At Jn).

refine(set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X
D Base U P Rd(Yn _ _ _ _ _ _ Rf At)BL LT Work Jx(Yb9 en x0 bs tx msg fence first key Pass Held)Code Len Addr Lx(late_reached _ _ _ _ _ Late At)Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(Yn _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End QdQR.

Module QdQS.
 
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yts(strlit "increment_nonce")[Var Local(strlit "target")])Ye1).

Import QmR Qcl9 QuR QdQ3 Qlk QdPX QjF QdQ9 Qa2 QdQA QdPm QdQ1 QdQ0 Qd2E QeM QeO Qfm QiJ QBx Qde QvD Qcn Qai Qcf Qau QaY QbC Qa9 Qao.
Import QdQD QdQL QdQR QdCv Qckv Qckx QdCn Qk6 QQg QcP Qac Qah Qcd QlK QdE QcT Qjb QjX ProtectedGlobal QY Qap QcR QaF Qir QdHW.
Local Abbreviation finish:=(Yh guestFn_create_finish).
Lemma bind_child_finish(s:S)ls rt child msg:
code s=Yi ->Ya s(strlit "child")child ->Ya s(strlit "msg")msg ->
QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]finish ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch Ms(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch,Ms in V;injection V as<-.
assert(Fn:FLOOKUP Yi(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-;reflexivity|discriminate L].
Qed.
Theorem priced_root_deposit input ctxt s0 k d(s x:S)q args b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yem d ->
reached Yem d Yjk s ->
lreach Yjk s q x ->YN q(strlit "create_finish")args ->
QJ.entry_call x(strlit "create_finish")args b ls rt ->
YkyN(Yhw 2 s) ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros D start U P Init Path L H E(child&msg&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&wide&
Ch&Ms&Fr&Geo&J&Owned&Room&Data&Place).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Init Path))as Map.
pose proof(Yac _ _ _ _ L)as Visit.
destruct(QdCv.finish_tail s child msg Map Ch Ms q x args Visit H)as(-> &Cu&Mu&Ex).
pose proof(path_mapped _ _ _ _ Map Visit)as Mx.
pose proof(QdHW.Y1n x _ _ b ls rt finish Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Path(QcR.YbK _ _ _ _ _ _ _ _ _ Visit H E))as Route.
assert(Act:YF en child).
{ change(YF(Yl x)child);rewrite Ex;unfold YF.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord child)s))(strlit "ev")=Some(ValWord child)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Je:Ybt en log).
{ pose proof(Ymb Yjk s finish en log(proj1 Map)ltac:(vm_compute;split;reflexivity) (QcR.YbK _ _ _ _ _ _ _ _ _ Visit H E)J)as Je;exact Je. }
destruct(Yiu5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(Yhw 2 s)en child Map Geo Owned Room Ex Data)
as((Links&world&kb&X&Old) &_&Key).
destruct(YXS bs pl rows n bo arr tx log buf msg fence first world kb X en Old)as(stamp&Pin).
pose proof Old as(_&item&address&L0& (_& (hp&_&_&_&_& (Ws&_)) &_) &_).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)_ d _ en C(proj2 ws_pointer_after_init)Route))in Ws.
destruct(Y5l input ctxt s0 k d D Init)
as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Geo as(BL&Lb&Ba&Atx&_).
refine(root_finish_destroys stamp input ctxt s0 k d 0 en child bs pl rows n bo arr tx log buf msg fence first world kb X
D(Yae _ _ _ D)U P Init Route BL ltac:(lia)Work Je
(conj(bind_child_finish x _ _ _ _(proj1 Mx)Cu Mu E)(YjmF x _ _ _ _ _(proj1 Mx)Cu Mu E))Act Fr Links Key _(fun _ _ _=>N.le_0_l _)Pin).
exact(YIn(Yhw 2 s)en msg ltac:(unfold Yj;now rewrite(f_equal(@memory _ _)Ex:memory en=memory s))Place).
Qed.
End QdQS.

Module QdQT.
 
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
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yts(strlit "increment_nonce")[Var Local(strlit "target")])Ye1).

Import QmR Qk6 Qcl9 QuR QdQ3 Qlk QdPX QjF QdQ9 Qa2 QdQA QdPm QdQ1 QdQ0 Qd2E QeM QeO Qfm QiJ QBx Qde QvD Qcn Qai Qcf Qau QaY QbC Qa9 Qao QdQS QdQL QdQD QdQC QdPh.
Theorem covered_creation_finish:Yky9 creation_body(strlit "create_finish").
Proof.
unfold Yky9.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3) (YaA _ _(Yqv 2 _ Yc3)(Yqv 2 _ YfK)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+2)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(Ycu _ _ _ U1 P1)as(U2&P2).
destruct(YgW(set_clock k s0)M0 B(YgY _(proj1 M0)Sites0))as(U0&P0).
destruct(Yky5 _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(Y8J _ _(proj1 M0)(Yn _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Steps)(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Pick)DC)))as Route.
destruct(YkyB c x q args L H)as(post&FromC&InTail).
pose proof(Yn _ _ _ _ _ _ Root FromC)as Visit.
pose proof(YkyO input ctxt s0(k+2)0(Yhw 2 post)D Meter U1 P1(Yos 2 _ _ _ _ Visit)
ltac:(change(2<=clock post+2);lia))as Data.
right;exact(priced_root_deposit input ctxt s0 k st post x q args b ll rt D U0 P0 Init(Yn _ _ _ _ _ _ Route FromC)InTail H E Data e R).
Qed.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem YkyP:
Yky9(Yh guestFn_frame_prologue)(strlit "move_ether") ->
Yky9 tx(strlit "clear_account_preserving_balance") ->
Yky9 tx(strlit "increment_nonce") ->
Yky9 tx(strlit "create_ether") ->
Yky9 tx(strlit "set_account_balance") ->
covered_starts(fun _ _ s0 k=>YkxY(set_clock k s0)).
Proof.
intros V C N E B;exact(YkyA V covered_creation_finish C N E B).
Qed.
End QdQT.

Module QdQU.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import QbE7 Qci QdPj QVj QU QdPm QdPn QaL Qdk Qtm Qd5w QcU9 QdPo QdPw QdPv QdPx QdPz QdQC QdQT QaN.
Lemma YkyQ {F} mark target(e:state 64 F)p s:
caller_path mark target e p s ->caller_path mark target(Yhw 1 e)p(Yhw 1 s).
Proof.
intro Way;induction Way.
- now apply at_mark.
- eapply after_dec;[exact H|unfold Yhw;rewrite eval_set_clock;exact H0|exact H1|exact IHWay].
- eapply after_seq;[exact H|exact(YkOE 1 _ _ _ _ H0 ltac:(discriminate))|exact IHWay].
- eapply after_bind with(mid:=Yhw 1 mid);[exact H|exact(more_entry 1 _ _ _ _ _ _ H0)| |exact H2|exact H3|exact IHWay].
rewrite YkOF by(destruct H0 as(? &_&_&T);exact T);exact(YkOE 1 _ _ _ _ H1 ltac:(discriminate)).
Qed.
Theorem YkyR flag:Yky9 Yal(edit_f flag).
Proof.
refine(YbZ _ _ _(YaA _ _(YaA _ _ Yhr Yc3) (YaA _ _(Yqv 1 _ Yc3)(Yqv 1 _ YfK)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)en Root q e args b ls rt L H E t R.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+1)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
destruct(Yky3 input ctxt s0(k+1)0(Yhw 1 en)D U1 P1 Res(Yos 1 _ _ _ _ Root)ltac:(change(1<=clock en+1);lia))
as(first&bo&arr&pl&rows&n&bs&ws&Init&Body&Input&Mf&Output&Low&Sponge&Bo&Arr&Code&_).
destruct(Yi8E flag en e q args L H)as(mid&tail&Fresh& -> &Way).
pose proof(QcR.YbK _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)H E)as Call.
right;refine(Ykxm _ _ M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Call R))_).
pose proof(Yos 1 _ _ _ _ R)as Raised.
assert(Ne:clock e<>0)by(destruct E as(? &_&_&T);exact T).
assert(Above:reached b(set_locals ls(dec_clock(Yhw 1 e)))clear_storage(Yhw 1 t))by(rewrite YkOF by exact Ne;exact Raised).
exact(Yky0 flag tail b ls rt(Yhw 1 t)input ctxt s0(k+1)first(Yhw 1 en) (Yhw 1 mid) (Yhw 1 e)1 bs pl rows n bo arr ws
D U1 P1 Init(fun u v r Ru Run Tv G=>Body u v r Ru Run ltac:(lia)G)Input
(Yos 1 _ _ _ _ Root) (YkOE 1 _ _ _ _ Fresh ltac:(discriminate))
(YkyQ _ _ _ _ _ Way)ltac:(change(1<=clock e+1);lia)Mf Output Low Sponge Bo Arr Code(more_entry 1 _ _ _ _ _ _ E)Above ltac:(change(1<=clock t+1);lia)).
Qed.
Theorem YkyS:
Yky9(Yh guestFn_frame_prologue)(strlit "move_ether") ->
Yky9 Yal(strlit "clear_account_preserving_balance") ->
Yky9 Yal(strlit "create_ether") ->
covered_starts(fun _ _ s0 k=>YkxY(set_clock k s0)).
Proof.
intros V C E;exact(YkyP V C(YkyR false)E(YkyR true)).
Qed.
End QdQU.

Module QdQV.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgu QdPj QdPk QdPl QdPm QdQU QdQC Qb7.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import finite_map.
Import QsT QiH QtN QY QU QtW QvW QaI Qa5 Qas Qae QuM Qcqm.
Lemma YkyT {F}(s:state 64 F)hp r:Ybe s hp r ->
exists c,Yj s(Yx r)24=panSem.Word c/\w2n c<=inner_limit.
Proof.
intros(Base&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&Balance& (_&Next) &_).
destruct Layout as((A1&A2&A3) &_&_&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|unfold inner_limit].
change(w2n Yz)with 2952790016 in A3;change(2701131776<=w2n(Yx r))in Base.
set(c:=YcZ(table_arrays_at r))in*.
assert(Half:2*w2n pos<=c).
{ unfold Ytz in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia]. }
clear -Base A1 A2 A3 Half;lia.
Qed.
Definition YkyU {F}(s:state 64 F)src:=
forall r,List.In r src ->Yau r=32 ->Ykhm s inner_limit(Yx r).
Lemma YkyV {F}(s:state 64 F)tx outer src addr:
mapped s ->Y0K tx outer src s ->YkyU s src ->Ya s(strlit "addr")addr ->
Qc9.YbL s YLn YklZ.
Proof.
intros M(hp&_&_&_&Ts&Slot&Row&Owned)Rows Addr.
refine(Ykhu s inner_limit M _ eq_refl).
exists tx,(Yx outer),addr;split;[exact Ts|split;[exact(proj2 Slot)|split;[exact Addr|]]].
refine(YeJe s hp outer _ _ eq_refl Row _).
refine(YeJf _ _ _ _ _ _ Owned);intros v(r&In& <- &Width);exact(Rows r In Width).
Qed.
Lemma YkyW {F}(s:state 64 F)hp src X:
Yic s hp src X ->YkyU s src.
Proof. intros Rows r In Width;exact(YkyT s hp r(proj1(Rows r In Width))). Qed.
Lemma YkyX {F}(s t:state 64 F)src:
YkyU s src ->
(forall r,List.In r src ->Yau r=32 ->Yj t(Yx r)24=Yj s(Yx r)24) ->
YkyU t src.
Proof.
intros B Keep r In Width;unfold Ykhm;rewrite(Keep r In Width);exact(B r In Width).
Qed.
Import Qd5 Qad.
End QdQV.

Module QdQW.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgu QdPj QdPk QdPl QdPm QdQU QdQC Qb7.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import finite_map.
Import QsT QiH QtN QY QU QtW QvW QaI Qa5 Qas Qae QuM Qcqm QdQV Q1k QaR Qc4r QaA Qar QZ Qaq Qd5 Qad.
Definition YkyY {F}(s:state 64 F)low bs tx msg fence first src:=
YkyU s src/\exists X,Y7 s bs tx msg fence first X/\
forall r,List.In r src ->Yau r=32 ->low<=w2n(Yx r) /\X(Yx r)88.
Lemma YkyZ {F}(s:state 64 F)low bs pl rows n bo arr tx log buf msg fence first:
YsX low s s bs pl rows n bo arr tx log buf msg fence first ->
exists outer src,Y0K tx outer src s/\YkyY s low bs tx msg fence first src.
Proof.
intros(h0&outer&src&hp&old&fresh&warm&Ptr&Dir&Rows&Cache&Floor&Pair&Layout&Sep).
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(R:Y7 s bs tx msg fence first base)by(exists hp,old,fresh,warm;exact Layout).
pose proof(YhVp s s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm src h0
_ base R Layout eq_refl eq_refl eq_refl(fun r I W=>proj2(Sep r I W))Rows Ptr)as Ext.
exists outer,src;split.
- destruct Layout as(H&_&Limit&_&Tx&Fence&Msg&First&_).
assert(Eq:h0=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
exists h0;split;[exact Ptr|split;[exact Limit|split;[lia|exact Dir]]].
- split;[exact(YkyW _ _ _ _ Rows)|].
eexists;split;[exact Ext|]. intros r I W;split;[exact(proj1(Sep r I W))|].
right;exists r;split;[exact I|split;[exact W|left;auto]].
Qed.
Lemma Ykya {F}(s t:state 64 F)low bs tx msg fence first src:
YjCn low s t bs tx msg fence first ->
YkyY s low bs tx msg fence first src ->YkyY t low bs tx msg fence first src.
Proof.
intros Move(B&X&Own&High);destruct(Move X Own)as(Next&Keep).
split;[|exists X;auto].
apply(YkyX s t src B);intros r I W.
destruct(High r I W)as(Lo&Cell).
pose proof Own as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds _ _ Cell)as(_&_&End).
pose proof(w2n_lt hp);unfold Yj;apply(Keep _ _ Cell Lo);unfold YB;rewrite Yq by lia;lia.
Qed.
End QdQW.

Module QdQX.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgu QdPj QdPk QdPl QdPm QdQU QdQC Qb7.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import finite_map.
Import QsT QiH QtN QY QU QtW QvW QaI Qa5 Qas Qae QuM Qcqm QdQV Q1k QaR Qc4r QaA Qar QZ Qaq Qd5 Qad.
Import QdQW QmE Qcqg Qcqj Qcql Q8b ReceiptHistoryRelocationStep Qaz QaC.
Local Abbreviation lookup:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Section Steps.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Theorem Ykyb input ctxt s0 k(s t:S)body ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start body s ->mapped s ->Pk s ->
(body=clear_storage \/body=lookup \/body=commit) ->
(body<>clear_storage ->exists addr,Ya s(strlit "addr")addr/\Key s addr) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->YZh s t tx.
Proof.
intros D start U P Root M((RM&Reads&Fields&Links) &_& (J&Cap&Buf) &_)Kind Addr Run.
destruct Layout as(Order&_&BL&LT&_&Sponge&_).
set(builder:=BuilderKeyBuffer buf).
destruct Kind as[-> | [-> | ->]].
- exact(YjDE s t bs pl rows n bo arr tx log builder msg fence first ret M RM Reads Fields Links Order Buf BL LT J Cap Run).
- destruct(Addr ltac:(discriminate))as(key&A&Query).
refine(YjDA input ctxt s0 k s t ret 0 bs pl rows n bo arr tx log builder msg fence first
D Root U P Run(N.le_0_l _)Sponge key _ A(conj RM Reads)).
destruct Query as[L|R];[now left|right;exact(Ygu4 s bs tx msg fence first key R Reads)].
- destruct(Addr ltac:(discriminate))as(key&A&Query).
exact(YjDI s t bs pl rows n bo arr tx log builder msg fence first ret M RM Reads Fields Links Order Buf BL LT J Cap key A Query Run).
Qed.
Definition Y33 low outer src(s:S):=Y0K tx outer src s/\YkyY s low bs tx msg fence first src.
Lemma Ykyc(s t:S)low outer src:
Pk t ->YZh s t tx ->YjCn low s t bs tx msg fence first ->
Y33 low outer src s ->Y33 low outer src t.
Proof.
intros(_& (top& ? & ? & ? &T&_&Hi&_&Tx&Fence&Msg&First&_) &_)Step Move((hp&H&_&_&Dir) &Inner).
split;[|exact(Ykya s t low bs tx msg fence first src Move Inner)].
exists top;split;[exact T|split;[exact Hi|split;[lia|exact(Step hp top outer src H T Dir)]]].
Qed.
Theorem Ykyd input ctxt s0 k(s t:S)body ret low outer src:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start body s ->mapped s ->Pk s ->
(body=clear_storage \/body=lookup \/body=commit) ->
(body<>clear_storage ->exists addr,Ya s(strlit "addr")addr/\Key s addr) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->Pk t ->
w2n tx<=low ->w2n(YE bs)+64<=low ->
history_relocation_step log s t bs tx msg fence first ->
Y33 low outer src s ->Y33 low outer src t.
Proof.
intros D start U P R M A B C Run T Low Hi Move.
refine(Ykyc s t low outer src T(Ykyb input ctxt s0 k s t body ret D U P R M A B C Run)_).
destruct Layout as(_&_&_&LT&_).
exact(YjCr s t low bs tx msg fence first log ltac:(lia)Hi Move).
Qed.
End Steps.
End QdQX.

Module QdQY.
Import QbkG QcX8 QcXA Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbN6 Qjg QbkB QbkC QbkD QbkE QbkF QOu Qef QbNA Qar QY QT QSg QbLd QU Qbj0 QrP QaC QQ Qa8 Qab QJ Qac Qag Qaa QN QdF QG Qaz QbLi Qby QaQ QDX Qm5 QmE.
Open Scope N_scope.

Import QFr Q51 QcX9 Qdr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.


Import Qbg QZ6 Qjg QbYa Qhh QJk QbeW Qef QDI QbNA QKq QY QT QEP QbLe QU QrP QaC QQ Qa8 Qab QGU QJ QeI Qac Qag Qeu QbLk QbLj QaI QJI QN Qas QG Qaz Qby QaQ Qad Qee QlF QaW QB9 QDX Qm5 QmE QbkA.
Open Scope N_scope.


Import QcR QaU Qao Qam Q3L Qd4O Qd4P Quf QbkG Q8Q Qar Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader.
 
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdQX QdQV QdQW Qcqk Q1k Qcqj Qcqm ReceiptHistoryRelocationStep Q8b Qcpb QcpW QFr QEP QjF.
Section Steps.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y33 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Lemma settlement_relocate(s t:S):history_relocation_step log s t bs tx msg fence first ->YjCn low s t bs tx msg fence first.
Proof.
intros R;destruct Layout as(_&_&_&LT&_).
exact(YjCr s t low bs tx msg fence first log ltac:(lia)High R).
Qed.
Lemma settlement_data(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros A B C(Live&Inner);split;[exact(YjDJ s t _ _ _ A B C Live)|].
exact(Ykya s t low bs tx msg fence first src(settlement_relocate s t(history_relocation_data log s t bs tx msg fence first A B C))Inner).
Qed.
Theorem commit_live(en:S)ca:
mapped en ->Ya en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->
forall e,reached commit en clear_storage e ->L e.
Proof.
intros Map Addr CK Initial Live.
pose proof(proj1 Map)as Code.
pose proof Layout as(Order&_&Before&After&_).
set(builder:=BuilderKeyBuffer buf).
set(P:=fun x:S=>Pk x/\Key x ca/\L x).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D B C(Q&K&I).
exact(conj(Yj68 O ws item bs pl rows n bo arr tx log buf msg fence first u v D B C Q)
(conj(YR4 bs tx log msg fence first u v ca(history_relocation_data log u v bs tx msg fence first D B C)K)
(settlement_data u v D B C I))). }
assert(Leaves:forall a f xs x b ls rt o v,YjVP f=true ->reached commit en a x ->YN a f xs ->
QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(b,call)=(o,v) ->Yaf o ->0<=clock v ->P call ->P v).
{ intros a f xs x body ls rt o v Check Ax Here Enter u Eval0 Flow _ Inv.
pose proof(YbK _ en a x _ xs body ls rt Ax Here Enter)as Visit.
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
destruct Inv as(Q&Read&I).
pose proof Q as((Tables&Indexes&Ordered&Linked) &_& (J&C&K) &_).
assert(End:Pk v/\history_relocation_step log u v bs tx msg fence first/\YZh u v tx).
{ unfold YjVP in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=jset)in Id;subst body;destruct(YjVG(jset)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyE en u tx Code Visit Ts)as(tab&key&val&_&Link&T&E&V).
pose proof(Yx1 en u ca Code Addr Visit)as Eq.
change(Ya u(strlit "key")ca)in Eq;unfold Ya in E,Eq;rewrite Eq in E;injection E as<-.
destruct(packet_jset O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v ca val value
(path_mapped _ _ _ _ Map Visit)Q Read(ex_intro _ tab(conj Link T))Eq V Eval)as(N&Move).
exact(conj N(conj Move(YjDH en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Eval))).
- apply bool_decide_spec in Destroy;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=clear_storage)in Id;subst body;destruct(YjVG(clear_storage)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Yj6m O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v value Mu Q Eval)as(N&Move).
exact(conj N(conj Move(YjDE u v bs pl rows n bo arr tx log builder msg fence first value Mu Tables Indexes Ordered Linked Order K Before After J C Eval))). }
destruct End as(N&Move&Dir).
exact(conj N(conj(YR4 bs tx log msg fence first u v ca Move Read)
(Ykyc O ws item bs pl rows n bo arr tx log buf msg fence first u v low outer src N Dir(settlement_relocate _ _ Move)I))). }
intros e To.
assert(Pe:P en)by exact(conj Initial(conj CK Live)).
destruct(YjUZ Yyt YjUg YjUh commit en P 0(fun _=>false)YjVP Map(fun u v _=>Same u v)
(fun a x r z Bad=>ltac:(discriminate))Leaves 4 clear_storage e ltac:(vm_compute;reflexivity)commit_tree_checked Pe To ltac:(apply N.le_0_l)ltac:(vm_compute;reflexivity))
as[Done|[(a&x&Bad&_)|(a&x&f&xs&b&ls&rt&Leaf&Ax&Here&Enter&_&Px&In)]];[exact(proj2(proj2 Done)) |discriminate Bad|].
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
unfold YjVP in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qci.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=jset)in Id;subst b.
destruct(YjVE(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(proj2(proj2 Px)).
- pose proof(Qci.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=clear_storage)in Id;subst b.
destruct(YjVF(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(proj2(proj2 Px)).
Qed.

Theorem commit_live_price(en:S)ca:
mapped en ->Ya en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->
cheap_destroys commit en.
Proof.
intros M A K Q Live e R.
destruct(Yklh en e(proj1 M)R)as(addr&Arg).
destruct(commit_live en ca M A K Q Live e R)as(Dir&Bound&_).
exact(YkyV e tx outer src addr(path_mapped _ _ _ _ M R)Dir Bound Arg).
Qed.
End Steps.
End QdQY.

Module QdQZ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgu QdPj QdPk QdPl QdPm QdQU QdQC Qb7.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import finite_map.
Import QsT QiH QtN QY QU QtW QvW QaI Qa5 Qas Qae QuM Qcqm QdQV Q1k QaR Qc4r QaA Qar QZ Qaq Qd5 Qad.
Import QdQW QmE Qcqg Qcqj Qcql Q8b ReceiptHistoryRelocationStep Qaz QaC.
Local Abbreviation lookup:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Import QdQX QdQY QRD QcpV Qcph QcpW Qcpj Qcqn Qbp Qa7 Qko Qcd Qac Qag.
Section Steps.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y33 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Definition paid(key:word 64)(s:S):=Pk s/\Key s key/\L s.
Lemma paid_frame(s t:S)key:Yl t=Yl s ->paid key s ->paid key t.
Proof.
intros E(Q&K&I).
pose proof(f_equal(@Yy _)E:Yy t=Yy s)as A.
pose proof(f_equal(@memaddrs 64 _)E:memaddrs t=memaddrs s)as B.
pose proof(f_equal(@be 64 _)E:be t=be s)as C.
exact(conj(Yj68 O ws item bs pl rows n bo arr tx log buf msg fence first s t A B C Q)
(conj(YR4 bs tx log msg fence first s t key(history_relocation_data log s t bs tx msg fence first A B C)K)
(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C I))).
Qed.
Lemma paid_copy(s t:S)hp top key:paid key s ->fresh_output s t hp top ->table_heap_frame s t hp top ->paid key t.
Proof.
intros(Q&K&I&R)F H.
destruct(Yj7t O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top Q H
ltac:(intros k In;apply(fresh_globals _ _ _ _ F);cbn[YTk]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate))as(N&Move).
split;[exact N|split;[exact(YR4 bs tx log msg fence first s t key Move K)|]].
split;[|exact(Ykya s t low bs tx msg fence first src(settlement_relocate O ws item bs pl rows n bo arr tx log buf msg fence first Layout low Low High s t Move)R)].
destruct H as[A B _ Span _ Tx Dom Byte Older].
exact(YjDL s t tx outer src hp top I A B Span Tx Dom Byte Older).
Qed.
Theorem Ykye input ctxt s0 k caller(s t:S)key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yeu caller ->Ya9 start ws ->
reached Yb0 caller lookup s ->reached QG.entry_call start lookup s ->mapped s ->
Ya s(strlit "addr")key ->paid key s ->evaluate(lookup,s)=(Some(panSem.Return ret),t) ->paid key t.
Proof.
intros D start U P Rc Work A R M Addr(Q&K&I)Run.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yj8E O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0(Yae _ _ _ D)
(fun u a rv v At Qu Au Ku Ev=>Yj6n O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u v a rv 0 D Rc At U P Ev(N.le_0_l _)Work Qu Au Ku)
s key(conj A R)Q K Addr ret t Run)as(_&N&Move).
exact(conj N(conj(YR4 bs tx log msg fence first s t key Move K)
(Ykyd O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k s t lookup ret low outer src
D U P R M Q(or_intror(or_introl eq_refl)) (fun _=>ex_intro _ key(conj Addr K))Run N Low High Move I))).
Qed.
End Steps.
End QdQZ.

Module QdQa.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import Qlk QdQZ QdQX QdQY Q8b Qcpj Qa7 Qcd Qko.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setter.
Variables(T:prog 64)(reach:list funname).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(Ywg[strlit "modify_state_commit"]YkO(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qax.excludes_site YkO(no_destroy reach)body=true.
Hypothesis YjUg:forallb(Qax.YaG other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qax.excludes_site other_commit(in_list reach)body=true.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y33 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Local Example writer_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem paid_writer input ctxt s0 k caller(s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yeu caller ->Ya9 start ws ->
Yzo start caller body s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys body s.
Proof.
intros D start U P Rc Work Base M Addr Amount Init.
assert(Read:forall g z val,reached body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->Pay ca z).
{ intros g z val V E Arg Get.
destruct(Yj8B start caller body s getter g Base V)as(A&Site).
exact(Ykye O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller g z ca val
D U P Rc Work A Site(path_mapped _ _ _ _ M V)Arg
(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s g ca E Init)Get). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaT _ _ YjUg body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
assert(Inv:invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2:destruct Case as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh0&Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(proj1(Read g z val V E Arg Get))))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in*.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:Ya u(strlit "addr")ca).
{ pose proof En as(vs' &Args' &Lookup' &_);destruct Here as(_& <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YP _ _(proj1 M)_ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct(paid_copy O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High z u hp top ca
(Read g z val Visit E Arg Get)Fresh Frame)as(Q&K&Live).
exact(commit_live_price O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u ca(path_mapped _ _ _ _ M At)A K Q Live).
Qed.
End Setter.
End QdQa.

Module QdQb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbE6 Qbr QaT Qel QJ Qag QQn Q3b Qa7 QN Qa2 QAV Qko.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import List.
Import ListNotations.

Import Q3n Qcpd Qcpo QY QU Qao.
Fixpoint bound_pair(p:prog 64):option(prog 64*prog 64):=
match p with
|Dec k _ _ q=>if free_name YWY k then bound_pair q else None
|DecCall k _ f _ q=>if Yiki f&&free_name YWY k then bound_pair q else None
|Seq a(Seq b rest)=>match collect_sites Yikf rest with nil=>Some(a,b)|_=>None end
|_=>None end.

Local Example receipt_pair:
bound_pair Yeu=Some(sender_credit,YjEX).
Proof. vm_compute;reflexivity. Qed.


Local Example no_reader:Yiki(strlit "create_ether")=false.
Proof. vm_compute;reflexivity. Qed.
Section Pair.
Context {F}(s:state 64 F)(L:state 64 F->Prop).
Hypothesis same:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YWY ->FLOOKUP(locals y)k=FLOOKUP(locals x)k) ->L x ->L y.
Hypothesis first:forall x y,reached Yb0 s sender_credit x ->lreach Yeu s sender_credit x ->
L x ->evaluate(sender_credit,x)=(None,y) ->L y.
Theorem credit_sites q u args:code s=Yi ->L s ->lreach Yeu s q u ->
YN q(strlit "create_ether")args ->
reached Yb0 s q u/\ L u/\(q=sender_credit \/q=YjEX).
Proof.
intros C Seed Visit Here.
assert(Mark:Yikf q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
assert(Walk:forall p v,bound_pair p=Some(sender_credit,YjEX) ->
reached Yb0 s(before_mark YIW p)v ->
lreach Yeu s p v ->code v=Yi ->L v ->lreach p v q u ->
reached Yb0 s q u/\ L u/\(q=sender_credit \/q=YjEX)).
{ induction p;intros st Test At Lex Code Live Trail;cbn[bound_pair]in Test;try discriminate Test.
- match type of Test with context[if ?b then _ else _]=>destruct b eqn:Free;[|discriminate Test]end.
destruct(lreach_first _ _ _ _ Trail)as[(Eq&_)|(q1&w&Edge&R)];[subst q;contradiction|].
inversion Edge;subst.
refine(IHp _ Test _(lrs _ _ _ _ _ _ Lex Edge)Code(Yj7H YWY L same _ _ _ Free Live)R).
eapply reached_child;[exact At|cbn[before_mark YIW];eapply dec_run;[eassumption|reflexivity]].
- destruct p2;try discriminate Test.
destruct(collect_sites Yikf p2_2)eqn:NoneLeft;[|discriminate Test].
injection Test as -> ->.
destruct(lreach_seq _ _ _ _ _ Trail)as[(Eq&_)|[Left|(mid&Run&Rest)]];[subst q;contradiction| |].
+destruct(YGK _ _ _ _ _ _ Left)as[-> ->].
split;[eapply reached_child;[exact At|apply seq_left_run]|auto].
+destruct(lreach_seq _ _ _ _ _ Rest)as[(Eq&_)|[Right|(last&Done&Last)]];[subst q;contradiction| |].
*destruct(YGK _ _ _ _ _ _ Right)as[-> ->].
assert(A:reached Yb0 s sender_credit st)by(eapply reached_child;[exact At|apply seq_left_run]).
split;[eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|apply seq_left_run]|].
split;[exact(first _ _ A(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))Live Run)|auto].
*pose proof(QbE6.selected_lexical_site _ _ _ _ _ Last Mark)as InSite.
rewrite NoneLeft in InSite;contradiction.
- match type of Test with context[if ?b then _ else _]=>destruct b eqn:Read;[|discriminate Test]end.
apply Bool.andb_true_iff in Read as[Read Free].
destruct(lreach_first _ _ _ _ Trail)as[(Eq&_)|(q1&w&Edge&R)].
+subst q;destruct Here as[->_];rewrite no_reader in Read;discriminate Read.
+inversion Edge;subst.
match goal with Run:evaluate _=_,Enter:QJ.entry_call _ _ _ _ _ _|- _=>
pose proof(Yikj _ _ _ _ _ _ _ _ Read Code Enter Run)as MG;
pose proof(evaluate_code_invariant _ _ _ _ Run)as K;
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_)
end.
refine(IHp _ Test _(lrs _ _ _ _ _ _ Lex Edge)(eq_trans K Code)_ R).
*eapply reached_child;[exact At|cbn[before_mark YIW];eapply Yvb;eapply l_cont;first[eassumption|reflexivity]].
*eapply(Yj7H YWY L same _ _ _ Free);eapply same;[exact MG|exact D|exact B|reflexivity|exact Live]. }
exact(Walk _ _ receipt_pair(reached_root _ _) (lr0 _ _)C Seed Visit).
Qed.
End Pair.
End QdQb.

Module QdQc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQN QcG0 QB4 QaN QjP QcI Qdn QCW Qfc QaWQ Qdu QNR QdP Qbw Qag Qac Qbg QQ QG Qab Qaa QJ Qaf Qao Qbq QDT QaU Qap QbI Qad Qae Qbp QN QT QU Qam QaV QbD Qo9 QsP Qbv Qaw QaL QVj QsI QjV Qky Qjd Qb3A QbJ QZ QY.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcG1 Qa2 QdG2 QdPp QdPv Q9A Qn1 QdZ Qa7.
Definition YSp(clear:bool):=if clear then strlit "clear_account_preserving_balance" else strlit "create_ether".
Section Settlement.
Variable clear:bool.
Local Abbreviation f:=(YSp clear).
Fixpoint settlement_cut(p:prog 64):option(prog 64):=match p with
|Seq a b=>if mentions f a then None else settlement_cut b
|Dec _ _ _ b=>settlement_cut b
|DecCall x _ g _ b=>if bool_decide(g=f)then None else if bool_decide(x=strlit "out")then Some p else settlement_cut b
|_=>None end.
Lemma Ykyf {F}(en e:state 64 F)p q args:
settlement_cut p=Some YcS ->lreach p en q e ->YN q f args ->
exists site,reached p en YcS site/\lreach YcS site q e.
Proof.
revert en;induction p;intros en Check At Here;cbn[settlement_cut]in Check;try discriminate Check.
all:lazymatch type of At with
|lreach(Seq ?a ?b)_ _ _=>
destruct(mentions f a)eqn:No in Check;[discriminate|];
destruct(YKL _ _ _ _ _ _ _ At Here No)as(z&Run&Rest);
destruct(IHp2 z Check Rest Here)as(site&Path&Tail);exists site;split;[|exact Tail];
eapply Yn;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact Path]
|lreach(Dec _ _ _ _)_ _ _=>
destruct(lreach_dec _ _ _ _ _ _ _ _ _ At Here)as(v&Read&Sh&Rest);
destruct(IHp _ Check Rest Here)as(site&Path&Tail);exists site;split;[|exact Tail];
eapply Yn;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|exact Sh]]|exact Path]
|lreach(DecCall ?x _ ?g _ _)_ _ _=>
destruct(bool_decide(g=f))eqn:No in Check;[discriminate|];
destruct(bool_decide(x=strlit "out"))in Check;
[apply(f_equal(fun v=>match v with Some p=>p|_=>Skip end))in Check;cbn beta iota in Check;exists en;rewrite<-Check;exact(conj(reached_root _ _)At)|];
destruct(YgU _ _ _ _ _ _ _ _ At)as[(-> &_)|(pc&ls&rt&val&mid&Call&Run&Sh&Rt&Rest)];
[destruct Here as(-> &_);assert(X:bool_decide(f=f)=true)by(apply bool_decide_spec;reflexivity);congruence|
destruct(IHp _ Check Rest Here)as(site&Path&Tail);exists site;split;[|exact Tail];
eapply Yn;[eapply reached_child;[apply reached_root|econstructor;eassumption]|exact Path]]
end.
Qed.
End Settlement.
Theorem Ykyg clear {F}(en e:state 64 F)q args:
lreach Yal en q e ->YN q(YSp clear)args ->
exists site body ls rt val u,reached Yal en YcS site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]body ls rt/\
evaluate(body,set_locals ls(dec_clock site))=(Some(panSem.Return val),u) /\shape_of val=One/\shape_of val=rt/\
lreach Yeu(set_var(strlit "out")val(set_locals(locals site)u))q e.
Proof.
intros Path Here.
destruct(Ykyf clear en e Yal q args ltac:(destruct clear;vm_compute;reflexivity)Path Here)as(site&Reach&Tail).
destruct(YgU _ _ _ _ _ _ _ _ Tail)as[(-> &_)|(pc&ls&rt&val&mid&Call&Run&Sh&Rt&Rest)].
- destruct Here as(Bad&_);destruct clear;discriminate Bad.
- exists site,pc,ls,rt,val,mid;auto 8.
Qed.
End QdQc.

Module QdQd.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import Qlk QdQZ QdQX QdQY Q8b Qcpj Qa7 Qcd Qko.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdQa QdPX QdQW QdQV QdQ9 QcpW.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Import QdQc.
Local Example YfZi:FLOOKUP Yi(strlit "create_ether")=
Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example Yj9L:FLOOKUP Yi(strlit "clear_account_preserving_balance")=
Some([(strlit "addr",One)],(erase,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykyh input ctxt s0 k clear(x:S)args b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
code x=Yi ->QJ.entry_call x(YSp clear)args b ls rt ->
reached QG.entry_call(set_clock k s0)b(set_locals ls(dec_clock x)) ->
b=(if clear then erase else credit) /\amount_shaped(set_locals ls(dec_clock x)).
Proof.
intros D C(vs&_&Look&_)Site.
pose proof(code_hash_word input ctxt s0 k _ _ D Site)as H.
unfold lookup_code in Look;rewrite C in Look.
destruct clear;cbn[YSp]in Look.
- rewrite Yj9L in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst.
split;[reflexivity|split;[|split;[|exact H]]];intros v V;discriminate V.
- rewrite YfZi in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst.
match goal with W:list.LIST_REL _[_]_|- _=>inversion W;subst end.
split;[reflexivity|split;[|split;[|exact H]]];intros v V;[|discriminate V].
match goal with A:snd(_,Comb _)=shape_of ?w|- _=>change(Some w=Some v)in V;injection V as<-;exact(eq_sym A)end.
Qed.
End QdQd.

Module QdQe.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import Qlk QdQZ QdQX QdQY Q8b Qcpj Qa7 Qcd Qko.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcpW Qaag QagN QagO Qfd Qbo QN QagP Qcqn QdPX.
Section PayReturn.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y33 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Local Example writer_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ykyi input ctxt s0 k caller(s:S)ca mid post rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yeu caller ->Ya9 start ws ->
Yzo start caller body s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->
reached body s YwG mid ->evaluate(YwG,mid)=(Some(panSem.Return rv),post) ->Pay ca post.
Proof.
intros D start U P Rc Work Base M Addr Amount Init At0 After.
assert(Read:forall g z val,reached body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->Pay ca z).
{ intros g z val V E Arg Get.
destruct(Yj8B start caller body s getter g Base V)as(A&Site).
exact(Ykye O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller g z ca val
D U P Rc Work A Site(path_mapped _ _ _ _ M V)Arg
(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s g ca E Init)Get). }
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(y&Invoke&Ret).
destruct(Yc1 mid y None(strlit "modify_state_commit")args Invoke)as(b&ls0&rt0&v&last&En&CallRun&End&_).
assert(Ac:reached body s writer_commit mid)by(eapply reached_child;[exact At0|apply seq_left_run]).
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b=commit)in Id;subst b.
assert(At:reached body s commit(set_locals ls0(dec_clock mid)))by(eapply reached_child;[exact Ac|eapply called_run;exact En]).
rename mid into x.
unshelve epose proof(writer_to_commit T tail s x ca M Addr Amount _ Ac)as Case.
2:destruct Case as(g&z&val&hp&top&Visit&E&Arg&Get&Ax&Ap&Fresh0&Frame0).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(proj1(Read g z val V E Arg Get))))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
set(u:=set_locals ls0(dec_clock x))in*.
assert(Fresh:fresh_output z u hp top)by(destruct Fresh0;constructor;assumption).
assert(Frame:table_heap_frame z u hp top)by(destruct Frame0;constructor;assumption).
assert(A:Ya u(strlit "addr")ca).
{ pose proof En as(vs' &Args' &Lookup' &_);unfold args in Args'.
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(YP _ _(proj1 M)_ _ Ac),(proj2 writer_callees)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct(paid_copy O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High z u hp top ca
(Read g z val Visit E Arg Get)Fresh Frame)as(Q&K&Live).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(Yj6l O ws item bs pl rows n bo arr tx log buf msg fence first Layout u last ca v Mu Q A K CallRun)as(N&Move).
pose proof(Ykyd O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k u last commit v low outer src
D U P(Yn _ _ _ _ _ _(proj2 Base)At)Mu Q(or_intror(or_intror eq_refl)) (fun _=>ex_intro _ ca(conj A K))CallRun N Low High Move Live)as Lt.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
exact(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High last(empty_locals y)ca End
(conj N(conj(YR4 bs tx log msg fence first u last ca Move K)Lt))).
Qed.
End PayReturn.
End QdQe.

Module QdQf.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import Qlk QdQZ QdQX QdQY Q8b Qcpj Qa7 Qcd Qko.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdQa QdPX QdQW QdQV QdQ9 QcpW.
Local Abbreviation credit:=(Yh guestFn_create_ether).
Local Abbreviation erase:=(Yh guestFn_clear_account_preserving_balance).
Definition wipe:prog 64:=panLang.Call(Some(None,None))(strlit "destroy_storage")[Var Local(strlit "addr")].
Lemma erase_eq:erase=Seq wipe(writer_body cleared_rest).
Proof. reflexivity. Qed.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y33 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Theorem paid_credit input ctxt s0 k caller(s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yeu caller ->Ya9 start ws ->
Yzo start caller credit s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys credit s.
Proof.
destruct create_through as(A&B&C&E).
exact(paid_writer create_rest account_reach create_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller s ca).
Qed.
Lemma paid_wipe s ca:mapped s ->Pay ca s ->cheap_destroys wipe s.
Proof.
intros M Pay0 e R.
destruct(reached_step _ _ _ _ R)as[[E _]|(p&t&E&Next)];[discriminate E|].
unfold wipe in E;inversion E;subst.
destruct(Yklf s _ p ls rt(proj1 M)H5)as(-> &addr&A).
set(u:=set_locals ls(dec_clock s))in*.
destruct(YjVF u(Yh guestFn_destroy_storage)e(proj1 M)Next ltac:(vm_compute;reflexivity))as(_& ->).
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as(_&_&L0&B&_).
exact(YkyV u tx outer src addr M L0 B A).
Qed.
Theorem paid_erase input ctxt s0 k caller(s:S)ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yeu caller ->Ya9 start ws ->
Yzo start caller erase s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys erase s.
Proof.
intros D start U P Rc Work Base M Addr Amount Pay0 e R.
rewrite erase_eq in Base,R.
destruct(step_seq wipe(writer_body cleared_rest)s YkO(Yh guestFn_destroy_storage)e eq_refl eq_refl R)as[Inside|(m&Run&Later)].
{ exact(paid_wipe s ca M Pay0 e Inside). }
destruct(Yj86 _ _ s None m Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
destruct(Yklf s _ b ls rt(proj1 M)En)as(-> &_).
set(u:=set_locals ls(dec_clock s))in*.
assert(V:reached(Seq wipe(writer_body cleared_rest))s(Yh guestFn_destroy_storage)u).
{ eapply reached_child;[eapply reached_child;[constructor|apply seq_left_run]|apply called_run with(rt:=rt);exact En]. }
pose proof(Yn _ _ _ _ _ _(proj2 Base)V)as Site.
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as(Q&K&Live).
destruct(Yj6m O ws item bs pl rows n bo arr tx log buf msg fence first Layout u t v M Q Ev)as(N&Move).
pose proof(Ykyd O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k u t _ v low outer src
D U P Site M Q(or_introl eq_refl)ltac:(intros H;contradiction H;reflexivity)Ev N Low High Move Live)as Lt.
set(z:=set_locals(locals s)t)in*.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t z ca eq_refl
(conj N(conj(YR4 bs tx log msg fence first u t ca Move K)Lt)))as PayZ.
assert(Z:reached(Seq wipe(writer_body cleared_rest))s(writer_body cleared_rest)z).
{ eapply reached_child;[constructor|apply seq_right_run;exact Run]. }
pose proof(Yj8B start caller _ _ _ _ Base Z)as Bz.
destruct cleared_through as(A&B&C&E).
refine(paid_writer cleared_rest account_reach cleared_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller z ca D U P Rc Work Bz(path_mapped _ _ _ _ M Z)Addr _ PayZ e Later).
exact(conj(proj1 Amount)(conj(proj1(proj2 Amount))(code_hash_word input ctxt s0 k _ z D(proj2 Bz)))).
Qed.
End Charges.
End QdQf.

Module QdQg.
Import QVt QcXB Qux Qdr QJk.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas QJ QJb QJU QdW QcR Q3L Quf QNa QjF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qay QbX Qae QN.

Import QRD QaP QU QZ QdL QOo QGf Qaio Qaip.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Import Qlk QdQZ QdQX QdQY Q8b Qcpj Qa7 Qcd Qko.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcpW Qaag QagN QagO Qfd Qbo QN QagP Qcqn QdPX QdQe QdQf.
Definition Ykyj(body:prog 64):=forall(s t:S)rv,
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists mid post,reached body s YwG mid/\
evaluate(YwG,mid)=(Some(panSem.Return rv),post) /\Yl t=Yl post.
Lemma Ykyk:Ykyj(writer_body create_rest).
Proof.
intros s t rv Run.
assert(Site:reached(writer_body create_rest)s(writer_body create_rest)s)by constructor.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&Lk&Enter&Look&Next&Rest&End&Cfin).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD YYx YVy b fin rv eq_refl Rest)as(u&Copy&Add).
assert(AtU:reached(writer_body create_rest)s YVy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeN _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk2&SumAt&Plus&St&Rem&Finish&Cpost).
lazymatch type of Rem with evaluate(_,?x)=_=>set(st:=x)in*end.
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwG st post rv eq_refl Rem)as(mid&StoreRun&After).
exists mid,post;split;[eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]|exact(conj After(eq_trans End Finish))].
Qed.
Lemma Ykyl:Ykyj(writer_body cleared_rest).
Proof.
intros s t rv Run.
assert(Site:reached(writer_body cleared_rest)s(writer_body cleared_rest)s)by constructor.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&Lk&Enter&Look&Next&Rest&End&Cfin).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD YYx YdVv b fin rv eq_refl Rest)as(c&Copy&Writes).
assert(AtC:reached(writer_body cleared_rest)s YdVv c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 0)])(Const(n2w 0)))YdVw c fin rv eq_refl Writes)as(d&Zero&More).
assert(AtD:reached(writer_body cleared_rest)s YdVw d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 48)])(Var Global(strlit "empty_code_hash")))YwG d fin rv eq_refl More)as(mid&Hash&After).
exists mid,fin;split;[eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]|exact(conj After End)].
Qed.
Section PayReturn.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrc O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(Yol O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuJ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y33 bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Hypothesis Ends:Ykyj body.
Theorem Ykym input ctxt s0 k caller(s:S)ca t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
reached QG.entry_call start Yeu caller ->Ya9 start ws ->
Yzo start caller body s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->Pay ca t.
Proof.
intros D start U P Rc Work Base M Addr Amount Init Run.
destruct(Ends s t rv Run)as(mid&post&At&Ev&E).
exact(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High post t ca E
(Ykyi T tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller s ca mid post rv D U P Rc Work Base M Addr Amount Init At Ev)).
Qed.
End PayReturn.
End QdQg.

Module QdQh.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ Qdi QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qau Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC QaM Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM QaD Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QbO QgV QbH QgS QfW Qco Qfh QNo Qde QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QEb QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qao Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 QAV Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qaa QMI QaI QMy QN Qaq QG Qad Qxe QdE QcB QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Q8w Qd36 Qd3R Qd3S.
Import QgE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qny QvD Qd5m QTa QQo Qcrd Qn7 QSY QGP Qzk QLh QRr QS4 QIq Qug QpN QE5 QcW QdC QRk Qrr Qh4 Qcf Qchj Qcu4 QPS QvC QCj QuF QFM QSb QZg QLd Qcrg Qd6l Qd6o Qd6s Qd6t.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qd6u.
 
Import Qd6z Qd7d QdFi Qd6w QdN QxV Qln Qae.

Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qd6u.
Local Opaque evaluate Yi guestAst.

Definition Ykyn(start:S)lower:=forall site ls ret out,
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached QG.entry_call start Yeu caller ->lower+13<=clock ret ->
exists en bo arr pl rows n bs msg tx,YjaR en ret bo arr pl rows n bs msg out tx.
Theorem Ykyo input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YjaB start(lower+1+1+1+1+1) ->
Ykyn start lower.
Proof.
intros D start(Transfers&Bank)U P Vectors Clears Results sc els ret packet Rc Enter Body caller Cont Tfin.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(YaE _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(YQx input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))
as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YOp input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjaD _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YLf start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjaC _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Hit)as Ten.
destruct(YRy input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjDm start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Qcrd.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(YEH input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
 
destruct(YjGm input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yj sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm5.YcL bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
 
pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjGn input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs
D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)
as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
pose proof Facts as((MsgW&Region&Cell&PtrLow&_) &_&_& (Tabs&_) &_).
assert(Ts:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))by(destruct Tabs as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T&_);exact T).
assert(Seeds1:Yb1 start(lower+1+1))by(intros high H;exact(Seeds high ltac:(lia))).
pose proof(Yn1 start lower(lower+1)ltac:(lia)Auth)as Auth1.
pose proof(Y4f start(lower+1)(lower+1+1)ltac:(lia)Sites)as Sites1.
pose proof State as(((_&CacheEn&_) &_) &_).
assert(Hen:Yo en tx).
{ pose proof CacheEn as(h&_&_&Hh&_).
pose proof(YjaK input ctxt s0 k(lower+1)b en sc bo arr pl rows n bs c h D U1 P1 Seeds1
(Yjah start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs)Rest Places Rb Cat At State Hh Hit ltac:(lia))as T.
rewrite Ts in T;injection T as<-;exact Hh. }
assert(Wrapper:reached QG.entry_call start Ybf(set_locals els(dec_clock sc)))
by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
destruct(YAJ _ _ _(YP _ _(proj1 M)_ _ Wrapper)Body)as(out&Out&Top&_).
injection Out as<-.
exists en,bo,arr,pl,rows,n,bs,msg,tx.
destruct PtrLow as[->|Low].
- exact(Yk0T input ctxt s0 k(lower+1)b en bo arr pl rows n bs c tx sc ret els msg packet D U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)Auth1 Sites1 Roots Debits
Places Rb Cat At State Hen Hit Enter MsgW Cell Top Body ltac:(lia)).
- exact(YjaS input ctxt s0 k(lower+1)b en sc ret els msg ptr packet bo arr pl rows n bs c rcs tx D U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)Auth1 Sites1 Roots Debits
Places Rb Cat Seed Rcs At State Hen Hit Enter MsgW Region Cell Low Top Body ltac:(lia)).
Qed.
Theorem Ykyp input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->forall lower,lower<=clock start ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Ykyn start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:Yb1 start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YzK input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjmc input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest
(Yjah start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjaB start(lower+1+1+1+1+1))
by exact(Yjmb input ctxt s0 k(lower+1)D(YjZd start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(YjKH input ctxt s0 k(lower+1)D U P Seeds
(Yjt6 start _(Yjt7 input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjJv input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave
(Yk0W input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)
Places Rb Cat Raw Stb Rcs At Time))). }
exact(Ykyo input ctxt s0 k lower D Meter U P Vectors Clears Results).
Qed.
End QdQh.

Module QdQi.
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
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QF7 QaE Qat Qgx Qav Qcz QcG Qb5z QZm QZQ Qa4 QLK QYb QaY QbE Qb1J Qb1I QcH Qdq Qb0 Qrm Qwt QEV Qou QeD QmP QIM QUV QH8 QRF Qb1 Qez Qbo Q22 Qc5 QJQ Qdi QYB QY8 Qgj Qc6 Qdp Qjn Qdb QA4 QvJ QmW QaL QcI Qzo QfF Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc QCW Q0e QuB Qcc Qvb QmK Qre Qc1 Qwh QdS QjY QtY QPo Qlz Qbb QaH Qa5 QZ0 QjN QeJ QjP Qxr QiK QVs Qwn QBP QaB QtS Q9n Qyb Qfd Qri Qmo Q9u Qkx Qvs QbR Q4P QIr QSu Qoi Qq8 QlG QmL QpL QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qg6 QgZ Qau Qv3 QvL QnJ QpR Q7A QT5 QSP QbV QxN Qlr QCA QbC QaM Q80 Qb5 QfP QCM QCG QuY QzS Qs9 QTO Q9A QNH Qpp QUk QPR QP9 Qd3P Qas2 QarP Qas4 Qas6 QvF Qqu Qas1 QarM QaD Qaw QcD QaO QbJ QaG QgT Qfl QdT Qdd Qbf QaK Qbi QcU Qlf QbO QgV QbH QgS QfW Qco Qfh QNo Qde QaeJ QaP QmA Qky QjW QfX Qch Qbr Qbg QAv QdP Qbq Qbu QbX Qbv Qam Qe0 Qi2 QaeK QzJ Qdu QdN QLm Qtv Qc2D QcGq QR0 QmY Qah4 QqU QBL QbAo QQf Qah3 Qf0 Qak QOV Qagc QEb QbWk Qagg QagS QagU Qeu Qva QbI ProtectedGlobal QcGr QzU Qao Qbw QEx Qas3 QarL QsC Q4i QFj Q5H QlE Qjw QlC QZl Qarz QagG QcqU Qn6 QAV Qb9 Qcj Qd5 Q9L QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qaa QMI QaI QMy QN Qaq QG Qad Qxe QdE QcB QRU Q2X QeW Qa7 Qca Qa9 Qbk QaT Qck Qiz Qko Qnd Q3Q Qh8 Qjb QlK QeL Qay QcmJ QcmH QcL Qol QeI QaQ QmE Qaz QaC Qa8 Qby Qar Qb6 QD6 Qas QaA QaW QlF QgD Qae Qnx Qcbo Qag Qir QEl Qac QZ5 QbA Qax Qbx Qbl QM2 Q8b QcpP QwQ QMp QMd Q8F QLX QMq QcpR Qbp QZ QCe ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QZF QbmW QCB Qcq QaS QcpU Qcbr QU QcpV QcpW QcpX QcpY QcpZ Qcpb Qcpc Qcpd Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Q9r Qcpm Qcpn Qcpo Q9l Q7Z Qcb QaV QcmP QaN Qka QcqQ Qfn QiD Q1k QaR Qkj QtW QvW QfJ QlS Qc4r Qfy QdF Qee Ql7 Q64 Qd3Q QcqV Q8w Qd36 Qd3R Qd3S.
Import QgE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qny QvD Qd5m QTa QQo Qcrd Qn7 QSY QGP Qzk QLh QRr QS4 QIq Qug QpN QE5 QcW QdC QRk Qrr Qh4 Qcf Qchj Qcu4 QPS QvC QCj QuF QFM QSb QZg QLd Qcrg Qd6l Qd6o Qd6s Qd6t.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qd6u.
 
Import Qd6z Qd7d QdFi Qd6w QdN QxV Qln Qae.

Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Import HostMemory.
Import QtY QPo Qmo QpR Qlz Qbb QaH Qas Qa5 Qaq QY QaO QZ0 QjN QeJ QaN Qbr QjP QaV Qco Qaa QJ Qac Qa7 QbO Qko QQ Qab Qam Qae Qdu QaB Qxr QiK QVs Qwn QBP Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaB QmY QY QtS QaN QQ QbT Qbv Qab Q9n QJ Qyb QwQ Qfd Qa7 QN QG Qri Qmo Qam QAV Q9u Qkx Qvs QbR Qaz Q4P QIr QUk QSu Qoi Qq8 QlG QmL Qs9 QpL QcM QtL QCv Qt2 QeG Qd0 Qcr QMY Qic Qn1 Qcd Qg6 QgZ Qau Qaj Qv3 QvL QnJ QpR Qdu QPR Q7A QT5 QSP QcL QbV Qpp QxN QqU Qlr QCA QbC Q80 Qbk QaT Qca Qa9 Qnd Qby Qah Qb5 Qir QfP QcpN QP9 QZU QcpL QEf QCM QCG QuY Qcp0 Qgx QdN QZ QpN QzU QTO QRH Qcqr Qcqs Qcqf QQo Qug Qdw QTM QcrW QcrQ QuF QKr QIc Qcf QaM Qaa Qcrd QlU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaN Qb5 Qcc QpN QdD Qam Qa7 Qbv QJ Qac Qko QbO QeW QpR QBP QGP Qzk QS4 QIq Qcrf QFM QZg Qcrh QtL Qug Qau Qaj Qab Qcu1 Qcu2 QIS QP9 QQo QW7 Qkx Qvs QfP QZU QzU QEf QcuF QRH Q1k QuM Qcuu Qcut QcuS QcuT QcuE Q7u QcuP Qcuv Qcuw Qcux QLd QCj QuF QvC Qy2 Qzi QcuR QsX Qc1 Qcv QL4 Qlz QgE QwQ QyG QKr QoG QlU QMQ QcvR QcvQ Qczb QcuG QcuD Qny Qd7b Qd7c QxV Qln QdN Qd7d Qd7e QUC QWh Qd36 Qd3Q Qd3S Qd7C QzS Qi2 Qd7f QdD1 QdD2 QdDV QdDo QdDp Q7j QvD QdFi QdFj QcvI QcvF Qd6u QdCz QdEL QAk QdK Qik.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qd6u.
Local Opaque evaluate Yi guestAst.

Definition Ykyq(start:S)lower:=forall site ls ret out,
reached QG.entry_call start YcS site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->
evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached QG.entry_call start Yeu caller ->lower+13<=clock ret ->
exists bs pl rows n bo arr tx log buf msg fence first,
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\w2n tx<=w2n out/\
Y7 caller bs tx msg fence first(fun p k=>p=out/\k=96) /\
(exists en,YjaR en ret bo arr pl rows n bs msg out tx).
Theorem Ykyr input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YjaB start(lower+1+1+1+1+1) ->
Ykyq start lower.
Proof.
intros D start(Transfers&Bank)U P Vectors Clears Results sc els ret packet Rc Enter Body caller Cont Tfin.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(YaE _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(YQx input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))
as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YOp input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjaD _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YLf start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjaC _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Hit)as Ten.
destruct(YRy input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjDm start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Qcrd.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(YEH input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
 
destruct(YjGm input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
pose proof Fee as(InvS& (_&Position) &_&FeeWord).
pose proof(Names _ _ Hit)as Be.
assert(Cf:Yj sc env 32=Word fee)by exact(eq_trans(FeeWord env(Names _ _(reached_root _ _)))FeeCell).
pose proof(proj2 InvS c eq_refl)as CatS.
pose proof CatS as((Bs&_) & (idx&h1&key1&log1&bs1&tab1&_&Sk1&J1&_&_&KeyLog1&_&_&Fields1&_) &_).
pose proof(proj1 Fields1)as Bo.
assert(FeeKey:Qm5.YcL bs fee).
{ destruct(Credit _ sc bs Hit FeeWord Bs(fun _ _=>False))as[(_&E)|(_& [])];left;exact E. }
 
pose proof Entry as(rd&rn&rc&sd&sn&scap&Rc3&Sc3&Ready).
pose proof(RawEnd pub count Pub Count)as RawLo.
destruct(YjGn input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs
D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)
as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
destruct(YjZq input ctxt s0 k(lower+1)(lower+1+1+1)b en sc e bo arr pl rows n bs c raw stb rcs
D U P Sponge CodeBo BsBo CBs Mb Seed Rcs RawEnd ArrStb At Guard Entry Linked Hit Indexed ltac:(lia)Fee FeeLinks)
as(tx1&msg1&rd1&rn1&rc1&sd1&sn1&cap1&j1&Ts1&_&_&_&Bound&_&Away&_& ((_&Vr1&_) & (_&Vs1&_) &_)).
destruct(YjZp start en sc pub count M At Hit Pub Count)as(j&Index&Lt).
pose proof Facts as((Msg&_&_&_&_&Sk&Jl&_) &_&_& (Tabs&_&_&_&Warm&_) &_& (_&_&_& (Vr&_) & (Vs&_) &_) & (MsgP& (_&LogBo&BoArr&ArrTx&_) &_&SKO&_)).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in Sk;change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jl.
rewrite Sk in Sk1;injection Sk1 as<-;rewrite Jl in J1;injection J1 as<-.
assert(Ts:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))by(destruct Tabs as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T&_);exact T).
rewrite Ts in Ts1;injection Ts1 as<-.
assert(Left:YjaR en ret bo arr pl rows n bs msg packet tx).
{ pose proof Facts as((MsgW&Region&Cell&PtrLow&_) &_&_& (TabsLeft&_) &_).
assert(Seeds1:Yb1 start(lower+1+1))by(intros high H;exact(Seeds high ltac:(lia))).
pose proof(Yn1 start lower(lower+1)ltac:(lia)Auth)as Auth1.
pose proof(Y4f start(lower+1)(lower+1+1)ltac:(lia)Sites)as Sites1.
pose proof State as(((_&CacheEn&_) &_) &_).
assert(Hen:Yo en tx).
{ pose proof CacheEn as(h&_&_&Hh&_).
pose proof(YjaK input ctxt s0 k(lower+1)b en sc bo arr pl rows n bs c h D U1 P1 Seeds1
(Yjah start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs)Rest Places Rb Cat At State Hh Hit ltac:(lia))as T.
rewrite Ts in T;injection T as<-;exact Hh. }
assert(Wrapper:reached QG.entry_call start Ybf(set_locals els(dec_clock sc)))
by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
destruct(YAJ _ _ _(YP _ _(proj1 M)_ _ Wrapper)Body)as(out&Out&Top&_).
injection Out as<-.

destruct PtrLow as[->|Low].
- exact(Yk0T input ctxt s0 k(lower+1)b en bo arr pl rows n bs c tx sc ret els msg packet D U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)Auth1 Sites1 Roots Debits
Places Rb Cat At State Hen Hit Enter MsgW Cell Top Body ltac:(lia)).
- exact(YjaS input ctxt s0 k(lower+1)b en sc ret els msg ptr packet bo arr pl rows n bs c rcs tx D U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)Auth1 Sites1 Roots Debits
Places Rb Cat Seed Rcs At State Hen Hit Enter MsgW Region Cell Low Top Body ltac:(lia)).
}
set(V:=YiA raw rd rc stb sd scap)in*.
assert(Heap:exists hp:word 64,w2n rd+8*rc<=w2n hp/\w2n sd+8*scap<=w2n hp).
{ destruct Facts as(_&_&_&_&_& (_&_&_& (_&_&_&_&F1&_) & (_&_&_&_&F2&_) &_) &_);exists packet;exact(conj F1 F2). }
assert(Same:rd1=rd/\rc1=rc/\sd1=sd/\cap1=scap).
{ destruct Vr as(A1&_&A3);destruct Vr1 as(B1&_&B3);destruct Vs as(E1&_&E3);destruct Vs1 as(F1&_&F3).
rewrite A1 in B1;rewrite A3 in B3;rewrite E1 in F1;rewrite E3 in F3.
injection B1 as ->;injection F1 as ->;apply(f_equal(fun v=>match v with Word x=>w2n x end))in B3;apply(f_equal(fun v=>match v with Word x=>w2n x end))in F3;cbn beta iota in B3,F3.
destruct Heap as(hp&H1&H2);pose proof(w2n_lt hp);pose proof(w2n_lt tx).
pose proof(proj1(proj2(proj2(Bound rd1(8*rc1)ltac:(right;right;right;left;auto)))));pose proof(proj1(proj2(proj2(Bound sd1(8*cap1)ltac:(do 5 right;auto))))).
rewrite !w2n_n2w,!N.mod_small in B3 by lia;rewrite !w2n_n2w,!N.mod_small in F3 by lia;auto. }
destruct Same as(-> & -> & -> & ->).
assert(VB:forall b0 len,V b0 len ->88<=w2n b0/\24<=len/\w2n b0+len<=w2n tx/\w2n bs+80<=w2n b0)by(intros b0 len I;apply Bound;right;right;exact I).
destruct(Position env Be)as(EnvBo&_&EnvLog);specialize(EnvLog log Jl).
assert(EnvTx:w2n(env+n2w 32)%w+24<=w2n tx)by lia.
 
destruct Admit2 as(e2&pl2&rows2&n2&bo2&arr2&tx2&log2&buf2&Route2&Ts2&J2&Ac)eqn:AdmitE;clear AdmitE.
rewrite Ts in Ts2;injection Ts2 as<-;rewrite Jl in J2;injection J2 as<-.
destruct(YiLj start sc e2 _ bs pl rows n bo arr tx log buf msg fence first _ pl2 rows2 n2 bo2 arr2 buf2 M Route2 Sponge Tabs
(proj1(proj1(proj2(proj2 Facts))))Warm Ac)as(world&item&Gaps&_&Live&JGap&_).
pose proof Cache as(hp&world0&item0&Hpc&_&Wc&_&Split).
assert(One:forall w q,YaC sc w q ->w=world0/\Yx q=Yx item0/\forall p i,YZ q p i ->YZ item0 p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Wc as(N1& (_&A1) &_&_&R1).
assert(h2=hp)by(unfold Yo in Hpc,Hh2;rewrite Hpc in Hh2;now injection Hh2);subst h2.
assert(w=world0)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yx q=Yx item0)by(rewrite A1 in A2;now injection A2).
split;[reflexivity|split;[exact Addr|]].
rewrite(Ya7 sc hp hp q item0(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
assert(Low:forall w q,YaC sc w q ->forall p i,YZ q p i ->w2n p+i<=w2n bs \/w2n arr+128<=w2n p)
by(intros w q L p i Sg;destruct(Split p i(proj2(proj2(One w q L))p i Sg))as[B|(B&_)];auto).
assert(VClear:forall w q,YaC sc w q ->forall b0 len,V b0 len ->forall p i,YZ q p i ->YU b0 len p i).
{ intros w q L b0 len I p i Sg;destruct(Low w q L p i Sg)as[B|B].
- pose proof(VB b0 len I);unfold YU;lia.
- destruct L as(h&Hh&_&_&_&Wq);refine(Away h w q Hh Wq b0 len p i _ Sg B);right;right;exact I. }
assert(AtItem:forall w q,YaC sc w q ->forall p i,YZ q p i ->YZ item p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Live as(h&Hh&_&_&_&N1& (_&A1) &_&_&R1).
assert(h2=h)by(unfold Yo in Hh,Hh2;rewrite Hh in Hh2;now injection Hh2);subst h2.
assert(w=world)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yx q=Yx item)by(rewrite A1 in A2;now injection A2).
rewrite(Ya7 sc h h q item(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
set(A:=fun(b0:word 64)(len:N)=>V b0 len \/(b0=log/\len=YJ) \/(b0=tx/\len=72)).
assert(Jb:16<=YJ)by(vm_compute;discriminate).
assert(Sp:88<=w2n YG)by(vm_compute;discriminate).
destruct(Clears bo arr pl rows n bs c en sc els ret packet tx msg A Places State At Hit Enter Body ltac:(lia)Ts Msg)as(fence2&first2&Exit&After).
{ intros b0 len[I|[(-> & ->)|(-> & ->)]];[pose proof(VB b0 len I);lia|lia|lia]. }
{ intros w q L b0 len[I|[(-> & ->)|(-> & ->)]]p i Sg;[exact(VClear w q L b0 len I p i Sg)|exact(JGap p i(AtItem w q L p i Sg))|exact(proj1(proj2(Gaps p i(AtItem w q L p i Sg))))]. }
assert(RcsArr:w2n rcs+16*j+24<=w2n arr)by lia.
assert(RcsRaw:w2n rcs+16*j+24<=w2n raw)by lia.
assert(VTx:forall b0 len,V b0 len ->w2n b0+len<=w2n tx)by(intros b0 len I;exact(proj1(proj2(proj2(VB b0 len I))))).
destruct(Yja8 input ctxt s0 k lower sc ret els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j world item fence2 first2
D U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Rc Enter Body ltac:(lia)Cont Facts Places Admit2 FeeLinks
Bo Be Index Cf FeeKey EnvBo EnvLog EnvTx PlHi RowLo RowHi KeyLo KeyLog1 ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx Live)as(fence1&first1&Packet& (Top&Own) &_).
- intros b0 len[(-> & ->)|[I|(-> & ->)]]p i Sg.
+destruct(Low _ _ Live p i Sg);unfold YU,Yc6;lia.
+exact(VClear _ _ Live b0 len I p i Sg).
+destruct(Low _ _ Live p i Sg);unfold YU;lia.
- exact Exit.
- exact After.
- exact(Results en sc els ret packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j
Places State At Hit Enter Body ltac:(lia)Facts Index ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx(fun w q L b0 len I=>proj2(After w q L)b0 len(or_introl I))).
- exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence1,first1;exact(conj Packet(conj Top(conj Own(ex_intro _ en Left)))).
Qed.
Theorem Ykys input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo8 start ->YLM start ->forall lower,lower<=clock start ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Ykyq start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycu _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:Yb1 start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(YzK input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjmc input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest
(Yjah start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjaB start(lower+1+1+1+1+1))
by exact(Yjmb input ctxt s0 k(lower+1)D(YjZd start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(YiT _ _ Setters)
(Yn1 start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(YjKH input ctxt s0 k(lower+1)D U P Seeds
(Yjt6 start _(Yjt7 input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjJv input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave
(Yk0W input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)
Places Rb Cat Raw Stb Rcs At Time))). }
exact(Ykyr input ctxt s0 k lower D Meter U P Vectors Clears Results).
Qed.
End QdQi.

Module QdQj.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qc2 QG QQ QJ Qaa Qaj Qau Qde Qcn Qai QjN Qam Qqs Qqf Qmx Qi6 Qja QaM Qcf QvD QAk QuO QnM QhV Qij QeM QeO Qlh Qo8 Qoq QGj QE1 QGZ QBx QCT QH1 QFx QE6 Q7B QdLt Q9D.
Open Scope N_scope.
Import QdD Qkx Qai Qcf Qco QbO QdMV.
Local Opaque inner_limit YgL evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YFb Ys2 YhM.
Import QdPM QdPN QdPL QdPO QdM3 QdLq QdPI QaT Qax QcP Qck Qbk QI5 Qas9 Qasa Qaf Qco QbO.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdPP QdPT QBU QdNI Qac QLL Qb1 Qc9 QQ QdPd QdPe QdPf QdPg QdIh QdIV QdHW QU9 Qcc Qg6 Qab Qa2 Qrm QbOC Qa9 Qao QjF Qax QcR Qfm QiJ QaX Qbe Q21 QXb QdPh QdPi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgu QdPj QdPk QdPl QdPm QdQU QdQC Qb7.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import finite_map.
Import Q8w QaR QdMk QdMy Qa7 QU QdQh Qd7B Qd1d QuM QY Qac.
Import words.
Import QKw QdQi QdQW QdQX Qd6v.
Definition joint_return(start caller:S):=
exists out bs pl rows n bo arr tx log buf msg fence first outer src,
Ya caller(strlit "out")out/\
payment_packet start(Yhw 13 caller)bs pl rows n bo arr tx log buf msg fence first/\
w2n tx<=w2n out/\
Y7 caller bs tx msg fence first(fun p k=>p=out/\k=96) /\
Y33 bs tx msg fence first(w2n out+96)outer src caller.
Theorem Ykyt:covered_starts(fun _ _ s0 k=>
forall caller,reached QG.entry_call(set_clock k s0)Yeu caller ->
joint_return(set_clock(k+13)s0)caller).
Proof.
refine(YbZ _ _ _(Yqv 13 _(YaA _ _ Yhr(YaA _ _ Yc3 YfK)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)caller Rc.
unfold start_setup in D;unfold Yf2 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgW(set_clock(k+13)s0)M B(YgY _(proj1 M)Sites))as(U&P).
destruct(Ycu _ _ _ U P)as(U1&P1).
pose proof(Yos 13 _ _ _ _ Rc)as At.
destruct(YkiE(set_clock(k+13)s0)(Yhw 13 caller)M At)as(site&ls&ret&out&Site&E&Run&Eq).
assert(T:0+13<=clock ret)by(pose proof(f_equal(@clock 64 _)Eq)as K;change(clock caller+13=clock ret)in K;lia).
rewrite Eq in At.
destruct(Ykys input ctxt s0(k+13)D Meter Runs 0(N.le_0_l _)U1 P1 site ls ret out Site E Run At T)
as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Packet&Top&Own&
en&last&log2&buf2&dir&fence2&first2&stop&_&Low&High&_&_&View&_).
rewrite<-Eq in Packet,Own.
apply(YuN(Yhw 13 caller)caller _ _ _ _ _ _ eq_refl)in Own.
pose proof(YjaU _ _ _ _ _ _ _ _ _ _ _ _ _ _ en ret caller(f_equal(@Yl _)Eq)View)as(_&_&_&Iter&_).
destruct(YkyZ caller _ _ _ _ _ _ _ _ _ _ _ _ _ Iter)as(outer&src&Count&Bounded&X&Owned&Bounds).
exists out,bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,outer,src.
refine(conj _(conj Packet(conj Top(conj Own(conj Count(conj Bounded _)))))).
- change(Ya(Yhw 13 caller)(strlit "out")out);rewrite Eq.
unfold Ya,set_var;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exists X;exact(conj(YjaG caller bs tx msg fence2 first2 fence first X(fun p k=>p=out/\k=96)Owned Own)Bounds).
Qed.
End QdQj.

Module QdQk.
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr.
Import ffi.
Import List.
Import QcHK QcI7 Qct Qar Qxk QcHU QaY QdH Qfk Qdn QdG Qac Qb7 Qa7 QqR QcHS QcHY QcHZ QcHa QcHb QcHd QeC Qj3 QOE QdX Qaq Qas QcHe QcHf QcHg QcHi QcHj QcHy Qbk6 QcHz QcI1 Qbi Qbh QPY QaU Q8M QgI Qbg QcD Qdk QdP Qbw QQv Qap Qd9 QaG QaK Qak QY QU Qce Qah Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag Qer QoF QnX QazL Qfa QCW QcI0 Qfc QgH Qcg QaE Qat QcZ QcI2 QcI3 QZr Qud QcI4 QcI5 QcI6 QcHc QHa QaW Qee QlF Qg6 Qad.
Import Parameters SourceSemantics.
Import Qcdc QeC Qjj QcI3 QcHz QAi QcHT QcHZ QcHU QcI7 QcI4 QcI5 QcDy QcHb QcI2 QcHN Q0n QcHO Qer Qew QdK QN QZr QwO QcFy QG QcdW QcdX QcdZ Qcde QlU QbRR QcI8 QEH QcHA QQ Qaj QcH9 Qau Qai QL9 Qdk QT9 Q6R QcoG Qd4w QPS QYW Qkx QQg QcPi QRv QCu QdC Qfn QaNZ Qg7 QjH Qj3 Qd59 Qd55 Qd5A Qd58 Qd2Z Q9M Qczc Qd2a Qd2E Qd2V QcI6 QcHj QcHK.

Import Qm5 QRv Qfn QaA QmE Qaz QaK QQL Qct QdC Qag QgH Qb7 Qcu4 QPS Qczf QRr QaNZ QbC Qaj QLM.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import QdF QIR Qcyu Qan QdC.
Definition Ykyu(s:S)msg:=exists bs pl rows n bo arr tx log buf fence first src dst,
YpD s bs pl rows n bo arr tx log buf msg fence first/\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Yj s msg 16=panSem.Word src/\Yj s msg 32=panSem.Word dst/\
(YcL bs src \/YiF s bs tx msg fence first src) /\
(YcL bs dst \/YiF s bs tx msg fence first dst).
Lemma prepared_address_rows(s:S)bs pl rows n bo arr tx log buf msg fence first src dst(owns:word 64->N->Prop):
YpD s bs pl rows n bo arr tx log buf msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Y7 s bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
Yaw s ->w2n(YE bs)+59<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yj s msg 16=panSem.Word src ->Yj s msg 32=panSem.Word dst ->
(YcL bs src \/YiF s bs tx msg fence first src) ->
(YcL bs dst \/YiF s bs tx msg fence first dst) ->
Ykyu s msg.
Proof.
intros Bag Lo Hi R Sub Links KeyTx J From To Src Dst.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
pose proof(YvE s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Yej s bs tx msg fence first _ owns R Sub)Links KeyTx)as Ix.
exists bs,pl,rows,n,bo,arr,tx,log,buf,fence,first,src,dst;split;[exact Bag|split;[exact Lo|split;[exact Hi|]]].
exact(conj(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Rows)))(conj J(conj From(conj To(conj Src Dst))))).
Qed.

 
Lemma launch_journal(s z x:S)log:
Ybt x log ->evaluate(Yrz,z)=(None,x) ->Yy z=Yy s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(J&_)Store Same;destruct(Ybj _ _ _ _ Store)as(_&G).
rewrite<-(f_equal snd Same:globals z=globals s),<-G;exact J.
Qed.

 
Theorem Ykyv input ctxt s0 k lower(x p:S)msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->Yhu start(lower+1) ->
lower+1+1<=clock x ->QYW.YiNx start x p msg ->
forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->Ykyu s msg.
Proof.
intros D start U P Systems Txs Res TimeX Launch s Prep Ts.
destruct(created_launch_links input ctxt s0 k lower x p msg D U P Systems Txs Res TimeX Launch)
as(sc&c&child&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&
Rsc&TimeP&ToP&Entry&Inc&Open&_&Msgs&_&_&Words&Mc).
pose proof(YjON _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
destruct Launch as(s1&z&o&ls&rt&ch&t&w&lw&Rp&Prep1&_&Store&Same&_&_&_&_&_&_&_&_&_&_&_&PX&_).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
destruct Orders as(O1&O2&O3&O4&O5&O6&O7&O8&O9&_).
destruct(YjOM input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s child
D U P O1 O2 O3 O4 O5 O6 O7 O8 O9 Rp Open Prep ltac:(lia))as(((R&_) &_& ((Links&_) &_) &Bag&_) &_&Cells&_).
destruct R as(R&_).
destruct Entry as(_&_&_&_& (_&_&_&ArrTx&_) &_&_&_&Room&_&_&_&_&_&_&_&_&_&_&_&_&KeyArr&_).
pose proof Open as(_&Names&_&_& (_&_& (src&FromCell&SrcQ) &dst&ToCell&DstQ) & (_&_&_&Place) &_).
pose proof(launch_journal s z x log(Names Ycg x PX)Store Same)as Jn.
pose proof(YaE _ _ _ _ ToP)as Tsc.
pose proof(YhsS input ctxt s0 k lower D U P Res)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(At16:YB msg 176(msg+n2w 16)%w)by(unfold YB;rewrite Yq by lia;lia).
assert(FromSc:Yj sc msg 16=panSem.Word src).
{ unfold Yj in FromCell|-*;rewrite<-(Words _ At16),<-(Msgs _ At16);exact FromCell. }
pose proof(proj1(Sender sc Rsc ltac:(lia))msg src Mc FromSc)as SrcAl.
destruct(Place dst ToCell)as(DstAl&_).
assert(KeyTx:w2n(YE bs)+59<=w2n tx).
{ lia. }
pose proof O5 as(BL&LB&BA&AT&_).
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src dst wide Bag BL ltac:(lia)R _ Links KeyTx _ _ _ _ _).
- intros b len O;apply O4;left;exact O.
- exact Jn.
- rewrite(Cells 16 ltac:(lia));exact FromCell.
- rewrite(Cells 32 ltac:(lia));exact ToCell.
- right;exact(YhtM s bs tx msg fence first src wide SrcAl SrcQ R).
- right;exact(YhtM s bs tx msg fence first dst wide DstAl DstQ R).
Qed.

 
Theorem Ykyw input ctxt s0 k lower(x p:S)msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->Yhu start(lower+1) ->
lower+1+1<=clock x ->QYW.Yaov start x p msg ->
forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->Ykyu s msg.
Proof.
intros D start U P Systems Txs Rest TimeX Launch s Prep Ts.
destruct Launch as(s1&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep1&_&Store&Same&_&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YjXB sc els _ m(YP _ _(proj1 M)_ _ Rc)Mc Enter)as Me.
assert(CE:reached YcS sc Yhm e).
{ assert(Shape:exists key sh q,YcS=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
destruct Shape as(key0&sh0&q0&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
assert(m=msg).
{ pose proof(YcSL _ _ _ _(strlit "msg")_ w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rc CE))Route)as L.
pose proof(eq_trans(eq_sym(Mw:FLOOKUP(locals w)(strlit "msg")=_))(eq_trans L Me))as E;injection E as E;exact(eq_sym E). }
subst m.
assert(ToP:reached YcS sc Yax p)
by exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(YdO _ _ _ _ _ Route)(Yn _ _ _ _ _ _ WP EP))).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
pose proof(YaE _ _ _ _ ToP)as Tsc.
pose proof(YQx input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as Facts.
destruct(YOp input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD9 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YXJ input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjLE input ctxt s0 k lower sc els w lw o ls rt child t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Gen Mo Ent Open
ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))
as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&HeapSc&OpenS&_&_&_&_&Later).
rewrite<-Ep in OpenS,Later.
destruct(ordinary_preparation input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp OpenS Prep ltac:(lia))as(((R&_) &Cache&_) &_&_).
destruct(@Qd5j.ordinary_preparation_journal(fun i c=>c=Yj p msg i)input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp OpenS(fun i _=>eq_refl)Prep ltac:(lia))as((LinksS&Owner) &Cold&Kept).
pose proof OpenS as((_&_&Sponge&PlBs&_&KeyArr&ArrBuf&BufTx&Geo&BsKey&_&Room&Stop&StopHi) &_&Names&_& ((Rq&_) &_) & (_&_& (src&FromCell&SrcQ) &_) &_& ((ptr&_&PtrBs&_&ToCell) &_) &_).
pose proof(launch_journal s z x log(Names Ycg x PX)Store Same)as Jn.
pose proof Rq as(hq&_&_&_&_&_&_&BsTx&TxF&FMsg&_).
pose proof(YhsS input ctxt s0 k lower D U P Rest)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(FromSc:Yj sc msg 16=panSem.Word src).
{ destruct Later as((hp&top&Hp&_&_&_&Low) &_).
pose proof(YlE _ _ _ Hp HeapSc)as E;subst hp.
unfold Yj in FromCell|-*;rewrite<-Low;[exact FromCell| |];rewrite Yq by lia;lia. }
pose proof(proj1(Sender sc Rc ltac:(lia))msg src Mc FromSc)as SrcAl.
pose proof Geo as(BL&LB&BA&AT&_).
assert(Js:Ybt s log).
{ destruct(Ybj _ _ _ _ Store)as(_&G).
unfold Ybt;rewrite<-(f_equal snd Same:globals z=globals s),<-G;exact(Names Ycg x PX). }
assert(Base:sourceBase<=w2n bs)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
pose proof(YjKe s bs pl rows n bo arr tx log buf msg fence first _ R ltac:(intros b len O;left;left;left;exact O)
Base BsKey ltac:(lia)Js Cold Owner Cache)as Bag.
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src ptr _ Bag BL ltac:(lia)R _ LinksS ltac:(lia)_ _ _ _ _).
- intros b len O;left;left;left;exact O.
- exact Jn.
- rewrite(Kept 16 ltac:(cbn;auto));exact FromCell.
- rewrite(Kept 32 ltac:(cbn;auto));exact ToCell.
- right;exact(YhtM s bs tx msg fence first src _ SrcAl SrcQ R).
- left;left;lia.
Qed.
End QdQk.

Module QPw.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaio QfI Qbg QaB QY QT QU Qu4 QQ QaWQ Qab Qac Qag Qaf QJ Qbo QN QdF Qa2b Qad Qbp Qam Qaip Qay Qae.

Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QagL QT QCB QU QbLn Q7e QaC QQb QaN QQ Qa8 Qab Qe6 QdW Qag Q45 Qaf Qao QJ Qbw Qaa QN QdF Qaz Qby Qam.

Import QbkI QagM QbLl Qair Qaiq Qbp Qad Qae QcR Qe8 QaU.
Import alignment.
Import QjP Qac QVt QcXB Q51 QQ2 Qdr QaI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qjl QbkG QbkH QDX Qbex QRD Qw3 QbYZ QCe Qb6 QZF Q7M QbkJ QKq QEl Qar QT QCB QU Qan Qaj Qu4 Qm5 QaC QgL QQ QbT Qa8 Qe8 QsN QnT Qab Qai Qaf QJ Qcd QoY QWg QcXC Qnx Qaa QN QdF QG QmE QcHw Qaz Qby Qad Qam QB9 QbLm Q1R Qck Qdv QaAA QcP QJb QJU QdW QcR Q3L Qd4P Quf QNa QjF QOo.
Open Scope N_scope.
Import QGf QZF QN8 Qlk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
 
Section Any.

Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=
DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y89(strlit "r"))
(Seq receiver_add(Seq(Ydct(strlit "r"))(Seq commit_receiver end_return)))).

Local Example receiver_callees:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yh guestFn_u256_add,fields)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma callee_no_point {F}(s:state 64 F)f args b ls rt u:code s=Yi ->in_list move_reach f=true ->QJ.entry_call s f args b ls rt ->
reached b(set_locals ls(dec_clock s))commit_receiver u ->False.
Proof.
intros C A En R;pose proof(Qax.Yeq _ _ receiver_point_table s f args b ls rt C En A)as X.
pose proof(Qax.YaT _ _ receiver_point_table b(set_locals ls(dec_clock s))commit_receiver u C X R)as Y;vm_compute in Y;discriminate Y.
Qed.
Lemma part_no_point {F}p(s:state 64 F)u:code s=Yi ->Qax.excludes_site receiver_point(in_list move_reach)p=true ->reached p s commit_receiver u ->False.
Proof. intros C X R;pose proof(Qax.YaT _ _ receiver_point_table p s commit_receiver u C X R)as Y;vm_compute in Y;discriminate Y. Qed.
Theorem receiver_ready_any {F}(s w:state 64 F)(R:state 64 F->Prop):
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
mapped s ->R s ->
(forall ls rt last v,
QJ.entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->
evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
reached receiver_balance_suffix s commit_receiver w ->R w.
Proof.
intros Same GetHeap Carry Map Ready Read Way.
unfold receiver_balance_suffix at 1 in Way.
destruct(step_call _ _ _ _ _ _ receiver_point commit_receiver w eq_refl eq_refl Way)as[(b&ls&rt&En&In)|(b&ls&shape&value&loaded&En&ReadRun&Shape&Ret&AtTail)].
{ exfalso;refine(callee_no_point _ _ _ _ _ _ _ _ _ En In);[exact(proj1 Map)|vm_compute;reflexivity]. }
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Map)En)as Id;change(b=getter)in Id;subst b.
assert(ToCopy:reached receiver_balance_suffix s _ _)by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
lazymatch type of ToCopy with reached _ _ _ ?pre=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ En ReadRun)).
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl AtTail)as[In|(copied&Copy&Later)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(proj1 Mb)|vm_compute;reflexivity]. }
destruct(Ydcw before copied(strlit "r")hp Mb
Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl Later)as[In|(sum&Add&Rest)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(YP _ _(proj1 Map)_ _ AtAdd)|vm_compute;reflexivity]. }
destruct(Yc1 copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)
as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YP _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Yta F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yy sum=Yy copied).
{ change(Yy(Yl sum)=Yy copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUM copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl Rest)as[In|(updated&Write&CommitTail)].
{ exfalso;refine(part_no_point _ _ _ _ _ In);[exact(YP _ _(proj1 Map)_ _(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add)))|vm_compute;reflexivity]. }
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yz)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydcy sum updated(strlit "r")hp word SumPtr Bound Width Room Write)
as(Globals&Older).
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
assert(HighFrame:forall a,2952790016<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydcu sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yz);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map ToCopy) (YQ _ _ _ _ Write(YQ _ _ _ _ Add(YQ _ _ _ _ Copy(path_mapped _ _ _ _ Map ToCopy))))Live Frame HighFrame);intros name Diff;rewrite Names,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(step_seq _ _ _ receiver_point commit_receiver w eq_refl eq_refl CommitTail)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&More)];[exact Updated|exfalso].
unfold commit_receiver in E;inversion E;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>refine(callee_no_point _ _ _ _ _ _ _ _ _ H More);[exact(YP _ _(proj1 Map)_ _ AtCommit)|vm_compute;reflexivity]end.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation getting:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Lemma receiver_point_shape p:receiver_point p=true ->p=commit_receiver.
Proof.
unfold receiver_point,move_commit;destruct p;try discriminate.
repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as[H C];apply andb_true_iff in H as[A B];apply bool_decide_spec in A,B,C;subst;reflexivity.
Qed.
Local Example receiver_getter_site:YN receiver_balance_suffix getting recipient_args.
Proof. split;reflexivity. Qed.
Lemma move_to_receiver {F}(en v:state 64 F):code en=Yi ->reached move en commit_receiver v ->
exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v.
Proof.
intros C R.
assert(Go:forall p s,reached move en p s ->reached p s commit_receiver v ->
(match p with
|Seq a b=>Qax.excludes_site receiver_point(in_list move_reach)a=true/\(forall m,reached move en b m ->reached b m commit_receiver v ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v)
|DecCall _ _ f _ b=>in_list move_reach f=true/\(forall m,reached move en b m ->reached b m commit_receiver v ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v)
|_=>False end) ->exists s,reached move en receiver_balance_suffix s/\reached receiver_balance_suffix s commit_receiver v).
{ intros p s At Later Shape;pose proof(YP _ _ C _ _ At)as Cs;destruct p;try contradiction Shape;destruct Shape as[Ok Next].
- destruct(step_seq _ _ _ receiver_point commit_receiver v eq_refl eq_refl Later)as[In|(m&Run&In)].
+exfalso;exact(part_no_point _ _ _ Cs Ok In).
+exact(Next m(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Run))In).
- destruct(step_call _ _ _ _ _ _ receiver_point commit_receiver v eq_refl eq_refl Later)as[(bb&lsb&rtb&En&In)|(bb&lsb&rtb&valb&mb&En&Run&Sh&Rt&In)].
+exfalso;exact(callee_no_point _ _ _ _ _ _ _ Cs Ok En In).
+exact(Next _(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run Sh Rt))In). }
refine(Go _ _(reached_root move en)R _);clear R;split;[vm_compute;reflexivity|intros s At R].
repeat(first[exists s;split;[exact At|exact R]|refine(Go _ _ At R _);split;[vm_compute;reflexivity|clear R At s;intros s At R]]).
Qed.
Theorem transfer_commits_any {F}(en:state 64 F)(R:state 64 F->Prop):
mapped en ->R en ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) ->
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) ->
(forall p args,YN p getting args ->YcE move en R p getting args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->
forall e,reached move en commit e ->R e.
Proof.
intros M Init Same Heap Carry Read Commit e At.
assert(Pre:forall site x,reached move en site x ->Ydcf site=true ->R x).
{ intros site x0 Vis Mk;refine(Ydcm en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YddG en pre R M Init Same Read At)as Before.
destruct(YddH en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YQ _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcF x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 QGf.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 QGf.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfuo u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdVk u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yz<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YQ _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcF x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 QGf.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 QGf.move_writer_decls))L)as ->.
exact(Commit _ y v(YbK _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
destruct(YtY[strlit "modify_state_commit"]commit_mark(in_list move_reach)move_through_table move en commit e(proj1 M)move_through At commit_marked)
as(f&c&v&args&b&ls&rt&Nm&Ac&Here&Enter&In).
unfold named in Nm;cbn[existsb]in Nm;apply orb_true_iff in Nm as[Nm|Nm];[|discriminate Nm];apply bool_decide_spec in Nm;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)Enter)as Id;change(b=commit)in Id;subst b.
pose proof(YjVL(set_locals ls(dec_clock v))e(YP _ _(proj1 M)_ _ Ac)In)as ->.
apply(Same v(set_locals ls(dec_clock v))eq_refl eq_refl eq_refl).
assert(NotOther:other_point c=false).
{ pose proof(Qax.YaT _ _ other_point_table move en c v(proj1 M)other_point_move Ac)as X;exact X. }
unfold other_point in NotOther.
assert(Inv:invokes(strlit "modify_state_commit")c=true)by(destruct c;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in NotOther;cbn[andb]in NotOther;apply Bool.negb_false_iff,orb_true_iff in NotOther as[P0|P0].
+exact(Pre _ _ Ac P0).
+pose proof(receiver_point_shape _ P0);subst c.
destruct(move_to_receiver en v(proj1 M)Ac)as(s&Found&Later).
refine(receiver_ready_any s v R _ Heap Carry(path_mapped _ _ _ _ M Found)(Pre _ _ Found eq_refl)_ Later).
*intros u w E;exact(Same u w(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
*intros ls0 rt0 out r0 Enter0 Body;exact(Read _ _ receiver_getter_site s _ ls0 rt0 _ out Found(Pre _ _ Found eq_refl)Enter0 Body Logic.I).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transfer_destroys_any input ctxt initial k ws item L en lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Step:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->
Ya9 start ws ->YtM log L item ->
w2n(YE bs)+64<=w2n log ->Step en ->R en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
late_run lower move en ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiF en bs tx msg fence first sender) ->
(YcL bs recipient \/YiF en bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
cheap_destroys move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Yb6 en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall e,reached move en commit e ->P e).
{
apply(transfer_commits_any en P M(conj(conj Initial(Yjj en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Yci en x y bs tx Snap(Y6d x y bs tx(f_equal fst Same)Domain Byte))].
apply(YiU4 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(YuP x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Yci en x y bs tx Snap
(YiTT x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yo in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)
Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Yr0 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yxt x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcF x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb6 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/YiF z bs tx msg fence first key)).
{ destruct(YQ9 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yqh en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yqh en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Yb6 z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YZ6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(YgUQ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhtG input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\YeS z bs key \/
Ye2 z tx 8 20 key/\Ye2 z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yd5 z bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q7M.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(YfZ z bs tx key Ix Look).
- right;exact(Ygu4 z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Yci en z y bs tx(YdZ en x z bs tx eq_refl Snap)
(Y7c input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first
D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(YiTc input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb
D(fun p u=>YiYA input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ym3 en u move(Yh guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/YiF u bs tx msg fence first key)).
{ destruct(YMQ en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yqh en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yqh en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:Yow tx key \/YiF u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgzI u last bs pl rows n bo arr tx log builder msg fence first rv key
(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)
as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Yk2 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiY9 bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Yci en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhb u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy move_reach)move en move_destroy_table move_destroy_root(proj1 M)_).
intros f c x args b ls rt N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b=commit)in Id;subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ Ac Here En)as Seen.
set(u:=set_locals ls(dec_clock x))in*.
destruct(All u Seen)as((Old&_) &Ready&Word).
pose proof(Ym3 en u move commit(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/YiF u bs tx msg fence first key)).
{ destruct(YMQ en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yqh en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yqh en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
destruct Old as(Rows&Placed&Cache).
destruct(Yk2 u ws bs item(proj1 Cache)Placed)as(Base&Span).
exact(commit_cheap_destroys start u bs pl rows n bo arr tx log buf address msg fence first lo L ws item kb key
Map(Yn _ _ _ _ _ _ Root Seen)Base Span Gap Order High After Ready K Rows Cache A Read).
Qed.
End Any.
End QPw.

Module QdQl.
Import Qln.
 
Import QLw QtT QzG QK0 QR9 QEp QDn QS9 Qgj QdA QuR Q1t QxU QYY QaA Qar Qaz QOB QTU Qyh Qe3 QiW Qau Qcf QZ QcR QRs Qrq Qqv QyC Qce Qam Qah Qao QAF QnK QeH QfH QnP QJ Qbw QbZ Qjs QvT Qf8 QP8 QqP QCu Qr0 QM4 QdC Qb7 QdD QSO QbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QY QT QbZ Qa3 Qks QU Qts Qau QbG Qbh QiC QaF Qaj QfH QQ QaL Qdk Qe3 Qv7 Qab Qai Qbn Qjs QBD Qg7 QFF QQJ Qeh QJ QaV Qac Qag QSa QzT QvV QI7 QcJ QiI QIp QnK QeH Qh4 Qcf Qfc Qaa QaR QMV QN QG QdQ Qad Qbp Qbi Qct QMv QMA QuL Qn7.
Import HostMemory.
Import QUd QVO QaU QdG QUa Qaq Qap.
Import alignment.

Import Q9M QZh QM4 Qae QaK Qiy Qak QaG QbI QaC Qr0 QHL Q1h QSt QZN Qts QgG QbmP QxJ QcyM QclS Qclm QWz Qcyp Qcln Qaf QkT QgI QRx QdW Qcyq QcyI Qclt Qcys QcGQ QgH Qer QdK Qik.

Import Qew QmU Qb8 QbnM Q53 Qcyt Qcyu Q6L QkC Qj1 QcPj QkK Qie QcVA QIR Q49 Qcu QmF QeC QLM QMP Qcy Qcm Qb2 Qba QlD Qm7 QeE Qan.


Import QnX QoF.


Import QYs QdV Qas QYt QcyO Qczc Qcyv QczS QcT8 QczX Qcu4 QPS Qcyr Qfk Qdn Qdi QaY Qa7 QXF QaV QTN QYW Q6R QT9 QnJ QfT Qkx QlU QbC QaM QRr.
Import ffi.
Import List.
Import QcHK QcI7 Qct Qar Qxk QcHU QaY QdH Qfk Qdn QdG Qac Qb7 Qa7 QqR QcHS QcHY QcHZ QcHa QcHb QcHd QeC Qj3 QOE QdX Qaq Qas QcHe QcHf QcHg QcHi QcHj QcHy Qbk6 QcHz QcI1 Qbi Qbh QPY QaU Q8M QgI Qbg QcD Qdk QdP Qbw QQv Qap Qd9 QaG QaK Qak QY QU Qce Qah Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK Qik QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag Qer QoF QnX QazL Qfa QCW QcI0 Qfc QgH Qcg QaE Qat QcZ QcI2 QcI3 QZr Qud QcI4 QcI5 QcI6 QcHc QHa QaW Qee QlF Qg6 Qad.
Import Parameters SourceSemantics.
Import Qcdc QeC Qjj QcI3 QcHz QAi QcHT QcHZ QcHU QcI7 QcI4 QcI5 QcDy QcHb QcI2 QcHN Q0n QcHO Qer QZr QwO QcFy QcdW QcdX QcdZ Qcde QlU QbRR QcI8 QEH QcHA QcH9 Qau QL9 QT9 Q6R QcoG Qd4w QPS QYW Qd2E Qd2V Qkx QQg QcPi QRv QCu QdC Qfn QaNZ Qg7 QcHK QcI6 QcHj Qd55 Qd58 Qd59 Qd5A QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK Qik QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import Qac QQx Q4y Qbh Qew Qcy QqR Qxv QjH QZb Q2z QZ QWM QNJ QNs QcR Qbw QbX Qaa Qtm Qqv QCk Qah Qce QJJ QaF Qa6 Qau Qda QmU QXw Qq0 QeC Qd5D Qde QcHj QdK Qik Qer QlU Qd55 Qd5A Qd5E Qd5H QxV QdD QIc QWh Qkx Qcf Qd5k Qd5l.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Import Qar QmE QcHj QdQk QdF Qk6 QmR Qu4 Qbp Qad QCe Qbh Qm5 Qac.
Lemma Ykyx(s en:state 64 HostMemory.HostMemory)msg:
globals en=globals s ->memaddrs en=memaddrs s ->be en=be s ->
(forall a,w2n a+8<=scratchStart ->memory en a=memory s a) ->
Ykyu s msg ->Ykyu en msg.
Proof.
intros G D B Keep(bs&pl&rows&n&bo&arr&tx&log&buf&fence&first&sender&recipient& (world&kb&X&Old) &BL&LT&
(R&Ix&Fl&Links) &J&From&To&SR&RR).
pose proof R as(hp&old&fresh&warm&Ptr&A&Limit&_&_&_&Mf&Fh&_).
assert(Frame:table_heap_frame s en hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite G|exact A|split;[apply N.le_refl|exact Limit]|now rewrite G|now rewrite G|exact D|exact B|].
intros q Low;apply Keep;change(w2n Yz)with scratchStart in Limit;lia. }
assert(Lift:forall key,YcL bs key \/YiF s bs tx msg fence first key ->
YcL bs key \/YiF en bs tx msg fence first key).
{ intros key[K|K];[now left|right;refine(Yqh s en _ _ _ _ _ _ _ K)].
intros XX H;exact(proj1(Yxt s en bs tx msg fence first hp hp Frame XX H)). }
exists bs,pl,rows,n,bo,arr,tx,log,buf,fence,first,sender,recipient.
split;[|split;[exact BL|split;[exact LT|]]].
{ exists world,kb,X;refine(proj1(YiTJ bs pl rows n bo arr tx log buf msg fence first world kb X s en Old _)).
intros stamp Seed;exact(Yyp stamp s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT(conj G(conj D(conj B Keep)))Seed). }
refine(conj(Yr0 s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp R Ix Fl Links Frame)
(conj _(conj _(conj _(conj(Lift _ SR)(Lift _ RR)))))).
- now rewrite G.
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact From|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- unfold Yj;rewrite(table_older_words _ _ _ _ Frame);[exact To|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.

Lemma Ykyy(start s z x p en:state 64 HostMemory.HostMemory)ev rec msg:
mapped start ->reached QG.entry_call start Yax p ->evaluate(preparation,p)=(None,s) ->
evaluate(Yrz,z)=(None,x) ->Yy z=Yy s ->(exists w,Ya z(strlit "snapshot")w) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypx x ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Ykyu s msg ->Ykyu en msg.
Proof.
intros M Rp Prep Store Same(w0&V)Ren Eq Root Floor Gap Rows.
destruct(evaluate_invariants _ _ _ _ Prep)as(Ds&_&Bs&_).
destruct(Ybj _ _ _ _ Store)as(_&G).
assert(CurZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-G;exact(proj1(proj2 Root))).
destruct(YbH z x _ _ _ _(Ydx z _ rec 24 CurZ) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
refine(Ykyx s en msg _ _ _ _ Rows).
- change(globals(Yl en)=globals s);rewrite Eq;exact(eq_trans G(f_equal snd Same)).
- now rewrite Ds,(Qbi.YbD _ _ _ _ Ren),(Qbi.YbD _ _ _ _ Rp).
- now rewrite Bs,(Qbh.reached_byte_order _ _ _ _ Ren),(Qbh.reached_byte_order _ _ _ _ Rp).
- intros a Bound;change(memory(Yl en)a=memory s a);rewrite Eq;change(memory x a=memory s a).
rewrite Keep;[now rewrite(f_equal fst Same:memory z=memory s)|].
intro E;subst a.
rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.

Theorem Ykyz input ctxt s0 k lower(x en:state 64 HostMemory.HostMemory)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Ynm start(lower+1) ->Yf4 start(lower+1) ->Yhu start(lower+1) ->
setter_tables_from start(lower+1+1) ->Yii start(lower+1) ->
lower+1+1<=clock x ->reached QG.entry_call start Ycg x ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypx x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
exists m,Yj en ev 112=Word m/\(Yj en m 136=Word(n2w 0) \/Ykyu en m).
Proof.
intros D start U P Systems Txs Res Setters Au Tx Rx Ren Eq Root Fr Floor Gap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(AllReady:forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower+1<=clock sys ->system_entry_ready start sys).
{ intros sys Rs Ts.
destruct(Yj1M input ctxt s0 k sys(lower+1)D U P Rs Ts)as(b&f&B&F&_&Ready& [E|Later]).
- subst f;exact Ready.
- exact(proj1(YjWv input ctxt s0 k lower D U P Systems Txs sys b f Rs Ts B F Later)). }
destruct(YjX9 input ctxt s0 k(lower+1)x D U P Rx ltac:(lia)AllReady)as(p&m&Cases).
assert(Mem:forall a,memory en a=memory x a)by(intros a;change(memory(Yl en)a=memory(Yl x)a);now rewrite Eq).
assert(Name:forall s o ls rt child t,
reached QG.entry_call start Yax p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->
reached QG.entry_call start root_open o ->Ya o(strlit "msg")m ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
(exists z,evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) ->Yj en ev 112=Word m).
{ intros s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open Snap.
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
assert(T:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(YhtK input ctxt s0 k o ls rt t child lower D U P Ro Ent Open T m Mo)as(_&_&Act&_).
assert(E:child=ev).
{ destruct Snap as(z&Store&Same&_);destruct(Ybj _ _ _ _ Store)as(_&G).
pose proof(YMw p s(YP _ _(proj1 M)_ _ Rp)Prep(strlit "ev")(or_introl eq_refl))as K.
assert(Px:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child)).
{ rewrite G,(f_equal snd Same:globals z=globals s),K,Ep;exact Act. }
pose proof(eq_trans(eq_sym Px)(proj1 Root))as E;now injection E. }
subst child.
pose proof(YjXA input ctxt s0 k(lower+1)x p s o ev t m ls rt rec D U P Setters Au ltac:(lia)Rp Prep Ts Ro Mo Ep Ent Open Snap Fr Gap(proj1(proj2 Root)))as Cell.
unfold Yj;rewrite Mem;exact Cell. }
assert(OpenCase:forall s o ls rt child t,
reached QG.entry_call start Yax p ->evaluate(preparation,p)=(None,s) ->clock x<=clock s ->
reached QG.entry_call start root_open o ->Ya o(strlit "msg")m ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfs ls rt ->
evaluate(Yfs,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->
(exists z,evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) ->
Ykyu s m ->Yj en ev 112=Word m/\(Yj en m 136=Word(n2w 0) \/Ykyu en m)).
{ intros s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open Snap Rows.
destruct Snap as(z&Store&Same&Sv).
pose proof(Ykyy(set_clock k s0)s z x p en ev rec m M Rp Prep Store Same Sv Ren Eq Root Floor Gap Rows)as Rows1.
split;[|right;exact Rows1].
exact(Name s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Sv)))). }
exists m;destruct Cases as[Created|[Called|(child&Act&Link&Flag)]].
- pose proof(Ykyv input ctxt s0 k lower x p m D U P Systems Txs Res Tx Created)as Rows.
destruct Created as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Ts&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&_).
exact(OpenCase s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Snap)))(Rows s Prep Ts)).
- pose proof(Ykyw input ctxt s0 k lower x p m D U P Systems Txs Res Tx Called)as Rows.
destruct Called as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Ts&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&_).
exact(OpenCase s o ls rt child t Rp Prep Ts Ro Mo Ep Ent Open(ex_intro _ z(conj Store(conj Same Snap)))(Rows s Prep Ts)).
-
assert(ev=child)by(pose proof(eq_trans(eq_sym(proj1 Root))Act)as E;now injection E);subst child.
unfold Yj;split;[rewrite Mem;exact Link|left;rewrite Mem;exact Flag].
Qed.
End QdQl.

Module QdQm.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu Qgu Qc0 QdG Qa2 QdG2 QJ Qao.
Lemma Ykz0 {F}(en u:state 64 F)ev msg site args:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->
Yj en ev 112=panSem.Word msg ->Yj en msg 136=panSem.Word(n2w 0) ->
lreach prologue en site u ->YN site(strlit "move_ether")args ->False.
Proof.
intros Active Dom Link Zero L H.
change(lreach(Seq panLang.Skip(Dec(strlit "msg")One(Yba(strlit "ev")112)(Seq YuK Ykh)))en site u)in L.
destruct(YKL _ _ _ _ _ _ _ L H eq_refl)as(t&Skip&R).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(lreach_dec _ _ _ _ _ _ _ _ _ R H)as(v&Read&_&Next).
rewrite(YWs _ _ _ Active Dom Link)in Read;injection Read as<-.
destruct(lreach_seq _ _ _ _ _ _ _ Next H)as[Prefix|(z&_&Bad)].
2:{ pose proof(Yk3A _ _ _ _ _ _ Bad H)as N;vm_compute in N;discriminate. }
destruct(lreach_first _ _ _ _ Prefix)as[(-> &_)|(q&s&Edge&Later)];[contradiction|].
set(st:=YCK en msg).
assert(Guard:forall w,eval st(Cmp NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(panLang.Const(n2w 0)))=Some(ValWord w) ->w=n2w 0).
{ intros w G.
change(match eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))with Some(Val(Word x))=>Some(ValWord(if word_cmp NotEqual x(n2w 0)then n2w 1 else n2w 0))|_=>None end=Some(ValWord w))in G.
cbn[eval]in G;rewrite(Ybd st(strlit "msg")msg(n2w 136)eq_refl)in G;cbn[ValWord mem_load mem_load_f is_wf_shape]in G.
destruct(classical_dec _)in G;[|discriminate].
unfold Yj in Zero;change(memory st(msg+n2w 136)%w=panSem.Word(n2w 0))in Zero;rewrite Zero in G;injection G as<-;reflexivity. }
cbv[YuK prologue Yh guestFn_frame_prologue body]in Edge.
inversion Edge;subst.
match goal with D:eval _ _=Some(ValWord ?w) |- _=>pose proof(Guard w D)as Eq;subst w end.
pose proof(Yk3A _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
End QdQm.
