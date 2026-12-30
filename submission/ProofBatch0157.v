From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0004 ProofBatch0010 ProofBatch0154 ProofBatch0014 ProofBatch0017 ProofBatch0025 ProofBatch0156 ProofBatch0003 ProofBatch0002 ProofBatch0005 ProofBatch0042 ProofBatch0001 ProofBatch0007 ProofBatch0035 ProofBatch0040 ProofBatch0155 ProofBatch0120 ProofBatch0119 ProofBatch0013 ProofBatch0018 ProofBatch0012 ProofBatch0021 ProofBatch0028 ProofBatch0009 ProofBatch0029 ProofBatch0023 ProofBatch0032 ProofBatch0052 ProofBatch0076 ProofBatch0024 ProofBatch0127 ProofBatch0128 ProofBatch0126 ProofBatch0102 ProofBatch0085 ProofBatch0097 ProofBatch0099 ProofBatch0093 ProofBatch0096 ProofBatch0100 ProofBatch0095 ProofBatch0080 ProofBatch0103 ProofBatch0094 ProofBatch0054 ProofBatch0089 ProofBatch0121 ProofBatch0034 ProofBatch0062 ProofBatch0045 ProofBatch0039 ProofBatch0065 ProofBatch0125 ProofBatch0092 ProofBatch0047 ProofBatch0046 ProofBatch0056 ProofBatch0044 ProofBatch0049 ProofBatch0073 ProofBatch0061 ProofBatch0147 ProofBatch0051 ProofBatch0011 ProofBatch0055 ProofBatch0060 ProofBatch0098 ProofBatch0077 ProofBatch0036 ProofBatch0026 ProofBatch0053 ProofBatch0069 ProofBatch0070 ProofBatch0075 ProofBatch0068 ProofBatch0090 ProofBatch0067 ProofBatch0078 ProofBatch0020 ProofBatch0091 ProofBatch0137 ProofBatch0057 ProofBatch0059 ProofBatch0152 ProofBatch0153 ProofBatch0139 ProofBatch0129 ProofBatch0074 ProofBatch0037 ProofBatch0071 ProofBatch0038 ProofBatch0151 ProofBatch0019 ProofBatch0082 ProofBatch0041 ProofBatch0043 ProofBatch0087 ProofBatch0148 ProofBatch0063 ProofBatch0064 ProofBatch0031 ProofBatch0083 ProofBatch0008 ProofBatch0118 ProofBatch0084 ProofBatch0022 ProofBatch0072 ProofBatch0117 ProofBatch0106 ProofBatch0081 ProofBatch0116 ProofBatch0111 ProofBatch0113 ProofBatch0050 ProofBatch0058 ProofBatch0066 ProofBatch0030 ProofBatch0033 ProofBatch0138 ProofBatch0146 ProofBatch0088 ProofBatch0135 ProofBatch0136 ProofBatch0142 ProofBatch0134 ProofBatch0144 ProofBatch0104 ProofBatch0124 ProofBatch0105 ProofBatch0114 ProofBatch0145 ProofBatch0115 ProofBatch0101 ProofBatch0130 ProofBatch0086 ProofBatch0150 ProofBatch0149 ProofBatch0131 ProofBatch0133 ProofBatch0123 ProofBatch0132 ProofBatch0110 ProofBatch0140 ProofBatch0112 ProofBatch0141.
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
Module QdMS.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QdMR QdMP.
Lemma Yku0(a:word 64)b:
(w2n a+wrap*b)/wrap=b.
Proof. rewrite N.mul_comm,N.div_add by(unfold wrap;discriminate).
rewrite N.div_small by apply Ymh. reflexivity. Qed.
Lemma Yku1(a:word 64)b i:limb(w2n a+wrap*b) (2+i)=limb b i.
Proof. unfold limb. rewrite N.pow_add_r,<-N.Div0.div_div.
change(radix32^2)with wrap;rewrite Yku0;reflexivity. Qed.
Lemma pair_low(a:word 64)b:limb(w2n a+wrap*b)0=w2n a mod radix32.
Proof.
unfold limb;rewrite N.pow_0_r,N.div_1_r.
change wrap with(radix32*radix32);rewrite<-N.mul_assoc,(N.mul_comm radix32(radix32*b)),N.Div0.mod_add;reflexivity.
Qed.
Lemma pair_high(a:word 64)b:limb(w2n a+wrap*b)1=w2n a/radix32.
Proof.
unfold limb;rewrite N.pow_1_r. change wrap with(radix32*radix32).
rewrite<-N.mul_assoc,(N.mul_comm radix32(radix32*b)),N.div_add by discriminate.
rewrite(N.mul_comm radix32 b),N.Div0.mod_add,N.mod_small by apply YkQR. reflexivity.
Qed.
Definition Yku2(vs:list(panSem.v 64)) (w:world) (_:panSem.v 64) (w':world):Prop:=forall p a b c d,vs=[ValWord p;Y6c a b c d] ->wg w'=wg w/\ YMy w' p(YxN a b c d)0 8/\
forall x,(forall i,i<8 ->cell p i<>x) ->YgZ w' x=YgZ w x.
Theorem Yku3 F:@spec_ok F(strlit "u256_to_digits") (tracked YkQT 200 Yku2).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQE eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|x[|? ?]]];try discriminate Sh;try contradiction Few;clear Sh.
cbn[YkQT four]in Few.
destruct x as[?|[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]]|? ?];try contradiction Few;clear Few.
unfold guestFn_u256_to_digits;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|].
repeat match goal with H:ordinaryDomain _|- _=>clear H end.
repeat match goal with H:wordLang.word_sh ast.Lsr _ _=Some _|- _=>apply YkQQ in H end.
intros p' a' b' c' d' E;unfold Y6c in E;injection E as<- <- <- <- <-;split;[reflexivity|].
match goal with|-context[YMy ?W p]=>match W with context[stored(stored(stored(stored(stored(stored(stored(stored w p ?c0)_ ?c1)_ ?c2)_ ?c3)_ ?c4)_ ?c5)_ ?c6)_ ?c7]=>pose proof(YkQO w p c0 c1 c2 c3 c4 c5 c6 c7)as At end end.
cbv zeta in At;destruct At as(A0&A1&A2&A3&A4&A5&A6&A7).
split.
- intros j _ Hj;assert(j=0\/j=1\/j=2\/j=3\/j=4\/j=5\/j=6\/j=7)as[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]by lia.
all:rewrite ?A0,?A1,?A2,?A3,?A4,?A5,?A6,?A7,?YkQP.
all:unfold YxN;change 18446744073709551616 with wrap.
all:try match goal with H:w2n ?x=_|-w2n ?x=_=>rewrite H end.
all:repeat match goal with|- _=limb(w2n ?x+wrap*?y) ?i=>let j:=eval compute in(i-2)in change(limb(w2n x+wrap*y)i)with(limb(w2n x+wrap*y) (2+j));rewrite(Yku1 x y j)end.
all:try rewrite pair_low;try rewrite pair_high;try reflexivity.
+unfold limb;rewrite N.pow_0_r,N.div_1_r;reflexivity.
+unfold limb;rewrite N.pow_1_r,N.mod_small by apply YkQR;reflexivity.
- intros x Sep.
assert(S:p<>x/\ (p+n2w 8)%w<>x/\ (p+n2w 16)%w<>x/\ (p+n2w 24)%w<>x/\ (p+n2w 32)%w<>x/\ (p+n2w 40)%w<>x/\ (p+n2w 48)%w<>x/\ (p+n2w 56)%w<>x).
{ repeat split;[specialize(Sep 0 eq_refl)|specialize(Sep 1 eq_refl)|specialize(Sep 2 eq_refl)|specialize(Sep 3 eq_refl)|specialize(Sep 4 eq_refl)|specialize(Sep 5 eq_refl)|specialize(Sep 6 eq_refl)|specialize(Sep 7 eq_refl)];unfold cell in Sep;rewrite word_mul_n2w in Sep;cbn[N.mul Pos.mul]in Sep;try rewrite(proj1 WORD_ADD_0)in Sep;exact Sep. }
destruct S as(S0&S1&S2&S3&S4&S5&S6&S7).
unfold YgZ,stored;cbn[wm];repeat(destruct(decide _);[contradiction|]);reflexivity.
Qed.
End QdMS.
Module QdMT.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QdMR.
Definition Yku4(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world):Prop:=match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>w'=w/\exists r,v=ValWord(n2w r) /\r<=w2n n/\(forall j,r<=j ->j<w2n n ->Yjl w p j=n2w 0) /\(0<r ->Yjl w p(r-1)<>n2w 0)|_=>False end.
Theorem Yku5 F:@spec_ok F(strlit "digits_len") (tracked word_pair 1000 Yku4).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQD eq_refl).
intros vs w kx kr Sh(Few&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;unfold word_pair in Few.
unfold guestFn_digits_len;open_step.
rewrite<-(n2w_w2n n)in*;rewrite small_word in*by apply Ymh;set(m:=w2n n)in*;clearbody m;clear n.
assert(Vm:w2n(n2w m:word 64)=m)by(apply small_word;unfold wrap;lia);cbn[Yku4]in Hr;rewrite Vm in Hr.
apply(Yfm(count_state p w m)).
{ exists m;split;[lia|split;[reflexivity|split;[reflexivity|split;[lia|unfold after;lia]]]]. }
intros l u a(i&Le& -> & -> &Zero&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQI by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
+apply Hr;[unfold after in*;lia|split;[reflexivity|exists i;split;[reflexivity|split;[exact Le|split;[exact Zero|intros _;apply Yvx in H1;cbn[word_cmp]in H1;exact(YkQL _ H1)]]]]].
+exists(i-1);split;[lia|split;[reflexivity|split;[reflexivity|split;[|unfold after in*;lia]]]].
intros j A B;destruct(N.eq_dec j(i-1))as[->|];[|apply Zero;lia].
match goal with H1:(if word_cmp NotEqual _ _ then _ else _)=_|- _=>apply YAJ in H1;exact(YkQM _ H1)end.
- assert(i=0)as ->by(destruct(N.eq_dec i 0)as[|D];[assumption|exfalso;apply YAJ in G;cbn[word_cmp]in G;rewrite Yq6 in G;apply N.ltb_ge in G;rewrite small_word in G by(unfold wrap;lia);change(w2n(n2w 0:word 64))with 0 in G;lia]).
walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after in*;lia|split;[reflexivity|exists 0;split;[reflexivity|split;[lia|split;[exact Zero|lia]]]]].
Qed.
Lemma Yku6 a m r:a<radix32^m ->r<=m ->
(forall j,r<=j ->j<m ->limb a j=0) ->a<radix32^r.
Proof.
revert r;induction m using N.peano_ind;intros r A R Z.
- assert(r=0)by lia;subst;exact A.
- destruct(N.eq_dec r(N.succ m))as[->|D];[exact A|].
apply IHm;[|lia|intros;apply Z;lia].
specialize(Z m ltac:(lia)ltac:(lia));unfold limb in Z.
rewrite N.mod_small in Z by(apply N.div_lt_upper_bound;[apply N.pow_nonzero;discriminate|rewrite N.pow_succ_r',N.mul_comm in A;exact A]).
pose proof(N.div_mod a(radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
pose proof(N.mod_lt a(radix32^m) (N.pow_nonzero radix32 m ltac:(discriminate))).
rewrite Z,N.mul_0_r in*;lia.
Qed.
Lemma Yku7 w p a m r:a<radix32^m ->YMy w p a 0 m ->r<=m ->
(forall j,r<=j ->j<m ->Yjl w p j=n2w 0) ->
(0<r ->Yjl w p(r-1)<>n2w 0) ->a<radix32^r/\ (0<r ->radix32^(r-1)<=a).
Proof.
intros A D R Z T;split.
- eapply Yku6;[exact A|exact R|]. intros j L U.
rewrite<-(D j ltac:(lia)U),Z by assumption;reflexivity.
- intro P;destruct(N.le_gt_cases(radix32^(r-1))a)as[L|L];[exact L|].
exfalso;apply T;[exact P|]. apply word_eq_w2n;rewrite D by lia.
unfold limb;rewrite N.div_small by lia;reflexivity.
Qed.
Lemma Yku8 w p d r:0<d ->d<2^34 ->YMy w p d 0 8 ->r<=8 ->
(forall j,r<=j ->j<8 ->Yjl w p j=n2w 0) ->
(0<r ->Yjl w p(r-1)<>n2w 0) ->
(r=1/\ d<radix32) \/ (r=2/\ radix32<=d/\ 1<=limb d 1<=3).
Proof.
intros P B D R Z T.
destruct(Yku7 w p d 8 r ltac:(change(d<2^256);lia)D R Z T)as[U L].
assert(0<r)by(destruct(N.eq_dec r 0)as[->|];[change(d<1)in U;lia|lia]).
specialize(L H).
assert(r<=2).
{ destruct(N.le_gt_cases r 2);[assumption|].
assert(radix32^2<=radix32^(r-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
change(2^64<=radix32^(r-1))in H1;lia. }
destruct(N.eq_dec r 1)as[->|];[left;split;[reflexivity|exact U]|].
assert(r=2)by lia;subst r;right;split;[reflexivity|].
change(radix32<=d)in L;split;[exact L|].
unfold limb;rewrite N.pow_1_r.
assert(d/radix32<4)by(apply N.div_lt_upper_bound;[discriminate|exact B]).
rewrite N.mod_small by(unfold radix32 in*;lia).
split;[apply N.div_le_lower_bound;[discriminate|rewrite N.mul_1_r;exact L]|lia].
Qed.
End QdMT.
Module QdMU.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QdMR.
Definition area(base:word 64) (off:N):=(base+n2w off)%w.
Lemma Yku9 base x y i j:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->cell(area base x)i<>cell(area base y)j.
Proof.
intros A B H E. unfold cell,area in E.
rewrite !word_mul_n2w,<-!WORD_ADD_ASSOC,!word_add_n2w in E.
apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E.
rewrite !small_word in E by(unfold wrap;lia);lia.
Qed.
Lemma YkuA w p i c q j:cell p i<>cell q j ->Yjl(stored w(cell p i)c)q j=Yjl w q j.
Proof.
unfold Yjl,YgZ,stored,cell;cbn[wm]. intro D;destruct(decide _);[contradiction|reflexivity].
Qed.
Definition YkuB base w a d:=wg w(strlit "u256_ws")=Some(ValWord base) /\
YMy w(area base 424)a 0 8/\ YMy w(area base 560)d 0 8.
Definition cleared base w a d m:=YkuB base w a d/\ YMy w(area base 216)0 0 m.
Lemma YkuC base w a d i:i<16 ->cleared base w a d i ->cleared base(stored w(cell(area base 216)i) (n2w 0))a d(i+1).
Proof.
intros I((G&U&V)&Q);split.
- split;[exact G|];split;intros j L B;rewrite YkuA by(apply Yku9;lia);auto.
- intros j L B;unfold cell;rewrite YkQN by lia.
destruct(N.eqb_spec i j);[|apply Q;lia].
unfold limb;rewrite N.Div0.div_0_l;reflexivity.
Qed.
Lemma YkuD base w a d i:i<8 ->cleared base w a d 16 ->cleared base(stored w(cell(area base 352)i) (n2w 0))a d 16.
Proof.
intros I((G&U&V)&Q);split;[split;[exact G|split]|];intros j L B;rewrite YkuA by(apply Yku9;lia);auto.
Qed.
Definition YkuE base m n:=[ValWord(area base 216);ValWord(area base 352);ValWord(area base 424);ValWord(n2w m);ValWord(area base 560);ValWord(n2w n)].
Definition YkuF a d n(vs:list(panSem.v 64))w:=exists base m,vs=YkuE base m n/\ cleared base w a d 16/\
m<=8/\ n<=m/\ a<radix32^m/\ 0<d/\ d<2^34/\
((n=1/\ d<radix32) \/ (n=2/\ radix32<=d/\ 1<=limb d 1<=3)).
Lemma YkuG a d vs w:YkuF a d 1 vs w ->Yktw a d vs w.
Proof.
intros(base&m&->&((G&U&V)&Q)&M&L&A&D&B&[(E&S)|(E&_) ]);[|discriminate].
exists(area base 216),(area base 352),(area base 424),m,(area base 560).
split;[reflexivity|]. split;[exact M|]. split;[exact A|]. split;[exact D|]. split;[exact S|].
split.
- specialize(V 0 ltac:(lia)eq_refl);unfold Yjl,limb in V.
rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0),N.pow_0_r,N.div_1_r,N.mod_small in V by exact S;exact V.
- split;[intros j J K;apply U;lia|]. split;[intros j J K;apply Q;lia|].
split;[intros i j I J;apply Yku9;lia|].
intros i I;pose proof(Yku9 base 352 216 0 i ltac:(lia)ltac:(lia)ltac:(lia))as X.
unfold cell in X;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in X;exact X.
Qed.
Import QPJ.
Definition ws_any a d(vs:list(panSem.v 64))w:=exists n,YkuF a d n vs w.
Theorem ws_cases F a d:
@spec_ok F(strlit "divmnu") (tracked(YkuF a d 2)YTS(Yktx a d)) ->
@spec_ok F(strlit "divmnu") (tracked(ws_any a d)YTS(Yktx a d)).
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh((n&X)&Hx&Hr).
assert(n=1 \/n=2)by(destruct X as(?&?&?&?&?&?&?&?&?&[(?&_)|(?&_)]);auto).
destruct H as[->| ->].
- exact(single_spec F a d ps body sh Decl s w vs kx kr M W L Sh(conj(YkuG _ _ _ _ X) (conj Hx Hr))).
- exact(Two ps body sh Decl s w vs kx kr M W L Sh(conj X(conj Hx Hr))).
Qed.
End QdMU.
Module QdMV.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdIq QdMR QdMP QdMS QdMT QdMU Qa1T Q2d.
Definition keep_read:=tracked(fun _ _=>True)100(fun _ w _ w'=>w'=w).
Lemma keep_read_ok F:@spec_ok F(strlit "digits_to_u256")keep_read.
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQb eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|reflexivity].
Qed.
Definition exact_calls a d:specs:=[(strlit "u256_to_digits",tracked YkQT 200 Yku2);
(strlit "digits_len",tracked word_pair 1000 Yku4);
(strlit "divmnu",tracked(ws_any a d)YTS(Yktx a d));
(strlit "digits_to_u256",keep_read)].
Definition two_case F a d:=@spec_ok F(strlit "divmnu") (tracked(YkuF a d 2)YTS(Yktx a d)).
Lemma exact_calls_ok F a d:two_case F a d -> @specs_ok F(exact_calls a d).
Proof.
intro T;apply specs_cons;[apply Yku3|apply specs_cons;[apply Yku5|apply specs_cons;[apply ws_cases;exact T|apply specs_cons;[apply keep_read_ok|apply specs_nil]]]].
Qed.
Definition exact_args base a d(vs:list(panSem.v 64))w:=vs=[ValWord(area base 424);ValWord(n2w 8);word256(n2w d)] /\
wg w(strlit "u256_ws")=Some(ValWord base) /\ YMy w(area base 424)a 0 8/\
a<2^256/\ 0<d/\ d<2^34/\ d<=a.
Definition exact_result base a d(_:list(panSem.v 64)) (w:world) (_:panSem.v 64)w':=wg w' (strlit "u256_ws")=Some(ValWord base) /\ YMy w' (area base 216) (a/d)0 8.
Definition clear_state E base a d n target(l:env) (w:world) (k:N):Prop:=exists i,i<=n/\ l=upd(strlit "i") (ValWord(n2w i))E/\ k+60*(n-i)<=target/\
cleared base w a d(if n=?16 then i else 16).
Lemma digits_spec F base a d:two_case F a d ->
@spec_ok F(strlit "digits_divmod") (tracked(exact_args base a d)YkQj(exact_result base a d)).
Proof.
intro T;apply(body_ok F(exact_calls a d)40 _ _ _ _ _(exact_calls_ok F a d T)YkQa eq_refl).
intros vs w kx kr Sh((->&Glob&Read&A&D&B&AD)&Hx&Hr);clear Sh.
unfold guestFn_digits_divmod,exact_calls,keep_read;cbn[Yi body].
lwalk;fin2 Hx.
1,2:vm_compute;discriminate.
rewrite Glob in H,H0,H1;injection H as<-;injection H0 as<-;injection H1 as<-.
destruct(H3(area base 560) (n2w d) (n2w 0) (n2w 0) (n2w 0)eq_refl)as(GG&VV&Frame).
assert(E:YxN(n2w d) (n2w 0) (n2w 0) (n2w 0)=d).
{ unfold YxN;rewrite small_word by(unfold wrap;lia);rewrite N.add_0_r;reflexivity. }
rewrite E in VV.
assert(UU:YMy w' (area base 424)a 0 8).
{ intros j L U. unfold Yjl. rewrite Frame;[apply Read;lia|intros i I;apply Yku9;lia]. }
match goal with X:Yku4 _ w' _ ?u,Y:Yku4 _ ?u _ _|- _=>destruct Y as(->&m&Em&M&Zm&Tm);destruct X as(->&n&En&N&Zn&Tn);injection Em as ->;injection En as ->end.
change(w2n(n2w 8:word 64))with 8 in*.
destruct(Yku7 _ _ a 8 m A UU M Zm Tm)as(Ma&_).
destruct(Yku7 _ _ d 8 n ltac:(change(d<2^256);lia)VV N Zn Tn)as(_&Nd).
pose proof(Yku8 _ _ d n D B VV N Zn Tn)as Cases.
assert(NM:n<=m).
{ destruct(N.le_gt_cases n m);[assumption|].
assert(radix32^m<=radix32^(n-1))by(apply N.pow_le_mono_r;[discriminate|lia]).
specialize(Nd ltac:(lia));lia. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Yfm(clear_state l base a d 16 5000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[split;[rewrite GG;exact Glob|auto]|intros j L U;change(j<0)in U;lia]. }
intros l u e(i&Li&->&Pay&Cl);enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply YkuC;assumption]]]. }
apply YAJ in G;cbn[word_cmp]in G;rewrite Yq6 in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap;lia). assert(i=16)by lia;subst i.
clear G;lwalk;fin2 Hx.
{ match goal with L:(if word_cmp Lower _ _ then _ else _)<>n2w 0|- _=>apply more_up in L;unfold wrap;lia end. }
match goal with|- goes _ _(While _ _) ?l _ ?x _ _ _ _=>apply(Yfm(clear_state l base a d 8 8000))end.
{ exists 0;split;[lia|split;[reflexivity|split;[unfold after in*;lia|exact Cl]]]. }
intros l' u' e' (j&Lj&->&Pay'&Cl');enter2 Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin2 Hx.
exists(j+1);split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after in*;lia|apply YkuD;assumption]]]. }
clear G;lwalk;fin2 Hx.
{ exists n,(base),m. split;[reflexivity|]. split;[exact Cl'|]. auto 8. }
apply Hr;[unfold after,YkQj,YTS,round_price in*;lia|].
subst w'1.
match goal with Y:Yktx _ _ _ _ _ _|- _=>destruct Y as(Keep&q&tail&Eq&Ans);injection Eq as<- _ end.
split;[rewrite Keep;exact(proj1(proj1 Cl'))|exact Ans].
Qed.
End QdMV.
Module QdMW.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdIq QdMP Qa1T Q2d.
Definition YkuH a b c d x(vs:list(panSem.v 64)) (_:world) :=vs=[Y6c a b c d;word256 x].
Definition YkuI a b c d(x:word 64) (_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=w'=w/\ ((v=ValWord(n2w 1) /\ YxN a b c d<w2n x) \/
(v=ValWord(n2w 0) /\ w2n x<=YxN a b c d)).
Lemma YkuJ a b c d(x:word 64):
(b<>n2w 0 \/c<>n2w 0 \/d<>n2w 0) ->w2n x<=YxN a b c d.
Proof.
intros H. pose proof(Ymh x)as L. unfold wrap in L.
assert(P:forall z:word 64,z<>n2w 0 ->0<w2n z).
{ intros z Z;destruct(N.eq_dec(w2n z)0)as[E|];[exfalso;apply Z;rewrite<- (n2w_w2n z),E;reflexivity|lia]. }
unfold YxN;destruct H as[N|[N|N]];apply P in N;lia.
Qed.
Lemma YkuK F a b c d x:@spec_ok F(strlit "u256_lt")
(tracked(YkuH a b c d x)100(YkuI a b c d x)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil YkQc eq_refl).
intros vs w kx kr Sh(->&Hx&Hr);clear Sh.
unfold guestFn_u256_lt,Y6c,word256,zw;cbn[Yi body];lwalk;try(apply Hx;unfold after;lia).
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:repeat match goal with|E:(if word_cmp NotEqual ?t _ then _ else _)<>_|- _=>apply Yvx in E;apply YkQL in E|E:(if word_cmp NotEqual ?t _ then _ else _)=_|- _=>apply YAJ in E;apply YkQM in E;subst t|E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Yvx in E;cbn[word_cmp]in E;rewrite Yq6 in E;apply N.ltb_lt in E|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YAJ in E;cbn[word_cmp]in E;rewrite Yq6 in E;apply N.ltb_ge in E
end.
all:try solve[match goal with E:w2n ?y<w2n _|- _=>change(w2n y<0)in E;lia end].
all:try solve[right;split;[reflexivity|apply YkuJ;auto]].
all:change(YxN a(n2w 0) (n2w 0) (n2w 0))with(w2n a+0);rewrite N.add_0_r;first[left;split;[reflexivity|assumption]|right;split;[reflexivity|assumption]].
Qed.
End QdMW.
Module QdMX.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdIq QdMR QdMP Qa0h.
Lemma YkuL(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(word_or x(word_or(word_lsl y 32) (n2w 0)))=w2n x+w2n y*radix32.
Proof.
intros A B. rewrite<- (n2w_w2n y)at 1;rewrite word_lsl_n2w. change(dimindex 64-1)with 63.
cbn[N.ltb N.compare Pos.compare Pos.compare_cont].
unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,n2w_w2n. change(2^32)with radix32.
rewrite(small_word(w2n y*radix32))by(unfold wrap,radix32 in*;lia).
unfold radix32;rewrite pack_lanes by exact A. rewrite small_word by(unfold wrap,radix32 in*;lia).
reflexivity.
Qed.
Lemma YkuM a i:a/radix32^i=limb a i+radix32*(a/radix32^(i+1)).
Proof.
unfold limb;rewrite N.pow_add_r,N.pow_1_r,<-N.Div0.div_div.
rewrite N.add_comm. apply N.div_mod;discriminate.
Qed.
Lemma YkuN a:a<2^256 ->a=(limb a 0+limb a 1*radix32)+wrap*((limb a 2+limb a 3*radix32)+wrap*((limb a 4+limb a 5*radix32)+wrap*(limb a 6+limb a 7*radix32))).
Proof.
intros B. pose proof(YkuM a 0)as E.
rewrite N.pow_0_r,N.div_1_r in E.
do 7(cbn[N.add Pos.add Pos.succ Pos.add_carry]in E;rewrite(YkuM a _)in E).
cbn[N.add Pos.add Pos.succ Pos.add_carry]in E.
rewrite N.div_small in E by exact B. unfold wrap,radix32 in*;lia.
Qed.
Definition read_args a(vs:list(panSem.v 64))w:=exists p,vs=[ValWord p] /\ YMy w p a 0 8/\ a<2^256.
Definition read_result a(_:list(panSem.v 64)) (w:world) (v:panSem.v 64)w' :=w'=w/\ exists b c d e,v=Y6c b c d e/\ YxN b c d e=a.
Lemma YkuO a w p i:YMy w p a 0 8 ->i+1<8 ->w2n(word_or(Yjl w p i) (word_or(word_lsl(Yjl w p(i+1))32) (n2w 0)))=limb a i+limb a(i+1)*radix32.
Proof.
intros D U. rewrite YkuL;rewrite !D by lia;try apply Yktt;reflexivity.
Qed.
Lemma YkuP F a:@spec_ok F(strlit "digits_to_u256") (tracked(read_args a)100(read_result a)).
Proof.
apply(body_ok F[]30 _ _ _ _ _ specs_nil YkQb eq_refl).
intros vs w kx kr Sh((p&->&D&B)&Hx&Hr);clear Sh.
unfold guestFn_digits_to_u256;open_step;fwalk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|].
unfold read_result;split;[reflexivity|]. do 4 eexists;split;[reflexivity|].
repeat match goal with H:wordLang.word_sh ast.Lsl _ _=Some ?y|- _=>apply YkQJ in H;[subst y|reflexivity]end.
pose proof(YkuO a w p 0 D eq_refl)as L0.
pose proof(YkuO a w p 2 D eq_refl)as L2.
pose proof(YkuO a w p 4 D eq_refl)as L4.
pose proof(YkuO a w p 6 D eq_refl)as L6.
unfold Yjl in L0,L2,L4,L6.
rewrite !word_mul_n2w in L0,L2,L4,L6.
cbn[N.add Pos.add Pos.succ Pos.add_carry N.mul Pos.mul]in L0,L2,L4,L6.
rewrite(proj1 WORD_ADD_0)in L0.
change(w2n(n2w 32:word 64))with 32.
unfold YxN;rewrite L0,L2,L4,L6;symmetry;exact(YkuN a B).
Qed.
End QdMX.
Module QdMY.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QdMK Qa0h.
Lemma joined_value(lo r u v:word 64)i:i<64 ->w2n r<2^63 ->wordLang.word_sh ast.Lsl r(w2n(n2w 1:word 64))=Some u ->wordLang.word_sh ast.Lsr lo(w2n(n2w i:word 64))=Some v ->w2n(word_or u(word_or(word_and v(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0))) =2*w2n r+(w2n lo/2^i mod 2).
Proof.
intros I R S T. change(Some(word_lsl r 1)=Some u)in S. injection S as<-.
rewrite small_word in T by(unfold wrap;lia). unfold wordLang.word_sh in T.
replace(dimindex 64<=?i)with false in T by(symmetry;apply N.leb_gt;change(i<64);lia).
rewrite Bool.andb_false_r in T. change(Some(word_lsr lo i)=Some v)in T. injection T as<-.
replace(word_and(n2w 1) (word_1comp(n2w 0:word 64)))with(n2w 1:word 64)by(vm_compute;reflexivity).
assert(A:w2n lo/2^i<wrap).
{ eapply N.le_lt_trans;[apply N.Div0.div_le_upper_bound|exact(Ymh lo)].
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
Lemma q_push i q t:0<i ->i<=64 ->q*2^i<2^64 ->wordLang.word_sh ast.Lsl(n2w 1:word 64) (w2n(n2w(i-1):word 64))=Some t ->word_or(n2w(q*2^i)) (word_or t(n2w 0))=n2w((2*q+1)*2^(i-1)).
Proof.
intros I J L S. rewrite small_word in S by(unfold wrap;lia).
apply YkQJ in S;[subst t|lia]. rewrite word_lsl_n2w.
change(dimindex 64-1)with 63. destruct(N.ltb_spec 63(i-1));[lia|].
assert(A:2^(i-1)<2^i)by(apply N.pow_lt_mono_r;lia).
assert(B:2^i<=2^64)by(apply N.pow_le_mono_r;lia).
rewrite N.mul_1_l. unfold word_or. change(w2n(n2w 0:word 64))with 0.
rewrite N.lor_0_r,!small_word by(unfold wrap in*;lia).
rewrite n2w_w2n,small_word by(unfold wrap in*;lia). rewrite N.lor_comm. rewrite(pack_lanes _ q _ A).
replace(q*2^i)with(q*(2*2^(i-1)))by(rewrite<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity).
f_equal;ring.
Qed.
Definition YkuQ(vs:list(panSem.v 64)) (_:world) :=exists x d,vs=[ValWord x;ValWord d] /\ 0<w2n d/\ w2n d<=2^63.
Definition YkuR(vs:list(panSem.v 64)) (w:world) (v:panSem.v 64) (w':world) :=exists x d q r,vs=[ValWord x;ValWord d] /\ v=panSem.RStruct[ValWord q;ValWord r] /\
w'=w/\ YWt(w2n x) (w2n d)1(w2n q) (w2n r).
Definition YkuS(x d:word 64) (w:world) (l:env) (u:world) (a:N):Prop:=exists i q r,i<=64/\ YWt(w2n x) (w2n d) (2^i)q(w2n r) /\ q*2^i<2^64/\
l=[(strlit "i",ValWord(n2w i));(strlit "r",ValWord r);(strlit "q",ValWord(n2w(q*2^i)));(strlit "a",ValWord x);(strlit "b",ValWord d)] /\u=w/\ a+100*i<=6500.
Theorem YkuT F:@spec_ok F(strlit "udivmod") (tracked YkuQ 7000 YkuR).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil QdIq.YkQd eq_refl).
intros vs w kx kr Sh((lo&d&->&H&D)&Hx&Hr). clear Sh.
unfold guestFn_udivmod;open_step;walk;try(apply Hx;unfold after in*;lia).
{ apply Yvx in H0. cbn[word_cmp]in H0. apply bool_decide_spec in H0. subst d. change(0<0)in H. lia. }
{ match goal with X:context[word_cmp Lower _ _] |- _=>apply Yvx in X;cbn[word_cmp]in X;rewrite Yq6 in X;apply N.ltb_lt in X end.
apply Hr;[unfold after;lia|]. exists lo,d,(n2w 0),lo. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. apply YktK;[assumption|apply N.div_1_r]. }
apply(Yfm(YkuS lo d w)).
{ exists 64,0,(n2w 0). split;[lia|]. split.
- apply YktK;[exact H|]. apply N.div_small. exact(Ymh lo).
- split;[lia|]. split;[reflexivity|]. split;[reflexivity|unfold after;lia]. }
intros l u a(i&q&r&Le&P&Low&->&->&Pay);reduce;split;[apply Hx;unfold after in*;lia|split;intro G].
- assert(Pos:0<i)by(destruct(N.eq_dec i 0)as[->|];[exfalso;apply G;reflexivity|lia]).
rewrite YkQI by(unfold wrap;lia).
walk;try(apply Hx;unfold after in*;lia).
all:match goal with X:context[word_cmp NotLower _ _] |- _=>rename X into Cond end.
all:assert(I:i-1<64)by lia;pose proof(joined_value lo r w0 w1(i-1)I ltac:(pose proof(proj1 P);lia)Sh Sh0)as J;remember(word_or w0(word_or(word_and w1(word_and(n2w 1) (word_1comp(n2w 0)))) (n2w 0)))as t;assert(Pow:2^i=2^(i-1)*2)by(rewrite N.mul_comm,<-N.pow_succ_r';replace(N.succ(i-1))with i by lia;reflexivity);pose proof P as P';rewrite Pow in P';pose proof(division_bit _ _ _ _ _ _(N.pow_nonzero 2(i-1)ltac:(lia))P' (eq_refl: (w2n lo/2^(i-1))mod 2=(w2n lo/2^(i-1))mod 2))as V;cbv zeta in V;rewrite<- J in V.
+apply Yvx in Cond. cbn[word_cmp]in Cond. rewrite Yq6 in Cond.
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
+apply YAJ in Cond. cbn[word_cmp]in Cond. rewrite Yq6 in Cond.
apply Bool.negb_false_iff,N.ltb_lt in Cond.
rewrite(proj2(N.leb_gt _ _)Cond)in V.
exists(i-1),(2*q),t. split;[lia|]. split;[exact V|].
replace(2*q*2^(i-1))with(q*2^i)by(rewrite Pow;ring).
split;[exact Low|]. split;[reflexivity|]. split;[reflexivity|unfold after in*;lia].
- apply YAJ in G. rewrite QdLQ.small_less in G by lia.
apply N.ltb_ge in G. assert(i=0)by lia. subst i.
split;[apply Hx;unfold after in*;lia|]. apply Hr;[unfold after in*;lia|].
exists lo,d,(n2w(q*2^0)),r. split;[reflexivity|]. split;[reflexivity|].
split;[reflexivity|]. rewrite small_word by(unfold wrap in*;lia).
rewrite N.pow_0_r,N.mul_1_r. exact P.
Qed.
End QdMY.
Module QdMZ.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QPJ QNL Qa1T Qfv Q2d QdMP.
Lemma YkuU(a b:word 64):word_or a b=n2w 0<->a=n2w 0/\ b=n2w 0.
Proof.
split;[|intros[-> ->];reflexivity].
intro E;apply(f_equal w2n)in E;unfold word_or in E;change(w2n(n2w 0:word 64))with 0 in E.
rewrite small_word in E by(apply(Yb4L _ _ 64 eq_refl);[exact(w2n_lt a)|exact(w2n_lt b)]).
apply N.lor_eq_0_iff in E as[A B];split;[rewrite<- (n2w_w2n a),A|rewrite<- (n2w_w2n b),B];reflexivity.
Qed.
Lemma YkuV(a b c d:word 64):word_or a(word_or b(word_or c(word_or d(n2w 0))))=n2w 0<->YxN a b c d=0.
Proof.
rewrite !YkuU. unfold YxN.
split;[intros(->&->&->&->&_);reflexivity|].
intro H;repeat split;apply word_eq_w2n;change(w2n(n2w 0:word 64))with 0;lia.
Qed.
Definition YkuW(vs:list(panSem.v 64)) (_:world)v(_:world) :=forall x,vs=[ValWord x] ->v=word256 x.
Definition YkuX:=tracked(fun _ _=>True)100 YkuW.
Lemma from_spec F:@spec_ok F(strlit "u256_from_word")YkuX.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YaJb eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[[x]|?|? ?] [|? ?]];try discriminate Sh.
unfold guestFn_u256_from_word;open_step;walk;try(apply Hx;unfold after in*;lia).
apply Hr;[unfold after;lia|intros y E;injection E as<-;reflexivity].
Qed.
Definition YkuY(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=forall a b c d,vs=[Y6c a b c d] ->exists z,v=ValWord z/\ (z=n2w 0<->YxN a b c d<>0).
Definition YkuZ:=tracked(fun _ _=>True)100 YkuY.
Lemma Ykua F:@spec_ok F(strlit "u256_is_zero")YkuZ.
Proof.
apply(body_ok F[]5 _ _ _ _ _ specs_nil YaJc eq_refl).
intros vs w kx kr Sh(_&Hx&Hr).
destruct vs as[|[|xs|] [|? ?]];try discriminate Sh.
destruct xs as[|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|[[d]|?|? ?] [|? ?]]]]];try discriminate Sh.
unfold guestFn_u256_is_zero;open_step;lwalk;try(apply Hx;unfold after in*;lia).
assert(O:wordLang.word_op Or[a;b;c;d]=Some(word_or a(word_or b(word_or c(word_or d(n2w 0))))))by reflexivity.
rewrite O;lwalk;try(apply Hx;unfold after in*;lia).
all:apply Hr;[unfold after;lia|intros x y u v E;unfold Y6c in E;injection E as<- <- <- <-;eexists;split;[reflexivity|]].
all:rewrite<-YkuV;cbn[word_cmp]in H.
all:destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z|assert(NZ:word_or a(word_or b(word_or c(word_or d(n2w 0))))<>n2w 0)by(intro Y;match type of Z with ?b=false=>assert(b=true)by(apply bool_decide_spec;exact Y)end;congruence)].
all:assert(Nz:(n2w 1:word 64)<>n2w 0)by(intro Y;apply(f_equal w2n)in Y;discriminate);intuition congruence.
Qed.
End QdMZ.
Module QdMa.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdIq QdMR QdMP QdMS QdMX QdMU QdMV QdMW QdMY QdMK Qa1T Q2d QdMZ.
Definition flex_digits a d:spec:=fun vs w kx kr=>exists base,tracked(exact_args base a d)YkQj(exact_result base a d)vs w kx kr.
Definition both_calls a b c d x:specs:=[
(strlit "u256_lt",tracked(YkuH a b c d x)100(YkuI a b c d x));
(strlit "udivmod",tracked YkuQ 7000 YkuR);
(strlit "u256_to_digits",tracked YkQT 200 Yku2);
(strlit "digits_divmod",flex_digits(YxN a b c d) (w2n x));
(strlit "digits_to_u256",tracked(read_args(YxN a b c d/w2n x))100(read_result(YxN a b c d/w2n x)))].
Lemma both_calls_ok F a b c d x:two_case F(YxN a b c d) (w2n x) ->
@specs_ok F(both_calls a b c d x).
Proof.
intro T;apply specs_cons;[apply YkuK|apply specs_cons;[apply YkuT|apply specs_cons;[apply Yku3|apply specs_cons;[|apply specs_cons;[apply YkuP|apply specs_nil]]]]].
intros ps body sh Decl s w vs kx kr M W L Sh(base&H).
exact(digits_spec F base _ _ T ps body sh Decl s w vs kx kr M W L Sh H).
Qed.
Definition result_pair n(_:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world):=exists a b c d r s t u,v=panSem.RStruct[ValWord a;ValWord b;ValWord c;ValWord d;r;s;t;u] /\ YxN a b c d=n.
Ltac together:=repeat first[match goal with H:(if word_cmp Equal(n2w _) (n2w 1)then _ else _)=_|- _=>discriminate H|H:(if word_cmp Equal(n2w 0) (n2w 1)then _ else _)<>_|- _=>exfalso;apply H;reflexivity end|exact I|progress intros|fields|open_tracked|one_step|wide|match goal with|- _/\ _=>split end].
Lemma both_value F a b c d x:0<w2n x ->w2n x<2^34 ->two_case F(YxN a b c d) (w2n x) ->
@spec_ok F(strlit "u256_divmod") (tracked(YkuH a b c d x)YkQn(result_pair(YxN a b c d/w2n x))).
Proof.
intros P B T;apply(body_ok F(both_calls a b c d x)40 _ _ _ _ _(both_calls_ok F a b c d x T)YkQe eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold YkuH in E;subst vs;clear Sh.
unfold guestFn_u256_divmod,both_calls,Y6c,word256,zw;cbn[Yi body];together;fin3 Hx.
{ apply Yvx in H;cbn[word_cmp]in H;apply bool_decide_spec in H.
apply YkuU in H as[X _];subst x;change(0<0)in P;lia. }
{ reflexivity. }
match goal with Y:YkuI _ _ _ _ _ _ _ _ _|- _=>destruct Y as(->&[(->&L)|(->&L)])end.
- unfold ValWord;together;fin3 Hx.
apply Hr;[unfold after,YkQn,YkQj,YTS,round_price in*;lia|].
do 8 eexists;split;[reflexivity|rewrite N.div_small by exact L;reflexivity].
- unfold ValWord;together;fin3 Hx.
+exists a,x;split;[reflexivity|split;[exact P|lia]].
+match goal with Y:YkuR _ _ _ _|- _=>destruct Y as(aa&xx&q&r&Eq&->&_&QR);injection Eq as<- <- end.
match goal with E:(if word_cmp Equal(word_or _ _)_ then _ else _)<>_|- _=>apply Yvx in E;cbn[word_cmp]in E;apply bool_decide_spec in E;rewrite !YkuU in E;destruct E as(->&->&->&_)end.
together;apply Hr;[unfold after,YkQn,YkQj,YTS,round_price in*;lia|].
do 8 eexists;split;[reflexivity|].
change(w2n q+0=(w2n a+0)/w2n x). rewrite !N.add_0_r;symmetry;exact(proj1(YktM _ _ _ _ QR)).
+destruct v as[[base]|?|? ?];cbv beta iota;together;fin3 Hx.
destruct(H6(area base 424)a b c d eq_refl)as(GG&DD&_).
assert(Lim:YxN a b c d<2^256).
{ clear;pose proof(Ymh a);pose proof(Ymh b);pose proof(Ymh c);pose proof(Ymh d);unfold YxN,wrap in*;lia. }
exists base;split.
{ split;[rewrite n2w_w2n;reflexivity|]. split;[rewrite GG;exact H4|auto 6]. }
split;[intros;fin3 Hx|]. intros r u cost C(GU&Q);together;fin3 Hx.
match goal with Y:wg u _=Some ?z|- _=>is_var z;rewrite GU in Y;injection Y as<- end. unfold ValWord;cbv beta iota.
together;fin3 Hx.
{ exists(area base 216);split;[reflexivity|split;[exact Q|]].
eapply N.le_lt_trans;[|exact Lim];apply N.div_le_upper_bound;[lia|].
clear -P;generalize(YxN a b c d);intros y;nia. }
destruct H9 as(_&e&f&g&h&->&Ans).
destruct(quad_words r(eq_sym H7))as(r1&r2&r3&r4&->).
unfold Y6c;cbv beta iota;together;fin3 Hx.
apply Hr;[unfold after,YkQn,YkQj,YTS,round_price in*;lia|].
do 8 eexists;split;[reflexivity|exact Ans].
Qed.
End QdMa.
Module QdMb.
Import NArith Lia.
Local Open Scope N_scope.
 
Definition Ykub(n d i a:N) :=1<=i/\ i<=1284/\ a<2^256/\
(a=0 \/ (0<d/\
((514*d<=n/\ i<=256/\ 2^(i-1) <=a) \/
(n<514*d/\ a*2^(i-1028) <2^256)))).
Lemma Ykuc n d a:a<2^256 -> (d=0 ->a=0) ->Ykub n d 1 a.
Proof.
intros A Z. unfold Ykub. split;[lia|]. split;[lia|]. split;[exact A|].
destruct(N.eq_dec a 0);[now left|]. right. split;[lia|].
destruct(N.le_gt_cases(514*d)n).
- left. change(514*d<=n/\ 1<=256/\ 1<=a). lia.
- right. change(n<514*d/\ a*1<2^256). lia.
Qed.
Lemma Ykud n d i a:Ykub n d i a ->a<>0 ->i<=1283/\ 0<d.
Proof.
intros(_&I&_&[Z|[D[[_[J _]]|[_ A]]]])H;try lia.
assert(i<>1284);[intro E;subst i;change(a*2^256<2^256)in A;lia|lia].
Qed.
Lemma Ykue n d i a b:Ykub n d i a ->a<>0 ->b<2^256 ->b= (a*n)/(i*d) ->Ykub n d(i+1)b.
Proof.
intros W H B E. destruct(Ykud _ _ _ _ W H)as[I D].
destruct W as(Lo&_&_&[Z|[_[[L[J G]]|[L G]]]]);[contradiction| |].
- assert(Q:2*a<=b).
{ rewrite E. apply N.div_le_lower_bound;[nia|].
assert(T:2*(i*d)<=n)by nia. pose proof(N.mul_le_mono_l _ _ a T). nia. }
assert(P:2^((i+1)-1)<=b).
{ replace(i+1-1)with(N.succ(i-1))by lia.
rewrite N.pow_succ_r';lia. }
assert(i<>256).
{ intro T;subst i. change(2^256<=b)in P. lia. }
unfold Ykub. split;[lia|]. split;[lia|]. split;[exact B|].
right. split;[exact D|]. left. repeat split;lia.
- unfold Ykub. split;[lia|]. split;[lia|]. split;[exact B|].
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
End QdMb.
Module QdMc.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdIq QdJ3 Qa1T Qfv Q2d QdMP QdMO QdMb.
Definition Ykuf(f:mlstring) :=match YamP f with Some n=>n|None=>0 end.
Lemma priced_return F f ps body sh(G:list(panSem.v 64)->Prop) (P:list(panSem.v 64)->panSem.v 64->Prop) :YlN f ps body sh ->YamP f=Some(Ykuf f) ->
(forall(s t:state 64 F)vs v,code s=Yh ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->G vs ->evaluate(body,s)=(Some(panSem.Return v),t) ->P vs v) ->
@spec_ok F f(tracked(fun vs _=>G vs) (Ykuf f) (fun vs _ v _=>P vs v)).
Proof.
intros D C R ps' body' sh' D' s w vs kx kr M W L Sh(A&Hx&Hr)r t k E Nt K.
unfold YlN in D;rewrite D in D';injection D' as<- <- <-.
pose proof(@YamQ F _ _ _ _ _ D C s r t k M E Nt K)as Le.
destruct r as[[]|];try exact(Hx k Le).
exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YJf|].
apply Hr;[exact Le|eapply R;[exact(proj1 M)|exact L|exact Sh|exact A|exact E]].
Qed.
Definition Ykug(vs:list(panSem.v 64)) :=exists a b,vs=[word256 a;word256 b] /\ w2n a*w2n b<2^64.
Definition Ykuh(vs:list(panSem.v 64))v:=forall a b,vs=[word256 a;word256 b] ->v=word256(n2w(w2n a*w2n b)).
Definition Ykui(vs:list(panSem.v 64)) :=exists a b c d w,vs=[Y6c a b c d;word256 w].
Definition Ykuj(vs:list(panSem.v 64))v:=forall a b c d w,vs=[Y6c a b c d;word256 w] ->Yktj v(YxN a b c d*w2n w).
Definition Ykuk f G P:=tracked(fun vs _=>G vs) (Ykuf f) (fun vs _ v _=>P vs v).
Local Transparent Yh guestAst.
Lemma full_decl:YlN(strlit "u256_mul_full")YaJd(Yi guestFn_u256_mul_full) (Comb[One;One;One;One;One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Example mul_costs:Ykuf(strlit "u256_mul")<=100000/\ Ykuf(strlit "u256_mul_full")<=100000.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque Yh guestAst.
Lemma Ykul F:@spec_ok F(strlit "u256_mul") (Ykuk(strlit "u256_mul")Ykug Ykuh).
Proof.
refine(priced_return F _ _ _ _ _ _ YaJe _ _);[vm_compute;reflexivity|].
intros s t vs v C L _(a&b&->&B)E x y Eq. unfold word256 in Eq. injection Eq as<- <-.
eapply Ykth;[exact C| | |exact E|exact B];rewrite L;reflexivity.
Qed.
Lemma Ykum F:@spec_ok F(strlit "u256_mul_full") (Ykuk(strlit "u256_mul_full")Ykui Ykuj).
Proof.
refine(priced_return F _ _ _ _ _ _ full_decl _ _);[vm_compute;reflexivity|].
intros s t vs v C L _ _ E a b c d w ->. eapply Yktn;[exact C| | |exact E];rewrite L;reflexivity.
Qed.
End QdMc.
Module QdMd.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdIq QdJ3 Qa1T Qfv Q2d QdMP QdMO QdMb QdMc QdMZ QlJ.
Definition small_quotient(vs:list(panSem.v 64)) (_:world) (v:panSem.v 64) (_:world) :=forall a b c d x,vs=[Y6c a b c d;word256 x] ->0<w2n x ->w2n x<2^34 ->exists e f g h,v=Y6c e f g h/\ YxN e f g h=YxN a b c d/w2n x.
Definition div_op:=tracked(fun _ _=>True)YkQo small_quotient.
Definition trap_op:=Ykuk(strlit "trap_with") (fun _=>True) (fun _ _=>False).
Definition taylor_ops:specs:=[
(strlit "u256_from_word",YkuX);
(strlit "u256_is_zero",YkuZ);
(strlit "u256_mul",Ykuk(strlit "u256_mul")Ykug Ykuh);
(strlit "u256_mul_full",Ykuk(strlit "u256_mul_full")Ykui Ykuj);
(strlit "u256_div",div_op);
(strlit "u256_add",Ygf 100000);
(strlit "trap_with",trap_op)].
Local Transparent Yh guestAst.
Lemma add_decl:YlN(strlit "u256_add")YaJd(Yi guestFn_u256_add) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Lemma taylor_ops_ok F:@spec_ok F(strlit "u256_div")div_op -> @specs_ok F taylor_ops.
Proof.
intros D.
apply specs_cons;[apply from_spec|].
apply specs_cons;[apply Ykua|].
apply specs_cons;[apply Ykul|].
apply specs_cons;[apply Ykum|].
apply specs_cons;[exact D|].
apply specs_cons;[eapply(fixed_low F _ 100000 _ _ _ _ add_decl);[vm_compute;reflexivity|vm_compute;discriminate]|].
apply specs_cons;[|apply specs_nil].
refine(priced_return F _ _ _ _ _ _ YNe _ _);[vm_compute;reflexivity|].
intros s t vs v C L S A E. exact(YPg _ _ _ E).
Qed.
Example trap_price:Ykuf(strlit "trap_with")<=100000.
Proof. vm_compute;discriminate. Qed.
End QdMd.
Module QdMe.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdIq QdJ3 Qa1T Qfv Q2d QdMP QdMO QdMb QdMc QdMZ QdMd.
Definition blob_inputs(vs:list(panSem.v 64)) (_:world) :=exists n,vs=[ValWord(n2w 1);n;ValWord(n2w 11684671)].
Definition blob_op:=tracked blob_inputs 6000000000000000(fun _ _ _ _=>True).
Local Transparent Yh guestAst.
Lemma exp_decl:YlN(strlit "taylor_exponential") [(strlit "factor",One);(strlit "numerator",One);(strlit "denominator",One)] (Yi guestFn_taylor_exponential) (Comb[One;One;One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh guestAst.
Local Opaque Ykuf YkQo.
Ltac pay_series:=unfold after in*;try rewrite quotient_work_value in*;repeat match goal with H: ?X|- _=>lazymatch X with N.le _ _=>fail|N.lt _ _=>fail|_=>clear H end end;lia.
Local Abbreviation den:= (n2w 11684671:word 64).
Lemma quad_limit a b c d:YxN a b c d<2^256.
Proof.
pose proof(Ymh a);pose proof(Ymh b);pose proof(Ymh c);pose proof(Ymh d).
unfold YxN,wrap in*;lia.
Qed.
Lemma limb_factor i:1<=i ->i<=1283 ->0<i*11684671/\ i*11684671<2^34/\ w2n(n2w i:word 64)*w2n den=i*11684671.
Proof.
intros L H;rewrite small_word by(unfold wrap;lia);change(w2n den)with 11684671;lia.
Qed.
Definition series(n:word 64) (l:env) (_:world) (k:N):Prop:=exists i out a b c d z,l=[(strlit "nz",ValWord z);(strlit "zero",zero256);(strlit "i",ValWord(n2w i));(strlit "out",out);
(strlit "acc",Y6c a b c d);(strlit "num",word256 n);(strlit "den",word256 den);
(strlit "factor",ValWord(n2w 1));(strlit "numerator",ValWord n);(strlit "denominator",ValWord den)] /\
(z=n2w 0<->YxN a b c d<>0) /\
Ykub(w2n n)11684671 i(YxN a b c d) /\ k+4500000000000*(1284-i)<=5900000000000000.
Ltac from_eq:=match goal with H:YkuW[Val(Word ?x)]_ ?v _|-_=>is_var v;specialize(H x eq_refl);subst v end.
Ltac assumption_false:=match goal with H:False|-_=>destruct H end.
Ltac twalk:=repeat first[assumption_false|exact I|from_eq|progress intros|fields|open_tracked|one_step|match goal with|- _/\ _=>split end].
Lemma blob_spec F:@spec_ok F(strlit "u256_div")div_op ->@spec_ok F(strlit "taylor_exponential")blob_op.
Proof.
intros D.
apply(body_ok F taylor_ops 60 _ _ _ _ _(taylor_ops_ok F D)exp_decl eq_refl).
intros vs w kx kr Sh((n&->)&Hx&Hr);destruct n as[[n]|?|? ?];try discriminate Sh;clear Sh.
destruct mul_costs as[MC FC].
unfold guestFn_taylor_exponential,taylor_ops,YkuX,YkuZ,Ykuk,trap_op,div_op,Ykuk;open_step;twalk;try(apply Hx;pay_series).
{ exists(n2w 1),den;split;reflexivity. }
match goal with H:Ykuh _ ?v|- _=>specialize(H(n2w 1)den eq_refl);subst v end.
match goal with H:YkuY _ _ ?v _|- _=>destruct(H den(n2w 0) (n2w 0) (n2w 0)eq_refl)as(z&->&Nz)end.
apply(Yfm(series n)).
{ exists 1,zero256,den,(n2w 0),(n2w 0),(n2w 0),z. split;[reflexivity|split;[exact Nz|split]].
- apply Ykuc;[reflexivity|discriminate].
- unfold after;lia. }
clear -Hx Hr MC FC.
intros l u k(i&out&a&b&c&d&z&->&Nz&W&Pay).
pose proof(proj1 W)as Lo. pose proof(proj1(proj2 W))as Hi.
reduce;split;[apply Hx;unfold after;lia|split;intro G].
2:{ twalk;rewrite ?quotient_work_value in*;try(apply Hx;pay_series);try(apply Hr;[pay_series|exact I]). }
twalk;try(apply Hx;pay_series).
{ exists a,b,c,d,n;reflexivity. }
assert(A:YxN a b c d<>0).
{ apply Nz;cbn[word_cmp]in G;destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;exact E|contradiction]. }
pose proof(proj1(Ykud _ _ _ _ W A))as Step.
match goal with H:Ykuj _ ?p|- _=>destruct(H a b c d n eq_refl)as(aa&bb&cc&dd&ee&ff&gg&hh&->&P)end.
pose proof trap_price as TC.
twalk.
assert(O:wordLang.word_op Or[ee;ff;gg;hh]=Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0))))))by reflexivity.
change(wordLang.word_op Or[ee;ff;gg;hh])with(Some(word_or ee(word_or ff(word_or gg(word_or hh(n2w 0)))))). cbv iota beta. twalk. all:try(apply Hx;pay_series).
{ clear -Lo Step. exists(n2w i),den;split;[reflexivity|].
destruct(limb_factor i Lo Step)as(_&L&V). rewrite V. clear -L. exact(N.lt_trans _(2^34) (2^64)L eq_refl). }
assert(High:YxN ee ff gg hh=0).
{ apply YkuV. cbn[word_cmp]in H4. destruct(bool_decide _)eqn:E.
- apply bool_decide_spec in E;exact E.
- apply(f_equal w2n)in H4;discriminate. }
destruct(limb_factor i Lo Step)as(Pos&Lim&V).
match goal with H:Ykuh _ ?x|- _=>specialize(H(n2w i)den eq_refl);rewrite V in H;subst x end.
assert(Di:w2n(n2w(i*11684671):word 64)=i*11684671)by(clear -Lim;apply small_word;unfold wrap;lia).
match goal with H:small_quotient _ _ ?q _|- _=>destruct(H aa bb cc dd(n2w(i*11684671))eq_refl ltac:(rewrite Di;exact Pos)ltac:(rewrite Di;exact Lim))as(j&l&m&o&->&Q)end.
match goal with H:YkuY _ _ ?x _|- _=>destruct(H j l m o eq_refl)as(nz&->&Z)end.
exists(i+1),v,j,l,m,o,nz. split;[rewrite word_add_n2w;reflexivity|split;[exact Z|split]].
- eapply Ykue;[exact W|exact A|apply quad_limit|].
rewrite Di in Q. rewrite Q,<-P. rewrite High,N.mul_0_r,N.add_0_r;reflexivity.
- match goal with B3:k3<=_,B4:k4<=_,B5:k5<=_|- _=>clear -Pay H H1 H5 MC FC Step B3 B4 B5 end.
unfold after in*;rewrite quotient_work_value in*;lia.
Qed.
Theorem blob_price F:@spec_ok F(strlit "u256_div")div_op ->
@Yci F YI(Yi guestFn_calculate_blob_gas_price)6000000000000100.
Proof.
intros D.
refine(YsU F[(strlit "taylor_exponential",blob_op)]10 _[strlit "excess_blob_gas"]_ _ _).
{ apply specs_cons;[apply blob_spec;exact D|apply specs_nil]. }
intros vs w L. destruct vs as[|x[|? ?]];try discriminate L.
unfold guestFn_calculate_blob_gas_price,blob_op;cbn[Yi body];twalk;unfold after in*;try lia.
exists x;reflexivity.
Qed.
End QdMe.
Module QdMf.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdIq QdMP QdMV QdMW QdMa Qa1T Qfv Q2d QdMd QdMe.
Definition needed_two F:=forall a d,a<2^256 ->0<d ->d<2^34 ->two_case F a d.
Lemma exact_quotient F a b c d x:0<w2n x ->w2n x<2^34 ->needed_two F ->
@spec_ok F(strlit "u256_div") (tracked(YkuH a b c d x)YkQo small_quotient).
Proof.
intros P B Two.
apply(body_ok F[(strlit "u256_divmod",tracked(YkuH a b c d x)YkQn(result_pair(YxN a b c d/w2n x)))]20 _ _ _ _ _(specs_cons _ _ _(both_value F a b c d x P B(Two _ _(quad_limit a b c d)P B))specs_nil)YaJf eq_refl).
intros vs w kx kr Sh(E&Hx&Hr);unfold YkuH in E;subst vs;clear Sh.
unfold guestFn_u256_div,YaJd;cbn[Yi body];together;try(apply Hx;unfold after,YkQo in*;lia).
all:try reflexivity.
match goal with Y:result_pair _ _ _ _ _|- _=>destruct Y as(aa&bb&cc&dd&r&s&t&u&->&A)end.
cbv beta iota;together;try(apply Hx;unfold after,YkQo in*;lia).
apply Hr;[unfold after,YkQo in*;lia|].
intros i j k' l y Y _ _;unfold Y6c,word256 in Y;injection Y as<- <- <- <- <-.
exists aa,bb,cc,dd;split;[reflexivity|exact A].
Qed.
Theorem quotient_case F:needed_two F ->@spec_ok F(strlit "u256_div")div_op.
Proof.
intros Two ps body sh Decl s w vs kx kr M W L Sh(_&Hx&Hr).
destruct(classical_dec(exists a b c d x,vs=[Y6c a b c d;word256 x] /\ 0<w2n x/\ w2n x<2^34))as[(a&b&c&d&x&E&P&B)|Neg].
- exact(exact_quotient F a b c d x P B Two ps body sh Decl s w vs kx kr M W L Sh(conj E(conj Hx Hr))).
- apply(YxX F _ _ _ _ _ YaJf(YkQp F)ps body sh Decl s w vs kx kr M W L Sh).
split;[exact Hx|]. intros v w' k Le _. apply Hr;[exact Le|].
intros a b c d x E P B;exfalso;apply Neg;exists a,b,c,d,x;auto.
Qed.
Theorem blob_from_two F:needed_two F ->
@Yci F YI(Yi guestFn_calculate_blob_gas_price)6000000000000100.
Proof. intro T. apply blob_price,quotient_case;exact T. Qed.
End QdMf.
Module QdMg.
Import Base Classical.
Import QdMR Qa0h.
Open Scope N_scope.
Lemma Ykun a b s:s<>0 ->b<>0 ->a*s/(b*s)=a/b.
Proof. intros. apply N.Div0.div_mul_cancel_r;assumption. Qed.
Lemma Ykuo a i s:s<=32 ->limb(a*2^s) (i+1) =
(limb a(i+1)*2^s+limb a i/2^(32-s))mod radix32.
Proof.
intros S.
assert(B:radix32=2^(32-s)*2^s).
{ rewrite<-N.pow_add_r. replace(32-s+s)with 32 by lia. reflexivity. }
unfold limb. rewrite N.pow_add_r,N.pow_1_r.
replace(a*2^s/(radix32^i*radix32))with(a/radix32^i/2^(32-s)).
2:{ rewrite N.Div0.div_div. rewrite B at 3. rewrite N.mul_assoc.
symmetry. apply Ykun;[apply N.pow_nonzero;lia|apply N.neq_mul_0;split;apply N.pow_nonzero;discriminate]. }
rewrite<-N.Div0.div_div.
set(x:=a/radix32^i).
replace(x/2^(32-s))with(x mod radix32/2^(32-s)+x/radix32*2^s).
2:{ pose proof(N.div_mod x radix32 ltac:(discriminate))as E.
rewrite B in E at 1.
replace(2^(32-s)*2^s*(x/radix32)+x mod radix32)with(x mod radix32+x/radix32*2^s*2^(32-s))in E by ring.
rewrite E at 3. rewrite N.div_add by(apply N.pow_nonzero;lia). reflexivity. }
rewrite N.add_comm. rewrite<-N.Div0.add_mod_idemp_l.
rewrite<- (N.Div0.add_mod_idemp_l(x/radix32 mod radix32*2^s)). rewrite N.Div0.mul_mod_idemp_l. reflexivity.
Qed.
Lemma Ykup a s:limb(a*2^s)0=(limb a 0*2^s)mod radix32.
Proof. unfold limb. rewrite N.pow_0_r,!N.div_1_r,N.Div0.mul_mod_idemp_l. reflexivity. Qed.
Lemma Ykuq a i s:s<=32 ->N.land(N.lor(limb a(i+1)*2^s) (limb a i/2^(32-s))) (N.ones 32) =limb(a*2^s) (i+1).
Proof.
intros S. rewrite Ykuo by exact S. rewrite N.land_ones,N.lor_comm,pack_lanes.
- rewrite N.add_comm. reflexivity.
- apply N.Div0.div_lt_upper_bound.
rewrite<-N.pow_add_r. replace(32-s+s)with 32 by lia. apply Yktt.
Qed.
End QdMg.
Module QdMh.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ.
 
Definition Ykur(n s:N) :Prop:=n<4/\ 2^31<=n*2^s/\ n*2^s<2^32.
Theorem Ykus F(n:N) (L:0<n) (U:n<=3) :
@spec_ok F(strlit "nlz32") (tracked(fun vs _=>vs=[ValWord(n2w n)])200(fun _ w v w'=>w'=w/\ exists s,v=ValWord(n2w s) /\ Ykur n s/\ 30<=s/\ s<=31)).
Proof.
apply(body_ok F[]40 _ _ _ _ _ specs_nil shift_decl eq_refl).
intros vs w kx kr Sh(->&Hx&Hr). clear Sh.
assert(n=1 \/n=2 \/n=3)by lia.
destruct H as[-> | [-> | ->]];unfold guestFn_nlz32;open_step.
all:repeat first[solve[apply Hx;unfold after in*;lia] |solve[match goal with X:_<>n2w 0|- _=>exfalso;apply X;vm_compute;reflexivity end] |solve[match goal with X:_=n2w 0|- _=>vm_compute in X;discriminate X end] |progress intros|progress values|match goal with|- match wordLang.word_sh ?o ?a ?k with _=>_ end=>let s:=eval vm_compute in(wordLang.word_sh o a k)in
change(wordLang.word_sh o a k)with s;cbv iota end|open_step|match goal with|- _/\ _=>split end].
all:apply Hr;[unfold after;lia|split;[reflexivity|]].
all:first[exists 31;split;[vm_compute;reflexivity|unfold Ykur;repeat split;vm_compute;congruence] |exists 30;split;[vm_compute;reflexivity|unfold Ykur;repeat split;vm_compute;congruence]].
Qed.
End QdMh.
Module QdMi.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QdMR QdMg.
Definition masked(x:word 64):=word_and x(word_and(n2w 4294967295) (word_1comp(n2w 0))).
Lemma Ykut(x:word 64)s:w2n x<radix32 ->s<=32 ->w2n(word_lsl x s)=w2n x*2^s.
Proof.
intros X S;rewrite<- (n2w_w2n x)at 1;rewrite word_lsl_n2w.
change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 s);[lia|].
apply small_word. assert(2^s<=radix32)by(apply N.pow_le_mono_r;lia).
unfold radix32,wrap in*;nia.
Qed.
Lemma Ykuu(x:word 64)s:w2n(word_lsr x s)=w2n x/2^s.
Proof.
rewrite word_lsr_n2w_div;apply small_word;pose proof(Ymh x).
eapply N.le_lt_trans;[|exact H];apply N.div_le_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(N.pow_nonzero 2 s ltac:(discriminate));nia.
Qed.
Lemma Ykuv a i s(x y:word 64):w2n x=limb a(i+1) ->w2n y=limb a i ->s<=32 ->w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s) (i+1).
Proof.
intros X Y S;unfold masked;rewrite YkQP,<-Ykuq by exact S.
unfold word_or;change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite small_word by(apply(Yb4L _ _ 64 eq_refl);[exact(Ymh _)|exact(Ymh _)]).
rewrite Ykut,Ykuu,X,Y,N.land_ones;[reflexivity|rewrite X;apply Yktt|exact S].
Qed.
Lemma Ykuw a s(x:word 64):w2n x=limb a 0 ->s<=32 ->w2n(masked(word_lsl x s))=limb(a*2^s)0.
Proof.
intros X S;unfold masked;rewrite YkQP,Ykup,Ykut,X;
[reflexivity|rewrite X;apply Yktt|exact S].
Qed.
Lemma Ykux a m s(x:word 64):0<m ->a<radix32^m ->w2n x=limb a(m-1) ->s<=32 ->w2n(word_lsr x(32-s))=limb(a*2^s)m.
Proof.
intros M A X S.
assert(Z:limb a m=0)by(unfold limb;rewrite N.div_small by exact A;reflexivity).
pose proof(Ykuo a(m-1)s S)as E. replace(m-1+1)with m in E by lia.
rewrite E,Z,N.mul_0_l,N.add_0_l,Ykuu,X,N.mod_small;[reflexivity|].
apply N.div_lt_upper_bound;[apply N.pow_nonzero;lia|].
pose proof(Yktt a(m-1));pose proof(N.pow_nonzero 2(32-s)ltac:(discriminate));nia.
Qed.
Import QdMh.
Lemma Ykuy d s:d<2^34 ->Ykur(limb d 1)s ->s<=31 ->d*2^s<radix32^2/\ 2^31<=limb(d*2^s)1.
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
End QdMi.
Module QdMj.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdMR QdML QdMK QdMi Qa0h QdMM.
Lemma Ykuz(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(x*y)%w=w2n x*w2n y.
Proof.
intros X Y;rewrite<-(n2w_w2n x)at 1;rewrite<-(n2w_w2n y)at 1;rewrite word_mul_n2w.
apply small_word;unfold radix32,wrap in*;nia.
Qed.
Definition joined(x y:word 64):=word_or(word_lsl x 32) (word_or y(n2w 0)).
Lemma digit_join(x y:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n(joined x y)=w2n x*radix32+w2n y.
Proof.
intros X Y. unfold joined,word_or. change(w2n(n2w 0:word 64))with 0;rewrite N.lor_0_r,n2w_w2n.
rewrite Ykut by(try assumption;lia).
rewrite N.lor_comm,pack_lanes by exact Y.
rewrite small_word by(unfold radix32,wrap in*;nia);unfold radix32;lia.
Qed.
Definition Ykv0 hi(x t v q r:word 64):=trial radix32 hi(w2n x) (w2n t) (w2n v) (w2n q) (w2n r).
Lemma Ykv1(x y z t v:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n t<radix32 ->w2n v<radix32 ->w2n z*radix32+w2n y<radix32*w2n t+w2n v ->w2n t<=w2n z ->Ykv0(w2n z*radix32+w2n y)x t v(n2w 4294967295) (joined z y-n2w 4294967295*t)%w.
Proof.
intros X Y Z T V H G. unfold Ykv0.
assert(P:w2n(n2w 4294967295:word 64)=radix32-1)by reflexivity.
assert(L:w2n(n2w 4294967295:word 64)<radix32)by reflexivity.
rewrite sub_value,digit_join,Ykuz,P;try assumption.
- apply YktR;unfold radix32 in*;lia.
- rewrite Ykuz,digit_join,P by assumption;unfold radix32 in*;lia.
Qed.
Lemma Ykv2(x k q v:word 64):w2n x<radix32 ->w2n k<=w2n q ->w2n q<radix32 ->w2n v<radix32 ->let p:=(q*v)%w in let t:=(x-k-masked p)%w in
let next:=(word_lsr p 32-word_asr t 32)%w in
borrow radix32(w2n x) (w2n q*w2n v) (w2n k) (w2n(masked t)) (w2n next) /\ w2n next<=w2n q.
Proof.
intros X K Q V p t next;unfold masked at 1;rewrite YkQP,<-Ykuz by assumption.
apply(YktY x k p(masked p) (w2n q));try assumption.
- unfold p;rewrite Ykuz by assumption;apply N.mul_le_mono_l;unfold radix32 in*;lia.
- apply YkQP.
Qed.
Lemma Ykv3 hi x t v q r:w2n x<radix32 ->w2n t<radix32 ->w2n v<radix32 ->Ykv0 hi x t v q r ->w2n r<radix32 ->w2n(joined r x)<w2n(q*v)%w ->Ykv0 hi x t v(q-n2w 1)%w(r+t)%w/\ w2n(q-n2w 1)%w=w2n q-1.
Proof.
intros X T V H R C. pose proof(proj1(proj2 H))as Q.
rewrite digit_join,Ykuz in C by assumption.
destruct(YktT _ _ _ _ _ _ _ T R C H)as(P&Step).
assert(E:w2n(q-n2w 1)%w=w2n q-1)by(rewrite sub_value;change(w2n(n2w 1:word 64))with 1;lia).
split;[unfold Ykv0;rewrite E,sum_value;[exact Step|unfold radix32,wrap in*;lia]|exact E].
Qed.
Definition Ykv4 hi(x t v q:word 64):=let y:=hi*radix32+w2n x in let d:=w2n t*radix32+w2n v in
YWt y d 1(w2n q) (y-w2n q*d).
Lemma Ykv5 hi x t v q r:w2n x<radix32 ->w2n v<radix32 ->Ykv0 hi x t v q r ->
(radix32<=w2n r \/ (w2n r<radix32/\ w2n(q*v)%w<=w2n(joined r x))) ->Ykv4 hi x t v q.
Proof.
intros X V H C;apply(YktU _ _ _ _ _ _ _ V H).
destruct C as[C|(R&C)];[left;exact C|right].
rewrite digit_join,Ykuz in C by(try assumption;exact(proj1(proj2 H)));exact C.
Qed.
End QdMj.
Module QdMk.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QdMR QdMU.
Lemma Ykv6 p w a i m x:i<m ->m<=17 ->YMy w p a(i+1)m ->w2n x=limb a i ->YMy(stored w(cell p i)x)p a i m.
Proof.
intros L H A X j J K;unfold cell;rewrite YkQN by lia.
destruct(N.eqb_spec i j)as[->|];[exact X|apply A;lia].
Qed.
Definition staged base w a d s i:=cleared base w a d 16/\
YMy w(area base 144) (d*2^s)i 2.
Lemma Ykv7 base w a d s i x:i<2 ->staged base w a d s(i+1) ->w2n x=limb(d*2^s)i ->staged base(stored w(cell(area base 144)i)x)a d s i.
Proof.
intros I(((G&U&V)&Q)&T)X;split;[|apply Ykv6;auto;lia].
split;[split;[exact G|split]|];intros j L B;rewrite YkuA by(apply Yku9;lia);auto.
Qed.
Definition Ykv8 base w a d s m i:=staged base w a d s 0/\
YMy w(area base 0) (a*2^s)i(m+1).
Lemma Ykv9 base w a d s m i x:i<=m ->m<=8 ->Ykv8 base w a d s m(i+1) ->w2n x=limb(a*2^s)i ->Ykv8 base(stored w(cell(area base 0)i)x)a d s m i.
Proof.
intros I M((((G&U&V)&Q)&T)&A)X;split;[|apply Ykv6;auto;lia].
split;[split;[split;[exact G|split]|]|];intros j L B;rewrite YkuA by(apply Yku9;lia);auto.
Qed.
Lemma YkvA(p:word 64):cell p 0=p.
Proof. unfold cell;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YkvB base w a d s m x:m<=8 ->staged base w a d s 0 ->w2n x=limb(a*2^s)m ->Ykv8 base(stored w(cell(area base 0)m)x)a d s m m.
Proof.
intros M A X;apply Ykv9;try assumption;[lia|split;[exact A|intros j J K;lia]].
Qed.
End QdMk.
Module QdMl.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdMR QdMU QdMV QdMh QdMQ QdMi QdMk.
Definition YkvC(n:N):spec:=tracked(fun vs _=>vs=[ValWord(n2w n)])200(fun _ w v w'=>w'=w/\ exists s,v=ValWord(n2w s) /\ Ykur n s/\ 30<=s/\ s<=31).
Definition YkvD d:specs:=[(strlit "nlz32",YkvC(limb d 1));(strlit "div64by32",tracked Yktp 4000 Yktq)].
Lemma YkvE F d:1<=limb d 1<=3 ->@specs_ok F(YkvD d).
Proof. intro P;apply specs_cons;[apply Ykus;lia|apply specs_cons;[apply Ykts|apply specs_nil]]. Qed.
Lemma YkvF(x y:word 64)s:s<=32 ->wordLang.word_sh ast.Lsr x(w2n(n2w 32-n2w s:word 64)%w)=Some y ->y=word_lsr x(32-s).
Proof.
intros S E. rewrite sub_value in E by(rewrite !small_word by(unfold wrap;lia);lia).
rewrite !small_word in E by(unfold wrap;lia).
unfold wordLang.word_sh in E;replace(dimindex 64<=? 32-s)with false in E by(symmetry;apply N.leb_gt;change(32-s<64);lia).
rewrite Bool.andb_false_r in E;apply(f_equal(fun o=>match o with Some z=>z|None=>y end))in E;symmetry;exact E.
Qed.
Lemma YkvG i:i<wrap ->(if word_cmp Lower(n2w 0:word 64) (n2w i)then n2w 1 else n2w 0:word 64)=n2w 0 ->i=0.
Proof.
intros L G;apply YAJ in G;cbn[word_cmp]in G;rewrite Yq6 in G;apply N.ltb_ge in G.
rewrite !small_word in G by(unfold wrap in*;lia);lia.
Qed.
Ltac norm_shifts:=repeat match goal with|H:wordLang.word_sh ast.Lsl _(w2n(n2w ?s))=Some ?z|- _=>rewrite small_word in H by(unfold wrap;lia);apply YkQJ in H;[subst z|lia]
|H:wordLang.word_sh ast.Lsr _ _=Some ?z|- _=>apply YkvF in H;[subst z|lia]end.
Lemma YkvH a i s(x y:word 64):0<i ->w2n x=limb a i ->w2n y=limb a(i-1) ->s<=32 ->w2n(masked(word_or(word_lsl x s) (word_or(word_lsr y(32-s)) (n2w 0))))=limb(a*2^s)i.
Proof. intros I X Y S;pose proof(Ykuv a(i-1)s x y);replace(i-1+1)with i in H by lia;auto. Qed.
Definition YkvI E top n(Inv:world->N->Prop) (l:env) (w:world)k:=exists i,i<=n/\ l=upd(strlit "i") (ValWord(n2w i))E/\ k+100*i<=top/\ Inv w(i+1).
Definition YkvJ:panLang.prog 64*panLang.prog 64:=ltac:(let p:=eval cbv[Yi body guestFn_divmnu]in(Yi guestFn_divmnu)in
match p with context[Seq(While ?g(Seq ?a(Dec(strlit "ujn") ?sh ?x ?r))) ?t]=>exact(While g(Seq a(Dec(strlit "ujn")sh x r)),t)end).
Definition pair_env base m s j i top low:env:=
[(strlit "vsec",ValWord low);(strlit "vtop",ValWord top);
(strlit "s",ValWord(n2w s));(strlit "vn",ValWord(area base 144));(strlit "un",ValWord(area base 0));
(strlit "j",ValWord(n2w j));(strlit "i",ValWord i);
(strlit "q",ValWord(area base 216));(strlit "r",ValWord(area base 352));(strlit "u",ValWord(area base 424));
(strlit "m",ValWord(n2w m));(strlit "v",ValWord(area base 560));(strlit "n",ValWord(n2w 2))].
Definition pair_ready base a d m s w:=2<=m/\ m<=8/\ a<radix32^m/\ 0<d/\ d<2^34/\ Ykur(limb d 1)s/\ 30<=s/\ s<=31/\ Ykv8 base w a d s m 0.
Definition pair_loop a d:=forall base m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop),pair_ready base a d m s w ->k<=6000 ->
(forall x,x<=YTS ->kx x) ->
(forall v u x,x<=YTS ->wg u=wg w ->YMy u(area base 216) (a/d)0 8 ->kr v u x) ->goes(YkvD d)38(fst YkvJ)
(pair_env base m s(m-2+1) (n2w 0) (Yjl w(area base 144)1) (Yjl w(area base 144)0))w k kx(fun _ _=>kx)
(fun l u x=>kept(YkvD d)38(snd YkvJ)l u x kx(fun _ _=>kx) (fun _ _=>kx)kr)kr.
Lemma two_digits F a d:pair_loop a d ->two_case F a d.
Proof. intro Core.
destruct(N.le_gt_cases 1(limb d 1))as[L|L];[destruct(N.le_gt_cases(limb d 1)3)as[H|H]|].
2,3:intros ps body sh Decl s w vs kx kr M W Loc Shape((base&m&_&_&_&_&_&_&_&[(E&_)|(_&Top)])&_);[discriminate|lia].
apply(body_ok F(YkvD d)40 _ _ _ _ _(YkvE F d(conj L H))YkQV eq_refl).
intros vs w kx kr Sh((base&m&->&Cl&M&N&A&D&B&_)&Hx&Hr);clear Sh.
destruct Cl as((G&U&V)&Q).
unfold guestFn_divmnu,YkvD,YkvC,YkuE;cbn[Yi body].
one_step;do 2(one_step;[fin Hx|]);one_step;one_step;[fin Hx|];split;intro First.
{ exfalso;apply First;reflexivity. }
clear First;lwalk;fin Hx.
{ change([ValWord(Yjl w(area base 560)1)]=[ValWord(n2w(limb d 1))]).
rewrite<-(V 1 ltac:(lia)eq_refl),n2w_w2n;reflexivity. }
rewrite G in H0,H1;injection H0 as<-;injection H1 as<-.
match goal with Y:_=w/\ exists s,_|- _=>destruct Y as(->&s&Eq&SC&SL&SU);injection Eq as ->end.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(YkvI l 3000 1(fun z i=>wg z=wg w/\ staged base z a d s i)))end.
{ exists 1;split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[reflexivity|]. split;[unfold cleared,YkuB;auto|intros j J K;lia]. }
rename G into Global. intros l u k' (i&I&->&Cost&Gu&Inv);enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx.
norm_shifts. exists(i-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(i-1+1)with i by lia. apply Ykv7;[lia|exact Inv|].
destruct Inv as(((_&_&V0)&_)&_).
apply YkvH;[lia|apply V0;lia|apply V0;lia|lia]. }
apply YkvG in G;[subst i|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
match goal with|- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(Yfm(YkvI l 5000(m-1) (fun z i=>wg z=wg w/\ Ykv8 base z a d s m i)))end.
{ exists(m-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu|]. replace(m-1+1)with m by lia.
match goal with|- Ykv8 _(stored ?v _ _)_ _ _ _ _=>assert(Y:staged base v a d s 0)end.
{
pose proof(Ykv7 base u a d s 0(masked(word_lsl(YgZ u(area base 560))s))eq_refl Inv)as Z.
rewrite YkvA in Z. apply Z. apply Ykuw;[|lia].
destruct Inv as(((_&_&V0)&_)&_);specialize(V0 0 ltac:(lia)eq_refl);unfold Yjl in V0;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in V0;exact V0. }
apply YkvB;[exact M|exact Y|].
apply Ykux;[lia|exact A|destruct Y as(((_&UU&_)&_)&_);apply UU;lia|lia]. }
intros l' u' k'' (j&J&->&Cost'&Gu'&Inv');enter Hx.
{ apply more_left in G;[|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
exists(j-1);split;[lia|split;[reflexivity|split;[unfold after;lia|]]].
split;[exact Gu'|]. replace(j-1+1)with j by lia. apply Ykv9;[lia|exact M|exact Inv'|].
destruct Inv' as((((_&UU&_)&_)&_)&_).
apply YkvH;[lia|apply UU;lia|apply UU;lia|lia]. }
apply YkvG in G;[subst j|unfold wrap;lia]. lwalk;fin Hx;norm_shifts.
rewrite(span_word m 2)by lia.
match goal with|- goes _ _ _ _ ?state ?cost _ _ _ _=>refine(Core base m s state cost kx kr _ _ Hx _)end.
- unfold pair_ready;split;[exact N|split;[exact M|split;[exact A|split;[exact D|split;[exact B|split;[exact SC|split;[exact SL|split;[exact SU|]]]]]]]].
pose proof(Ykv9 base u' a d s m 0(masked(word_lsl(YgZ u' (area base 424))s))ltac:(lia)M Inv')as Z.
rewrite YkvA in Z. apply Z;apply Ykuw;[|lia].
destruct Inv' as((((_&UU&_)&_)&_)&_);specialize(UU 0 ltac:(lia)eq_refl);unfold Yjl in UU;rewrite word_mul_n2w,N.mul_0_l,(proj1 WORD_ADD_0)in UU;exact UU.
- unfold after;lia.
- intros r z t Le Keep Ans. apply Hr;[exact Le|]. split.
+rewrite Keep;exact Gu'.
+exists(area base 216);eexists;split;[reflexivity|exact Ans].
Qed.
End QdMl.
Module QdMm.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QdMR QdMU QdMX QdMK QdMl QdMg QdMi.
Definition value_at w p j:=w2n(Yjl w p j).
Definition pair_at w p j:=value_at w p(j+1)*radix32+value_at w p j.
Definition YkvK base a d j(w:world):=YMy w(area base 144)d 0 2/\
YMy w(area base 0)a 0 j/\
YMy w(area base 216) (a/d)j 8/\
value_at w(area base 0)j<radix32/\ value_at w(area base 0) (j+1)<radix32/\
exists q,YWt a d(radix32^j)q(pair_at w(area base 0)j).
Lemma YkvL d:d<radix32^2 ->d=limb d 1*radix32+limb d 0.
Proof.
intros D. pose proof(YkuM d 0)as E. rewrite N.pow_0_r,N.div_1_r in E.
change(0+1)with 1 in E;rewrite(YkuM d 1),N.div_small in E by exact D.
rewrite N.mul_0_r,N.add_0_r,N.mul_comm,N.add_comm in E;exact E.
Qed.
Lemma YkvM base a d m s w:pair_ready base a d m s w ->YkvK base(a*2^s) (d*2^s) (m-1)w.
Proof.
intros(N&M&A&D&B&SC&SL&SU&(((_&Q)&V)&U)).
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;change(2^31<=0)in L;lia. }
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
split;[apply Yktt|split;[apply Yktt|]].
exists 0;apply YktK;[|].
all:assert(E:a*2^s/radix32^(m-1)=limb(a*2^s) (m-1+1)*radix32+limb(a*2^s) (m-1)).
all:try(rewrite(YkvL _(N.lt_trans _ _ _ H(proj1(Ykuy d s B SC SU))))at 1;unfold limb;rewrite N.pow_0_r,N.div_1_r,N.pow_1_r,N.Div0.div_div,N.pow_add_r,N.pow_1_r;reflexivity).
+rewrite<-E;exact H.
Qed.
Lemma YkvN base a d j w w' q:YkvK base a d(j+1)w ->YMy w' (area base 144)d 0 2 ->YMy w' (area base 0)a 0 j ->YMy w' (area base 216) (a/d) (j+1)8 ->value_at w' (area base 0)j<radix32 ->value_at w' (area base 0) (j+1)<radix32 ->value_at w' (area base 216)j=q ->YWt(pair_at w(area base 0) (j+1)*radix32+value_at w(area base 0)j)d 1 q(pair_at w' (area base 0)j) ->YkvK base a d j w'.
Proof.
intros(_&U&_&_&_&p&P)V U' Q' X Y Z D.
unfold value_at in D. rewrite U in D by lia.
destruct(Yktu _ _ _ _ _ _ _ P D)as(Next&Val).
split;[exact V|split;[exact U'|split;[|split;[exact X|split;[exact Y|eexists;exact Next]]]]].
intros i I J. destruct(N.eq_dec i j)as[->|];[rewrite Val;exact Z|apply Q';lia].
Qed.
End QdMm.
Module QdMn.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdMR QdMj QdML QdMK QdMi.
Definition difference(x k q v:word 64):=(x-k-masked(q*v)%w)%w.
Definition YkvO x k q v:=masked(difference x k q v).
Definition YkvP(x k q v:word 64):=
(word_lsr(q*v)%w 32-word_asr(difference x k q v)32)%w.
Lemma YkvQ(x y z u v q:word 64):w2n x<radix32 ->w2n y<radix32 ->w2n z<radix32 ->w2n u<radix32 ->w2n v<radix32 ->w2n q<radix32 ->Ykv4(w2n z*radix32+w2n y)x v u q ->let a:=YkvO x(n2w 0)q u in
let k:=YkvP x(n2w 0)q u in
let c:=YkvO y k q v in
let h:=YkvP y k q v in(z-h)%w=n2w 0/\ w2n a<radix32/\ w2n c<radix32/\
YWt((w2n z*radix32+w2n y)*radix32+w2n x) (w2n v*radix32+w2n u)1(w2n q) (w2n c*radix32+w2n a).
Proof.
intros X Y Z U V Q D a k c h.
destruct(Ykv2 x(n2w 0)q u X(N.le_0_l _)Q U)as[A K].
destruct(Ykv2 y k q v Y K Q V)as[C H].
destruct(YktV radix32 _ _ _ _ _ _ _ _ _ _ eq_refl Z U V A C D)as[E R].
split;[|split;[exact(proj1 A)|split;[exact(proj1 C)|exact R]]].
change(w2n z=w2n h)in E. apply word_eq_w2n in E. rewrite E. word_ring.
Qed.
End QdMn.
Module QdMo.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdMR QdMU QdMl QdMm QdMg.
Definition finish_state name E q(w0:world)x m0 n top(l:env) (w:world)k:=exists i,m0<=i/\ i<=n/\ l=upd name(ValWord(n2w i))E/\ k+100*(n-i)<=top/\
wg w=wg w0/\ YMy w q x 0 8.
Lemma finish_division base a d m s w k(kx:N->Prop) (kr:panSem.v 64->world->N->Prop)i t v:2<=m ->m<=8 ->0<d ->a<radix32^m ->radix32<=d ->YMy w(area base 216) (a*2^s/(d*2^s))0 8 ->k<=17*round_price+8000 ->
(forall x,x<=YTS ->kx x) ->
(forall r u x,x<=YTS ->wg u=wg w ->YMy u(area base 216) (a/d)0 8 ->kr r u x) ->kept(YkvD d)38(snd YkvJ) (pair_env base m s 0 i t v)w k kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros M U D A R Q K Hx Hr. rewrite Ykun in Q by(try apply N.pow_nonzero;lia).
unfold YkvD,pair_env,YkvJ;cbn[snd]. lwalk;fin Hx.
rewrite span_word by lia.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Yfm(finish_state(strlit "j")e(area base 216)w(a/d) (m-1)m(17*round_price+9000)))end.
{ exists(m-2+1);split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l u k' (j&L&J&->&Cost&Gw&Qw);enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw|]]]]].
intros z Z Y;rewrite YkQN by lia;destruct(N.eqb_spec j z);[subst z|apply Qw;lia].
assert(E:a/d<radix32^j).
{ apply N.div_lt_upper_bound;[lia|]. apply N.lt_le_trans with(m:=radix32^m);[exact A|].
apply N.le_trans with(m:=radix32^(N.succ j));[apply N.pow_le_mono_r;[discriminate|lia]|].
rewrite N.pow_succ_r';apply N.mul_le_mono_r;exact R. }
unfold limb;rewrite N.div_small by exact E;reflexivity. }
clear G;lwalk;fin Hx.
match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Yfm(finish_state(strlit "i")e(area base 216)w(a/d)0 2(17*round_price+11000)))end.
{ exists 0;split;[lia|split;[lia|split;[reflexivity|split;[unfold after;lia|auto]]]]. }
intros l' u' k'' (j'&L'&J'&->&Cost'&Gw'&Qw');enter Hx.
{ apply more_up in G;[|unfold wrap;lia|unfold wrap;lia];lwalk;fin Hx.
exists(j'+1);split;[lia|split;[lia|split;[rewrite plus_one;reflexivity|split;[unfold after;lia|split;[exact Gw'|]]]]].
intros z Z Y. rewrite(YkuA u' (area base 352)j' _(area base 216)z)by(apply Yku9;lia). apply Qw';lia. }
clear G;lwalk;fin Hx;apply Hr;[unfold YTS,after;lia|exact Gw'|exact Qw'].
Qed.
End QdMo.
Module QdMp.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdMR QdMU QdMV QdMl QdMm QdMg QdMi QdMo.
Definition round_body:=match fst YkvJ with While _ p=>p|_=>Skip end.
Definition rounds base a d m s w0(l:env) (w:world)k:=exists j i,j<m/\ wg w=wg w0/\
l=pair_env base m s j i(Yjl w(area base 144)1) (Yjl w(area base 144)0) /\
YkvK base(a*2^s) (d*2^s)j w/\ k+round_price*j<=17*round_price+7900.
Definition one_pair a d:=forall base m s w0 j i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop),pair_ready base a d m s w0 ->0<j ->j<m ->wg w=wg w0 ->YkvK base(a*2^s) (d*2^s)j w ->k+round_price*j<=17*round_price+7900 ->
(forall x,x<=YTS ->kx x) ->kept(YkvD d)37 round_body(pair_env base m s j i(Yjl w(area base 144)1) (Yjl w(area base 144)0))w(after k 4)kx kb(rounds base a d m s w0)kr.
Lemma all_pairs a d:one_pair a d ->pair_loop a d.
Proof.
intros Step base m s w k kx kr Ready K Hx Hr.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
unfold YkvJ;cbn[fst snd].
apply(Yfm(rounds base a d m s w)).
{ exists(m-2+1),(n2w 0);split;[lia|split;[reflexivity|split;[reflexivity|split]]].
- replace(m-2+1)with(m-1)by lia;exact(YkvM _ _ _ _ _ _ Ready).
- unfold round_price;lia. }
intros l u k' (j&i&J&Gu&->&Win&Pay).
apply kept_turn;[change(kx(after k' 4));fin Hx|unfold pair_env;reduce;split;intro G].
- apply more_left in G;[|unfold wrap;lia].
apply(Step base m s w j i u k' kx);assumption.
- apply YkvG in G;[subst j|unfold wrap;lia].
assert(R:radix32<=d).
{ destruct(N.le_gt_cases radix32 d);[assumption|].
destruct SC as(_&L&_);unfold limb in L;rewrite N.pow_1_r,N.div_small in L by lia;change(2^31<=0)in L;lia. }
destruct Win as(_&_&Q&_).
refine(finish_division base a d m s u(after k' 4)kx kr i(Yjl u(area base 144)1) (Yjl u(area base 144)0)N M D A R Q _ Hx _).
+unfold after;lia.
+intros r z t Le Keep Ans;apply Hr;[exact Le|rewrite Keep;exact Gu|exact Ans].
Qed.
Theorem two_from_round F a d:one_pair a d ->two_case F a d.
Proof. intro S;apply two_digits,all_pairs;exact S. Qed.
End QdMp.
Module QdMq.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QdMR QdMj QdML QdMK QdMi QdMU QdMm QdMn.
Definition YkvR w p i x:=stored w(cell p i)x.
Definition YkvS base w j a c q:=let un:=area base 0 in let qp:=area base 216 in
YkvR(YkvR(YkvR(YkvR w un j a)un(j+1)c)qp j q)un(j+2) (n2w 0).
Lemma YkvT w p i j c:i<=16 ->j<=16 ->Yjl(YkvR w p i c)p j=if i=?j then c else Yjl w p j.
Proof. exact(YkQN w p i j c). Qed.
Lemma YkvU w base x y i j c:x+8*i<1024 ->y+8*j<1024 ->x+8*i<>y+8*j ->Yjl(YkvR w(area base x)i c) (area base y)j=Yjl w(area base y)j.
Proof. intros;apply YkuA;apply Yku9;assumption. Qed.
Lemma YkvV base a d j w(lo hi q:word 64):j<8 ->YkvK base a d(j+1)w ->w2n lo<radix32 ->w2n hi<radix32 ->YWt(pair_at w(area base 0) (j+1)*radix32+value_at w(area base 0)j)d 1(w2n q) (w2n hi*radix32+w2n lo) ->YkvK base a d j(YkvS base w j lo hi q).
Proof.
intros J Win L H D.
assert(E:forall i k,i<>k -> (i=?k)=false)by(intros;apply N.eqb_neq;assumption).
pose proof Win as(V&U&Q&_).
assert(A:value_at(YkvS base w j lo hi q) (area base 0)j=w2n lo).
{ unfold YkvS,value_at. rewrite YkvT by lia.
rewrite E,YkvU by lia.
rewrite !YkvT by lia. rewrite E,N.eqb_refl by lia;reflexivity. }
assert(C:value_at(YkvS base w j lo hi q) (area base 0) (j+1)=w2n hi).
{ unfold YkvS,value_at. rewrite YkvT by lia.
rewrite E,YkvU by lia.
rewrite YkvT,N.eqb_refl by lia;reflexivity. }
apply(YkvN _ _ _ _ _ _(w2n q)Win).
- intros i I Y;unfold YkvS;rewrite !YkvU by lia;apply V;lia.
- intros i I Y;unfold YkvS. rewrite YkvT by lia.
rewrite E,YkvU by lia.
rewrite !YkvT by lia. repeat rewrite E by lia. apply U;lia.
- intros i I Y;unfold YkvS;rewrite YkvU,YkvT by lia.
rewrite E,!YkvU by lia;apply Q;lia.
- rewrite A;exact L.
- rewrite C;exact H.
- unfold YkvS,value_at;rewrite YkvU,YkvT,N.eqb_refl by lia;reflexivity.
- unfold pair_at at 2;rewrite C,A;exact D.
Qed.
Lemma YkvW base a d j w(q:word 64):j<8 ->d<radix32^2 ->YkvK base a d(j+1)w ->let un:=area base 0 in let vn:=area base 144 in
let x:=Yjl w un j in let y:=Yjl w un(j+1)in let z:=Yjl w un(j+1+1)in
let u:=Yjl w vn 0 in let v:=Yjl w vn 1 in
w2n q<radix32 ->Ykv4(pair_at w un(j+1))x v u q ->let a0:=YkvO x(n2w 0)q u in
let k:=YkvP x(n2w 0)q u in
let c:=YkvO y k q v in
let h:=YkvP y k q v in(z-h)%w=n2w 0/\ YkvK base a d j(YkvS base w j a0 c q) /\
Yjl(YkvS base w j a0 c q)vn 0=u/\ Yjl(YkvS base w j a0 c q)vn 1=v.
Proof.
intros J B Win un vn x y z u v Q E a0 k c h.
pose proof Win as(V&U&_&Y&Z&_).
assert(X:w2n x<radix32)by(unfold x,un;rewrite U by lia;apply Yktt).
assert(A:w2n u=limb d 0)by(apply V;lia).
assert(C:w2n v=limb d 1)by(apply V;lia).
destruct(YkvQ x y z u v q X Y Z ltac:(rewrite A;apply Yktt)ltac:(rewrite C;apply Yktt)Q E)as(T&L&H&D).
split;[exact T|]. split.
- apply YkvV;[exact J|exact Win|exact L|exact H|].
rewrite A,C,<-YkvL in D by exact B;exact D.
- unfold YkvS,vn;split;rewrite !YkvU by lia;reflexivity.
Qed.
End QdMq.
Module QdMr.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdMR QdMj QdML QdMK QdMi QdMU QdMm QdMn QdMl QdMp QdMq QdMQ.
Definition estimating E w0 hi x top low bound(l:env) (w:world)k:=exists q r g,w=w0/\ Ykv0 hi x top low q r/\
(g=false ->Ykv4 hi x top low q) /\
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
Definition after_trial:panLang.prog 64:=ltac:(let p:=eval cbv[round_body YkvJ fst]in round_body in
match p with context[Dec(strlit "k") ?sh ?x ?r]=>exact(Dec(strlit "k")sh x r)end).
Definition estimated_env base m s h i w q r:env:=
[(strlit "again",ValWord(n2w 0));(strlit "rhat",ValWord r);
(strlit "qhat",ValWord q);(strlit "ujn2",ValWord(Yjl w(area base 0)h));
(strlit "ujn1",ValWord(Yjl w(area base 0) (h+1)));
(strlit "ujn",ValWord(Yjl w(area base 0) (h+1+1)))]++pair_env base m s h i(Yjl w(area base 144)1) (Yjl w(area base 144)0).
Definition discard_trial l:=drop_name(strlit "ujn") (drop_name(strlit "ujn1")
(drop_name(strlit "ujn2") (drop_name(strlit "qhat")
(drop_name(strlit "rhat") (drop_name(strlit "again")l))))).
Definition after_estimate a d:=forall base m s w0 h i w k(kx:N->Prop)
(kb:env->world->N->Prop) (kr:panSem.v 64->world->N->Prop)q r cost,pair_ready base a d m s w0 ->h+1<m ->wg w=wg w0 ->YkvK base(a*2^s) (d*2^s) (h+1)w ->k+round_price*(h+1)<=17*round_price+7900 ->
(forall x,x<=YTS ->kx x) ->cost<=k+257698043000 ->w2n q<radix32 ->Ykv4(pair_at w(area base 0) (h+1)) (Yjl w(area base 0)h)
(Yjl w(area base 144)1) (Yjl w(area base 144)0)q ->kept(YkvD d)37 after_trial(estimated_env base m s h i w q r)w(after cost 4)kx kb(fun l=>rounds base a d m s w0(discard_trial l))kr.
Theorem one_exact a d:after_estimate a d ->one_pair a d.
Proof. intro Finish.
intros base m s w0 j i w k kx kb kr Ready P J Gw Win Pay Hx.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(Ykuy d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in*;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YTS,round_price in*;lia).
remember(j-1)as h. assert(j=h+1)by lia;subst j;clear Heqh.
pose proof Win as(V&U&_&Y&Z&p&R).
set(x:=Yjl w(area base 0)h).
set(y:=Yjl w(area base 0) (h+1)).
set(z:=Yjl w(area base 0) (h+1+1)).
set(t:=Yjl w(area base 144)1).
set(v:=Yjl w(area base 144)0).
change(w2n y<radix32)in Y. change(w2n z<radix32)in Z.
assert(X:w2n x<radix32)by(unfold x;rewrite U by lia;apply Yktt).
assert(T:w2n t<radix32)by(unfold t;rewrite V by lia;apply Yktt).
assert(VV:w2n v<radix32)by(unfold v;rewrite V by lia;apply Yktt).
assert(Hi:w2n z*radix32+w2n y<radix32*w2n t+w2n v).
{ unfold t,v;rewrite !V by lia. rewrite(N.mul_comm radix32),<-YkvL by exact Bound. exact(proj1 R). }
destruct(ixs h)as(Ix&Iy&Iz).
unfold round_body,YkvJ,YkvD,pair_env;cbn[fst].
lwalk;try solve[apply Hx';unfold after,round_price;lia].
all:replace(h+1-1)with h in*by lia;rewrite ?Ix,?Iy,?Iz in*;fold x y z t v in H2|- *.
2,3:apply YAJ in H2;cbn[word_cmp]in H2;rewrite Yq6 in H2;apply Bool.negb_false_iff,N.ltb_lt in H2.
2:{ exists z,y,t;split;[reflexivity|exact(conj H2(conj Y T))]. }
1:apply Yvx in H2;cbn[word_cmp]in H2;rewrite Yq6 in H2;apply Bool.negb_true_iff,N.ltb_ge in H2;fold z in Sh;apply YkQJ in Sh;[subst w1|reflexivity].
2:match goal with H:Yktq _ _ _ _|- _=>destruct H as(u1&u2&u3&q0&r0&Eq&Ret&->&QR);injection Eq as<- <- <-;injection Ret as E;try rewrite E end.
all:match goal with|-goes _ _(While _ _) ?e _ _ _ _ _ _=>apply(Yfm(estimating e w(pair_at w(area base 0) (h+1))x t v(k+257698043000)))end.
1:{ exists(n2w 4294967295),(joined z y-n2w 4294967295*t)%w,true.
split;[reflexivity|split;[exact(Ykv1 x y z t v X Y Z T VV Hi H2)|]].
split;[discriminate|split;[reflexivity|]].
change(w2n(n2w 4294967295:word 64))with 4294967295;unfold after;lia. }
2:{ assert(QR':Ykv0(pair_at w(area base 0) (h+1))x t v q0 r0).
{ apply YktS;[exact T|exact X| |exact QR]. change(w2n z*radix32+w2n y<radix32*w2n t).
change(w2n z<w2n t)in H2;unfold radix32 in*;lia. }
exists q0,r0,true;split;[reflexivity|split;[exact QR'|split;[discriminate|split;[reflexivity|]]]].
pose proof(proj1(proj2 QR'))as Q;unfold radix32 in Q;unfold after;lia. }
all:intros env1 wm1 cost1(q&r&g&->&Tr&End&->&Cost);enter' Hx'.
1,3:destruct g;[|exfalso;apply G;reflexivity];lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
1-6:repeat match goal with|E:wordLang.word_sh ast.Lsl _ _=Some ?o|- _=>apply YkQJ in E;[subst o|reflexivity]
|E:(if word_cmp Lower _ _ then _ else _)<>_|- _=>apply Yvx in E;cbn[word_cmp]in E;rewrite Yq6 in E;apply N.ltb_lt in E|E:(if word_cmp Lower _ _ then _ else _)=_|- _=>apply YAJ in E;cbn[word_cmp]in E;rewrite Yq6 in E;apply N.ltb_ge in E
end.
1,4:lazymatch goal with C:w2n _<w2n(?q*_)%w,R0:w2n ?r<w2n(n2w 4294967296) |- _=>destruct(Ykv3 _ _ _ _ _ _ X T VV Tr R0 C)as(Tr'&Drop);assert(Nq:w2n q<>0)by(intro Eq;rewrite Ykuz,Eq,N.mul_0_l in C by(try exact VV;exact(proj1(proj2 Tr)));lia);exists(q-n2w 1)%w,(r+t)%w,true;split;[reflexivity|split;[exact Tr'|split;[discriminate|split;[reflexivity|rewrite Drop;unfold after;lia]]]]end.
1-4:match goal with T0:Ykv0 _ _ _ _ ?q ?r|- _=>exists q,r,false end;split;[reflexivity|split;[exact Tr|split;[|split;[reflexivity|unfold after;lia]]]].
1-4:intros _;apply(Ykv5 _ _ _ _ _ _ X VV Tr);first[left;assumption|right;split;assumption].
all:destruct g;[discriminate G|specialize(End eq_refl)].
all:refine(Finish base m s w0 h i w k kx _ kr q r cost1 Ready J Gw Win Pay Hx _(proj1(proj2 Tr))End);lia.
Qed.
End QdMr.
Module QdMs.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QNL QPJ QdMR QdMj QdML QdMK QdMi QdMU QdMm QdMn QdMl QdMp QdMq QdMQ QdMr.
Definition borrow_env base m s h w q r i b:env:=
(strlit "k",ValWord b)::estimated_env base m s h(n2w i)w q r.
Definition borrow_loop base m s h w q r k(l:env) (u:world)cost:=let un:=area base 0 in let vn:=area base 144 in
let x:=Yjl w un h in let y:=Yjl w un(h+1)in
let v:=Yjl w vn 0 in let t:=Yjl w vn 1 in
let low:=YkvO x(n2w 0)q v in
let b1:=YkvP x(n2w 0)q v in
let high:=YkvO y b1 q t in
let b2:=YkvP y b1 q t in
let w1:=YkvR w un h low in let w2:=YkvR w1 un(h+1)high in(l=borrow_env base m s h w q r 0(n2w 0) /\ u=w/\ cost<=k+257698043100) \/
(l=borrow_env base m s h w q r 1 b1/\ u=w1/\ cost<=k+257698043300) \/
(l=borrow_env base m s h w q r 2 b2/\ u=w2/\ cost<=k+257698043500).
Theorem after_correct a d:after_estimate a d.
Proof.
intros base m s w0 h i w k kx kb kr q r cost Ready J Gw Win Pay Hx C Q End.
pose proof Ready as(N&M&A&D&B&SC&SL&SU&_).
destruct(Ykuy d s B SC SU)as(Bound&Top).
assert(Room:k+round_price<=17*round_price+7900)by(unfold round_price in*;lia).
assert(Hx':forall x,x<=k+round_price ->kx x)by(intros;apply Hx;unfold YTS,round_price in*;lia).
unfold after_trial,estimated_env,pair_env,discard_trial;cbn[List.app].
lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
apply(Yfm(borrow_loop base m s h w q r k)).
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
pose(low:=YkvO(Yjl w(area base 0)h) (n2w 0)q(Yjl w(area base 144)0)).
pose proof(YkvT w(area base 0)h(h+1)low ltac:(lia)ltac:(lia))as R1.
rewrite(proj2(N.eqb_neq h(h+1))ltac:(lia))in R1.
pose proof(YkvU w base 0 144 h 1 low ltac:(lia)ltac:(lia)ltac:(lia))as R2.
unfold Yjl in R1,R2;unfold low in R1,R2;rewrite R1,R2.
right;right;split;[reflexivity|split;[reflexivity|unfold after;lia]].
- pose proof(YkvW base(a*2^s) (d*2^s)h w q ltac:(lia)Bound Win Q End)as Post.
cbv zeta in Post;destruct Post as(TT&Win'&V0&V1).
lwalk;try solve[apply Hx';unfold after,round_price in*;lia].
+rewrite TT in H;exfalso;apply H;reflexivity.
+rewrite TT,word_add_n2w.
exists h,(n2w 2);split;[lia|split;[exact Gw|split]].
*match type of V0 with Yjl ?u _ _=_=>transitivity(pair_env base m s h(n2w 2) (Yjl u(area base 144)1) (Yjl u(area base 144)0))end;[rewrite V0,V1;reflexivity|reflexivity].
*split;[exact Win'|unfold after,round_price in*;lia].
Qed.
End QdMs.
Module QdMt.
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
Import QcT Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QqL QJr QI6 Qji.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdMf QdMs QdMr QdMp.
Theorem sharp_blob_price F:
@Yci F YI(Yi guestFn_calculate_blob_gas_price)6000000000000100.
Proof. apply blob_from_two. intros a d _ _ _. apply two_from_round,one_exact,after_correct. Qed.
End QdMt.
Module QdMu.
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
Import Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QPJ QdIq Qa1W QdJ2 Qa1R QdJ3 QdIv QcB QjZ Qa4y QqL QFh QaHY Qa0B QLx QxI QJ QlY QdJ4 QzD Qv8 QaHT QaHS QbJ Qbc QaHP QaO Qbe QaHV QaHU QaHW QaHQ QDv QoP QaHI QaHH Qaw QeY QcT QaEi QaEj QaHX QbM Qqd QdIr QdJ5 QdJ1.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yh guestAst source_work.
Import QdKI QhT Qek Qel Qke Qoa Qni QdMt.
 
Definition blob_price:N:=6000000000000100.
Definition YkvX:=List.fold_left YkRc(List.map strlit["calculate_excess_blob_gas";"validate_header"]) (Ykfz|+ (strlit "calculate_blob_gas_price",blob_price)).
Local Transparent Yh guestAst.
Lemma YkvY:YlN(strlit "calculate_blob_gas_price") [(strlit "excess_blob_gas",One)] (Yi guestFn_calculate_blob_gas_price)quad.
Proof. look_up. Qed.
Local Opaque Yh guestAst.
Lemma YkvZ F:@Ydt F(YaW YkvX).
Proof. unfold YkvX;apply YkRg;exact(Ymx _ _ _ _ _ _(Ykg0 F)YkvY(@sharp_blob_price F)). Qed.
Definition Ykva:N:=10883585092138164305554.
Example blob_header_checked:YaW YkvX(strlit "validate_header")=Some Ykva.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YkvX.
Definition Ykvb f:=if bool_decide(f=strlit "validate_header")then Some Ykva else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc2i f.
Definition Ykvc vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else Ykvb f.
Definition Ykvd f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y2r(Ykvb f).
Definition Ykve vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else YamR si ph eb f.
 
Definition Ykvf:N:=8514195507562038337002448.
Example blob_attempt_structure:fine_open_quote Ykvd(Yi guestFn_run_attempt)=Some(Ykvf,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ykvb.
Lemma Ykvg vh si ph eb f:YT8(Ykve vh si ph eb) (Ykvd f) (Ykvc vh si ph eb f).
Proof.
unfold Ykvd,Ykvc;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamC;intros t[= <-];unfold open_value,Ykve,YamR;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem Ykvh vh si ph eb:YdL(Ykvc vh si ph eb) (Yi guestFn_run_attempt)=Some(Ykvf+vh+si+ph+eb).
Proof.
pose proof(YamH _ _ _(Ykvg vh si ph eb)_ _ blob_attempt_structure)as Eq.
rewrite Eq;change(Some(Ykvf+(si+(ph+(vh+(eb+0)))))=Some(Ykvf+vh+si+ph+eb));f_equal;lia.
Qed.
Local Transparent Ykvb.
Lemma Ykvi F:@Ydt F Ykvb.
Proof.
intros f args p sh n D;unfold Ykvb;destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(YkvZ F _ _ _ _ _ D blob_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yh(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(database_work F). }
exact(Yc2j _ _ _ _ _ D).
Qed.
Local Opaque Ykvb Ykvf.
Theorem Ykvj {F} root(start:state 64 F)vh si ph eb:Yb2 root start YDi vh ->Yb2 root start(Yi guestFn_state_init)si ->Yb2 root start(Yi guestFn_payload_header)ph ->Yb2 root start(Yi guestFn_execute_block)eb ->Yb2 root start(Yi guestFn_run_attempt) (Ykvf+vh+si+ph+eb).
Proof.
intros Vh Si Ph Eb;refine(YN6 root start _(Ykvc vh si ph eb)_ _ _(YTu _) (Ykvh vh si ph eb)).
intros f ps p sh n D;unfold Ykvc;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Ye1;exact(Ykvi _ _ _ _ _ _ D Price).
Qed.
Theorem Ykvk vh:Yjx YDi vh ->phase_ok Attempt(Ykvf+vh).
Proof. intro V;refine(YbT _ _ _(Yav _ _ YgS V));intros input ctxt s0 k(_&Vh);cbv zeta;intros a b c A B C;exact(Ykvj _ _ vh a b c Vh A B C). Qed.
End QdMu.
Module QdMv.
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
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbI QaS Qcn.
Definition YWo(gs:fmap varname(v 64)):N:=match FLOOKUP gs(strlit "heap_ptr")with|Some(Val(panSem.Word p))=>if w2n p<=?w2n Yz then w2n Yz-w2n p else w2n Yz+400|_=>w2n Yz+400 end.
Theorem Ykvl {F}(s t:state 64 F)ret:code s=Yh ->evaluate(YyW,s)=(Some(panSem.Return ret),t) ->YWo(globals t)+400<=YWo(globals s).
Proof.
intros C E.
destruct(YgK _ _ _ _ tx_alloc_path _ _ _ _ _(reached_root _ s)E)as(a&z&Path&R&_&Bind).
destruct(YrC _ _ _ _ _ Path _ _ Bind)as(last&End&Mem);rewrite E in End;injection End as<-.
pose proof(YbD2 _ _ _ _ _ Path C ltac:(vm_compute;reflexivity))as Same.
pose proof(eq_trans(Ylt _ _ _ _ R)C)as Ca.
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
change(extra.OPT_MMAP(eval a) [Const(n2w 400)])with(Some[ValWord(n2w 400:word 64)])in Bind;cbn beta iota in Bind.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Bind].
destruct(clock a=?0)eqn:Tick;[discriminate Bind|];rewrite fix_clock_evaluate in Bind.
destruct(evaluate(b,_))as[[r|]mid]eqn:Call;[destruct r|];try discriminate Bind.
destruct(_&&_)%bool eqn:Sh;[|discriminate Bind].
destruct(evaluate(YPl,_))as[r last]eqn:Tail;injection Bind as -> <-.
rewrite Ca in L.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(n&Eq&Arg& ->).
injection Eq as<-.
destruct(YdU(set_locals ls(dec_clock a))mid(n2w 400)_ Ca Arg Call)as(p&Hp&Room&Upper&_&_&G).
assert(A:YaJ(w2n(Yab p(n2w 400))) (globals mid)).
{ exists(Yab p(n2w 400));split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;[lia|exact Upper]]. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in Tail end.
assert(C1:code first=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)Ca).
destruct(Yhw YPl first last _ ret C1 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)A Tail)as(h&Ptr&Grow&Hi).
unfold YWo;unfold heap_key in Same.
change(FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord p))in Hp.
rewrite(f_equal snd Mem:globals t=globals last),Ptr,<-Same,Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Hi).
change(w2n(n2w 400:word 64))with 400 in Room.
destruct(w2n p<=?w2n Yz)eqn:Le;[apply N.leb_le in Le;specialize(Room Le)|];lia.
Qed.
Definition decoder:=Yi guestFn_decode_transaction.
Definition wrapper_call:=match decoder with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>Skip end.
Local Lemma Ykvm {F} (s t:state 64 F) :code s=Yh ->evaluate(wrapper_call,s)=(None,t) ->exists ret,FLOOKUP(locals t)(strlit "tx")=Some ret/\YWo(globals t)+400<=YWo(globals s).
Proof.
intros C E;unfold wrapper_call,decoder,Yi,guestFn_decode_transaction in E;cbn[body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
assert(D:FLOOKUP Yh(strlit "decode_transaction_rlp")=Some([(strlit "p",One);(strlit "len",One)],(YyW,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
destruct(evaluate(YyW,set_locals ls(dec_clock s)))as[[r|]z]eqn:Call;try destruct r;try discriminate E.
- destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
exists v;split;[cbn[set_kvar set_locals set_var locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(Ykvl(set_locals ls(dec_clock s))z v C Call)].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_&&_)%bool in E;[|discriminate E];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(eval _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;discriminate E.
Qed.
Import Qba.
Local Lemma Ykvn {F} dst tag key h f args:
@YahS F h -> @YahS F(Call(Some(Some dst,Some(tag,(key,h))))f args).
Proof.
intros IH st t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
- destruct dst;destruct(negb _)in E;[injection E as<- _;exact I|];destruct(is_valid_value _ _ _ _)in E;injection E as<- _;exact I.
- destruct(bool_decide _)in E;[|injection E as<- _;exact I];destruct(FLOOKUP _ _)in E;[|injection E as<- _;exact I].
destruct(_&&_)%bool in E;[exact(IH _ _ _ E)|injection E as<- _;exact I].
Qed.
Local Lemma Ykvo {F} id e:@YahS F(Raise id e).
Proof. intros a b r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _)in E;[destruct(eval _ _)in E;[destruct(_&&_)%bool in E|]|];injection E as<- _;exact I. Qed.
Theorem Ykvp {F}(s t:state 64 F)ret:code s=Yh ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->YWo(globals t)+400<=YWo(globals s).
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&A& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(y&z&_&B& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(st0:=st)in*end.
change(evaluate(Seq wrapper_call(panLang.Return(Var Local(strlit "tx"))),st0)=(Some(panSem.Return ret),z))in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(wrapper_call,st0))as[[r|]v]eqn:Call.
{ injection B as ->_;assert(H:@YahS F wrapper_call)by(apply Ykvn;apply Ykvo);exact(False_rect _(H st0 v _ Call)). }
rename B into Tail.
destruct(Ykvm st0 v M Call)as(rv&Assigned&Growth).
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval]in Tail;rewrite Assigned in Tail;destruct(_<=? _)in Tail;[injection Tail as -> <-|discriminate Tail].
exact Growth.
Qed.
End QdMv.
Module QdMw.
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
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr QdMv QaS QpD Qco Qa4y Qjb QbR QdKI Qat.
Lemma Ykvq gs:YWo gs<=w2n Yz+400.
Proof.
unfold YWo;destruct(FLOOKUP _ _)as[[[p]| |]|];try lia;destruct(_<=?_);lia.
Qed.
Lemma Ykvr gs gs':YWo gs<w2n Yz+400 ->
(forall low,YaJ low gs ->YaJ low gs') ->YWo gs'<=YWo gs.
Proof.
unfold YWo;destruct(FLOOKUP gs _)as[[[p]| |]|]eqn:H;try lia.
destruct(w2n p<=?w2n Yz)eqn:Le;[apply N.leb_le in Le|lia].
intros _ Keep;destruct(Keep(w2n p) (ex_intro _ p(conj H(conj(N.le_refl _)Le))))as(h&P&L&U).
rewrite P;cbn[ValWord];rewrite(proj2(N.leb_le _ _)U);lia.
Qed.
Definition row_tail:=match snd Yalw with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma Ykvs {F}(s t:state 64 F)res: (res=None \/res=Some panSem.Continue) ->code s=Yh ->evaluate(snd Yalw,s)=(res,t) ->YWo(globals t)+400<=YWo(globals s).
Proof.
intros Resume C E.
unfold Yalw,YDi,Yi,guestFn_is_valid_versioned_hashes in E;cbn[body snd]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|destruct Resume as[->| ->];discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|destruct Resume as[->| ->];discriminate E];destruct(clock s=?0)eqn:Tick;[destruct Resume as[->| ->];discriminate E|].
rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try solve[destruct Resume as[->| ->];discriminate E].
destruct(_&&_)%bool in E;[|destruct Resume as[->| ->];discriminate E].
lazymatch type of E with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r last]eqn:Body end.
injection E as -> <-.
assert(D:FLOOKUP Yh(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(decoder,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Ykvp(set_locals ls(dec_clock s))z _ C R)as Grow.
change(YWo(globals z)+400<=YWo(globals s))in Grow.
change(YWo(globals last)+400<=YWo(globals s)).
assert(Kept:YWo(globals last)<=YWo(globals z)).
{ apply Ykvr;[pose proof(Ykvq(globals s));lia|].
intros low Old.
lazymatch type of Body with evaluate(_,?st)=_=>set(first:=st)in Body end.
assert(C1:code first=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R)C).
exact(YVC row_tail first last low res C1 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Old Body ltac:(destruct Resume as[->| ->];exact I)). }
lia.
Qed.
Definition decoder_rows:N:=7381977.
Definition Ykvt:=While(fst Yalw) (snd Yalw).
Theorem Ykvu F:@Yci F YI Ykvt(YI Ykvt+(YI Ykvt+Ykg4)*decoder_rows).
Proof.
intros s r t k M E Good Work.
set(rank:=fun u:state 64 F=>1+YWo(globals u)/400).
assert(B:k<=YI Ykvt+(YI Ykvt+Ykg4)*rank s).
{ unfold Ykvt.
eapply(Ynt YI(fst Yalw) (snd Yalw)
(fun st j=>mapped st/\j=rank st)Ykg4);
[|exact(conj M eq_refl)|exact E|exact Good|exact Work].
intros st j w res u(Map& ->)G Nz Tick Step NT.
split;[intros h;exact(Ykg6 F(dec_clock st)res u h Map Step NT)|].
unfold rank;destruct res as[exit|];[destruct exit|];try lia.
all:exists(rank u);split.
1,3:match type of Step with _=(?kind,_)=>pose proof(Ykvs(dec_clock st)u kind ltac:(first[left;reflexivity|right;reflexivity]) (proj1 Map)Step)as Growth end;change(YWo(globals u)+400<=YWo(globals st))in Growth;unfold rank;lia.
all:exact(conj(YQ _(dec_clock st)_ _ Step Map)eq_refl). }
eapply N.le_trans;[exact B|apply N.add_le_mono_l,N.mul_le_mono_l].
unfold rank,decoder_rows;pose proof(Ykvq(globals s))as U;change(w2n Yz)with 2952790016 in U;lia.
Qed.
End QdMw.
Module QdMx.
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
Import Qa1 Qgu QU QaE QcS Qat QcL QT QN QQ QbR Qh0 QoQ Qgt QlK Qsw Qfi Qd1 QaZ Qw9 QJr QI6 Qji QNL QPJ QdIq Qa1W QdJ2 Qa1R QdJ3 QdIv QcB QjZ Qa4y QqL QFh QaHY Qa0B QLx QxI QJ QlY QdJ4 QzD Qv8 QaHT QaHS QbJ Qbc QaHP QaO Qbe QaHV QaHU QaHW QaHQ QDv QoP QaHI QaHH Qaw QeY QcT QaEi QaEj QaHX QbM Qqd QdIr QdJ5 QdJ1.
Open Scope N_scope.
Open Scope hol_string_scope.
Import QdKI QdMw.
Definition Ykvv(g:exp 64)(b:prog 64):=Some((YI(While g b)+Ykg4)*decoder_rows).
Definition Ykvw:N:=20339536947229909112476646587150.
Example heap_versioned_checked:normal_quote_using Ykvv(fun _=>None)YDi=Some Ykvw.
Proof. vm_compute;reflexivity. Qed.
Theorem Ykvx F:@Yci F YI YDi Ykvw.
Proof.
refine(@YBq F Ykvv(fun _=>None)_ YDi Ykvw _ heap_versioned_checked);[intros f args p sh k D H;discriminate H|].
unfold YDi,Yi;cbn[guestFn_is_valid_versioned_hashes body loop_obligations];split;[|repeat split].
intros extra E;apply some_value' in E;subst extra;exact(Ykvu F).
Qed.
Definition Ykvy f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Ykvw else if bool_decide(f=strlit "validate_header")then Some Ykg8 else if bool_decide(f=strlit "validate_headers")then Some headers_price else if bool_decide(f=strlit "nodedb_build")then Some database_price else Yc2i f.
Definition Ykvz si ph eb f:=if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else Ykvy f.
Definition Ykw0 f:=if bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init")then Some(0,[f])else option_map Y2r(Ykvy f).
Definition Ykw1:N:=101152278653741003748579600718163.
Example heap_attempt_structure:fine_open_quote Ykw0(Yi guestFn_run_attempt)=Some(Ykw1,List.map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Ykvy.
Lemma Ykw2 si ph eb f:YT8(YamR si ph eb) (Ykw0 f) (Ykvz si ph eb f).
Proof.
unfold Ykw0,Ykvz;destruct(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamC;intros t[= <-];unfold open_value,YamR;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem Ykw3 si ph eb:YdL(Ykvz si ph eb) (Yi guestFn_run_attempt)=Some(Ykw1+si+ph+eb).
Proof.
pose proof(YamH _ _ _(Ykw2 si ph eb)_ _ heap_attempt_structure)as Eq.
rewrite Eq;change(Some(Ykw1+(si+(ph+(eb+0))))=Some(Ykw1+si+ph+eb));f_equal;lia.
Qed.
Local Transparent Ykvy.
Lemma Ykw4 F:@Ydt F Ykvy.
Proof.
intros f args p sh n D;unfold Ykvy;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:A.
{ apply bool_decide_spec in A;subst f;intros[= <-];destruct attempt_decls as(_&_&_&V);rewrite V in D;injection D as _<- _;exact(Ykvx F). }
destruct(bool_decide(f=strlit "validate_header"))eqn:B.
{ apply bool_decide_spec in B;subst f;intros[= <-];exact(Ykg0 F _ _ _ _ _ D slot_header_checked). }
destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
assert(L:FLOOKUP Yh(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(headers_work F)as H;rewrite headers_checked in H;exact H. }
destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact(database_work F). }
exact(Yc2j _ _ _ _ _ D).
Qed.
Local Opaque Ykvy Ykw1.
Theorem Ykw5 {F} root(start:state 64 F)si ph eb:Yb2 root start(Yi guestFn_state_init)si ->Yb2 root start(Yi guestFn_payload_header)ph ->Yb2 root start(Yi guestFn_execute_block)eb ->Yb2 root start(Yi guestFn_run_attempt) (Ykw1+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YN6 root start _(Ykvz si ph eb)_ _ _(YTu _) (Ykw3 si ph eb)).
intros f ps p sh n D;unfold Ykvz;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
intros Price;apply Ye1;exact(Ykw4 _ _ _ _ _ _ D Price).
Qed.
Import QhT Qek Qel Qke Qoa Qni.
Theorem Ykw6:phase_ok Attempt Ykw1.
Proof. refine(YbT _ _ _ YgS);intros input ctxt s0 k _;cbv zeta;intros a b c A B C;exact(Ykw5 _ _ a b c A B C). Qed.
End QdMx.
Module QOj.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Section TrackCache.
Context(cacheTag:YgB).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yi guestFn_increment_nonce).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Definition no_destroy(l:list funname)f:=in_list l f&&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
End TrackCache.
End QOj.
Module QGq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qais QfI Qbe QaB QY QT QU Qvc QQ QaWS Qab Qac Qah Qaf QJ Qbm QN QdC Qa2b Qae Qbo Qam Qait Qay Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QagO QT QCZ QU QbLr Q7r QaD QQw QaN QQ Qa6 Qab Qe8 QdT Qah Q43 Qaf Qao QJ Qbu Qaa QN QdC Qaz Qbv Qam.
Import QbkN QagP QbLp Qaiv Qaiu Qbo Qae Qad QcR Qfb QaU.
Import alignment.
Import QjF Qac QVL QcXH Q5V QQZ Qdo QaI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjh QbkL QbkM QD4 Qbf3 QSa Qxl QbYf QCu Qb6 Q0f Q7J QbkO QKp QEP Qar QT QCZ QU Qan Qaj Qvc Qm5 QaD QgB QQ QbS Qa6 Qfb Qs4 Qn5 Qab Qai Qaf QJ Qb8 Qo6 QWO QcXI QnS Qaa QN QdC QG QmR QcI2 Qaz Qbv Qae Qam QCI QbLq Q1Y Qcl Qdu QaA8 QcP QIW QJz QdT QcR Q3s Qd4S Qug QNg QjK QOj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Section Unique.
Variables(mark:prog 64->bool)(outside allow:funname->bool)(root:prog 64).
Hypothesis closed:forallb(Qax.YaG mark outside)(functions guestAst)=true.
Hypothesis table:forallb(Qax.YaG(fun a=>negb(separated mark outside a))allow)(functions guestAst)=true.
Hypothesis start_ok:Qax.excludes_site(fun a=>negb(separated mark outside a))allow root=true.
End Unique.
Section Receiver.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition receiver_add:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Local Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y9B(strlit "r"))
(Seq receiver_add(Seq(Ydcz(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yi guestFn_u256_add,fields)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
End Receiver.
Section Walk.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Definition move_reach:=Eval vm_compute in Yuf move.
Definition move_commit key account(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=key) &&bool_decide(v=account)
|_=>false end.
Definition receiver_point:=move_commit(strlit "recipient")(strlit "r").
Definition invokes(f:funname)(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=f)|_=>false end.
Definition other_point p:=invokes(strlit "modify_state_commit")p&&negb(Ydcl p||receiver_point p).
Definition commit_mark(p:prog 64):bool:=Ypk p commit.
Example move_through_table:forallb(Yws[strlit "modify_state_commit"]commit_mark(in_list move_reach))(functions guestAst)=true.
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
Local Example recipient_suffix_checked:prefix_target Ydcj[]move=Some receiver_balance_suffix/\
Ydcj receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example move_writer_decls:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(Yi guestFn_acct_copy,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example move_destroy_table:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy move_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example move_destroy_root:Qax.excludes_site YkX(no_destroy move_reach)move=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
End Walk.
End QGq.
Module Qli.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation copy:=(Y9B(strlit "a")).
Definition writer_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")].
Definition writer_body(T:prog 64):prog 64:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq copy T).
Definition writer_point(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f[Var Local k;Var Local v]=>bool_decide(f=strlit "modify_state_commit") &&bool_decide(k=strlit "addr") &&bool_decide(v=strlit "a")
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
pose proof(QfZ.YEn _ _ _ _ E)as X;rewrite Run in X;cbn[snd]in X.
destruct(evaluate(a,v))as[r0 t0]eqn:Z;pose proof(IH _ _ Z);cbn[snd]in X;lia.
Qed.
Lemma step_seq {F}a b(s:state 64 F)mark q u:mark(Seq a b)=false ->mark q=true ->reached(Seq a b)s q u ->reached a s q u \/exists m,evaluate(a,s)=(None,m) /\reached b m q u.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[rewrite N in Q;discriminate Q|].
inversion E;subst;[now left|right;eauto].
Qed.
Lemma step_call {F}key sh f args b(s:state 64 F)(mark:prog 64->bool)q u:mark(DecCall key sh f args b)=false ->mark q=true ->reached(DecCall key sh f args b)s q u ->
(exists body ls rt,QJ.entry_call s f args body ls rt/\reached body(set_locals ls(dec_clock s))q u) \/exists body ls rt val m,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\shape_of val=sh/\shape_of val=rt/\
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
{ copy_names:globals u=globals s;copy_domain:memaddrs u=memaddrs s;YiAv:be u=be s;YaXM:FLOOKUP(locals u)(strlit "addr")=FLOOKUP(locals s)(strlit "addr");copy_pointer:FLOOKUP(locals u)(strlit "a")=FLOOKUP(locals s)(strlit "a");copy_amount:FLOOKUP(locals u)(strlit "amount")=FLOOKUP(locals s)(strlit "amount");copy_hash:FLOOKUP(locals u)(strlit "h")=FLOOKUP(locals s)(strlit "h");copy_other:forall a,w2n a+8<=w2n hp \/w2n hp+56<=w2n a ->memory u a=memory s a }.
Definition writer_tail(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->amount_shaped s ->reached T s writer_commit u ->changed_copy hp s u.
Definition point_reach:=Eval vm_compute in Yuf getter.
Local Example point_table:forallb(Qax.YaG writer_point(in_list point_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example point_getter:Qax.excludes_site writer_point(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_table:forallb(fun d=>negb(in_list point_reach(fst d))||keeps_key(strlit "empty_code_hash")(in_list point_reach)(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_hash_getter:keeps_key(strlit "empty_code_hash")(in_list point_reach)getter=true.
Proof. vm_compute;reflexivity. Qed.
Lemma getter_no_point {F}(s:state 64 F)u:code s=Yh ->reached getter s writer_commit u ->False.
Proof. intros C R;pose proof(Qax.YaU _ _ point_table getter s writer_commit u C point_getter R)as X;vm_compute in X;discriminate X. Qed.
Local Example writer_callees:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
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
assert(Address:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w off)])=Some(ValWord(hp+n2w off)%w))by exact(Ybe s _ hp(n2w off)Ptr).
destruct(YLG _ e s t None(hp+n2w off)%w W Address ltac:(change(dimword 64)with 18446744073709551616;lia)Width Run)as(G&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
constructor;[exact G|exact D|exact B| | | | |].
1-4:exact(Ybi _(Store(Op asm.Add[Var Local(strlit "a");Const(n2w off)])e)eq_refl _ _ _ Run Logic.I).
intros a H;apply Keep;unfold YlI;rewrite Off;lia.
Qed.
Definition copy_reach:=Eval vm_compute in Yuf(Yi guestFn_acct_copy).
Definition copy_allow f:=in_list copy_reach f||bool_decide(f=strlit "acct_copy").
Local Example Ykw7:forallb(Qax.YaG writer_point copy_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example copy_root:Qax.excludes_site writer_point copy_allow copy=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_no_point {F}(s:state 64 F)u:code s=Yh ->reached copy s writer_commit u ->False.
Proof. intros C R;pose proof(Qax.YaU _ _ Ykw7 copy s writer_commit u C copy_root R)as X;vm_compute in X;discriminate X. Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Theorem writer_to_commit {F}(s w:state 64 F)addr:mapped s ->Ya s(strlit "addr")addr ->amount_shaped s ->
(forall en loaded value,reached body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->reached body s writer_commit w ->exists en loaded value hp next,reached body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya w(strlit "addr")addr/\Ya w(strlit "a")hp/\fresh_output loaded w hp next/\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Amount Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter/\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs&Args&Lookup&_);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
destruct(QbI.Yd2 _ _ _ _ _ _ _ _(proj1 writer_callees)Lookup)as(x&E&Name& ->).
injection E as<-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b&ls&rt&En&In)|(b&ls&rt&value&loaded&En&ReadRun&Shape&Ret&AtCopy)].
{ destruct(Arg _ _ _ En)as(-> &_);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> &AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp&Heap&Align&Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var(strlit "a")value(set_locals(locals s)loaded)))by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var(strlit "a")value(set_locals(locals s)loaded))in*.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied&Copy&Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(Ydd2 before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yz)with 2952790016 in Limit;lia).
assert(Shaped:amount_shaped copied).
{ destruct Amount as(Am&Ha&Em).
split;[|split];intros x0 W.
- rewrite(Ybi(strlit "amount")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Am x0 W).
- rewrite(Ybi(strlit "h")copy eq_refl _ _ _ Copy Logic.I)in W.
unfold before in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W;exact(Ha x0 W).
- rewrite NamesCopy,FLOOKUP_UPDATE in W;cbn[set_var set_locals globals]in W.
apply(Em x0);rewrite<-W;symmetry.
exact(Yar(strlit "empty_code_hash")(in_list point_reach)empty_hash_table(getter,set_locals ls(dec_clock s))(proj1 Map)empty_hash_getter _ _ ReadRun). }
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Shaped Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybi(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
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
Context(cacheTag:YgB).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variables(T:prog 64)(reach:list funname)(unique:prog 64->bool).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qax.excludes_site YkX(no_destroy reach)body=true.
Hypothesis YjUi:forallb(Qax.YaG other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qax.excludes_site other_commit(in_list reach)body=true.
Theorem attempt_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yeo d ->reached Yeo d body s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->late_run lower body s ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->cheap_destroys body s.
Proof.
intros D boot builder Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(YP _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yeo d p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC boot))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH Ys1 Yeo=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3n input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y5G input ctxt initial k d D Root)as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiTp input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiKN s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached body s(Yi guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\Ydu cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(late_reached _ _ _ _ _ Late At _ _ Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya4 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Yb8 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0x input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZd input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
pose proof(YiKN g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ YeW g bs ca \/Ye6 g tx 8 20 ca/\Ye6 g bs 72 20 ca).
{ destruct(Ywn bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Yf5 g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(YoS g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(YiTn input ctxt initial k lower Yeo d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items ca val ws item kb
D Origin Map Root(Yn _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Ych s g z bs tx(YdX s s g bs tx E(Yjd s bs tx))
(Y7x input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaU _ _ YjUi body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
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
pose proof(Yse z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yxy z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yal _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(Yal _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiTp input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Ych s z u bs tx Snap(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:Ydu cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YKH cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(ReadTx:YoB tx ca \/Ycb u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
assert(Gap:YtZ log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YV in*;tauto. }
destruct(Yla u ws bs item(proj1 Cache)Placed)as(Base&Span).
pose proof(commit_cheap_destroys boot u bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)inner ws item kb ca
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YLg _ _ _ _ _ _ _ Ku))as Cheap.
exact Cheap.
Qed.
Theorem indexed_writer_destroys sel ws kb input ctxt initial k d(s:S)ca lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
Yba boot ws ->w2n(YE bs)+64<=w2n log ->let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d body s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped s ->amount_shaped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->late_run lower body s ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->cheap_destroys body s.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M Amount I Addr K J Floor Late Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yh)as C.
destruct dispatch_after_init_checked as(Closed&Base&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Root)as(q&st&Q&Init&From).
pose proof(Yc4 Yd4 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(attempt_writer_destroys sel ws kb input ctxt initial k st s ca lower bs pl rows n bo arr tx log buf msg fence first
D Init(Yn _ _ _ _ _ _ From Rd)U P M Amount I Addr K J Floor Late Seed).
Qed.
End Pinned.
End Qli.
Module QdMy.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 Qd8 QPC Q1B QY3 Q0Q QgT QeQ QjS Qbh.
Import QVV QdJX.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
 
Definition Ykw8(p:prog 64):bool:=match p with panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")|_=>false end.
Definition Ykw9(f:mlstring):bool:=negb(existsb(fun g=>bool_decide(f=strlit g))
["process_withdrawals";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"run_attempt";"main";"verify_stateless_new_payload";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"]).
Example inc_scope:List.forallb(YaG Ykw8 Ykw9)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrest:=match wb with Seq _ q=>q|_=>panLang.Skip end.
Example wb_shape:wb=Seq Qc2.fresh_tx_call wrest.
Proof. reflexivity. Qed.
Definition wtail:=Seq withdrawal_merge(panLang.Return(panLang.Const(n2w 0))).
Example wrest_shape:exists e1 e2,wrest=Dec(strlit "nwd")One e1(Dec(strlit "wd")One e2(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(While withdrawal_guard withdrawal_iteration)wtail))) /\
e1=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]) /\e2=panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]).
Proof. do 2 eexists;repeat split;reflexivity. Qed.
Example inc_free:excludes_site Ykw8 Ykw9 Qc2.fresh_tx_call=true/\
excludes_site Ykw8 Ykw9(While withdrawal_guard withdrawal_iteration)=true/\excludes_site Ykw8 Ykw9(Yi guestFn_incorporate_tx_into_block)=true/\Ykw8 withdrawal_merge=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Lemma no_inc {F}(s u:state 64 F)p:code s=Yh ->excludes_site Ykw8 Ykw9 p=true ->reached p s withdrawal_merge u ->False.
Proof. intros C E R;pose proof(YaU _ _ inc_scope p s _ u C E R)as Bad;rewrite(proj2(proj2(proj2 inc_free)))in Bad;discriminate Bad. Qed.
Lemma YkwA:FLOOKUP Yh(strlit "incorporate_tx_into_block")=Some([],(Yi guestFn_incorporate_tx_into_block,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkwB {F}(s u:state 64 F):code s=Yh ->reached wtail s withdrawal_merge u ->u=s.
Proof.
intros C R;destruct(seq_head _ _ _ _ _ R)as[(E&_)|[In|(t&E&Later)]].
- discriminate E.
- destruct(YR8 _ _ _ _ _ In)as[(_&E)|(b&ls&rt& (vs&A&L&T) &Deep)];[exact E|exfalso].
rewrite C in L;unfold lookup_code in L;rewrite YkwA in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
refine(no_inc _ _ _ _(proj1(proj2(proj2 inc_free)))Deep);exact C.
- exfalso;refine(no_inc _ _ _(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root(Seq withdrawal_merge panLang.Skip)s) (seq_right_run _ _ _ _ E)))_ Later);vm_compute;reflexivity.
Qed.
Theorem YkwC input ctxt s0 k u lower bo arr pl rows n bs cell nibu en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yi1 u ->reached Yi1 u withdrawal_merge en ->lower<=clock en ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaH=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->w2n bs+80<=w2n(YE bs) ->YbR u bo arr pl rows n bs cell ->exists s idx w buf pins directory floor,reached QG.entry_call start wb s/\reached wb s withdrawal_merge en/\w_bs w=bs/\
withdrawal_tables en bo arr idx w/\system_builder_geometry en(w_bs w)(w_ts w)arr buf floor/\
Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
Ywl en(w_ts w)pins/\map fst pins=[24;32;48] /\
withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor/\
FLOOKUP(globals en)YaH=Some(ValWord nibu) /\w2n nibu+64<=floor/\w2n YG<=floor.
Proof.
intros D start U P AtCall Path Cut Pl CSp CellBs Nu NibC Spl NibPl BeforeKey CatU.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:lower<=clock u)by(pose proof(YaE _ _ _ _ Path);lia).
destruct(YSy YeaN Yi1 start u lower withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
destruct(YR8 _ _ _ _ _ Path)as[(E&_)|(pc&ls&sh& (vs&Args&Look&Tick) &R)];[discriminate E|].
change(extra.OPT_MMAP(eval u)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pl;rewrite Pl in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of R with reached _ ?st _ _=>set(s:=st)in*end.
assert(AtBody:reached Yi1 u wb s).
{ eapply reached_child;[apply reached_root|econstructor;exists[ValWord pl];split;[cbn[extra.OPT_MMAP eval];rewrite Pl;reflexivity|split;[exact Look|exact Tick]]]. }
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyU u s bo arr pl rows n bs cell Mu eq_refl CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Pls:Ya s(strlit "pl")pl)by reflexivity.
assert(Csx:code s=Yh)by exact(proj1 Mu).
pose proof(R:reached wb s withdrawal_merge en)as Way;rewrite wb_shape in Way.
destruct(seq_head _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|exfalso;exact(no_inc _ _ _ Csx(proj1 inc_free)In)|].
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(CutM:lower<=clock mid)by(pose proof(YaE _ _ _ _ Rest);lia).
assert(Cut0':lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ New);lia).
destruct(Yg2C start s mid lower bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtW start s mid lower M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhL _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
 
assert(Key:w_buf w=YE bs).
{ assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct withdrawal_key_checks as(BadW&Kw).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init BadW AtCall)as(q&st&K&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs' &Bs' &Sk').
pose proof(YP _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
destruct sys_cut_checks as(_&Kt&Ball&_).
assert(Bu:FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs'))by(rewrite(proj2(Yal _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs').
assert(Su:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs')))by(rewrite(proj2(Yal _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk').
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bu in Bs;injection Bs as ->.
pose proof(Yn _ _ _ _ _ _ AtBody At)as Rum.
pose proof(proj2(Yal _ _ Tall _ _ _ _(proj1 Mu)Kw Rum))as Km.
rewrite SkW,Su in Km;injection Km as E;exact E. }
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(YkZU _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&G1&Rest1)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ At G1)as A1.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(YkZU _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&G2&Rest2)];[discriminate E|].
pose proof(reached_child _ _ _ _ _ _ A1 G2)as A2.
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(YkZU _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&G3&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
pose proof(reached_child _ _ _ _ _ _ A2 G3)as A3.
match type of Rest3 with reached _ ?st _ _=>set(b:=st)in*end.
assert(Cbx:code b=Yh)by exact(YP _ _ Csx _ _ A3).
destruct(seq_head _ _ _ _ _ Rest3)as[(E&_)|[In|(en' &Loop&Later)]];[discriminate E|exfalso;exact(no_inc _ _ _ Cbx(proj1(proj2 inc_free))In)|].
assert(Cex:code en'=Yh)by exact(YP _ _ Cbx _ _(reached_child _ _ _ _ _ _(reached_root(Seq(While withdrawal_guard withdrawal_iteration)panLang.Skip)b) (seq_right_run _ _ _ _ Loop))).
pose proof(YkwB _ _ Cex Later)as<-.
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAH mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8h input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
pose proof(Yn _ _ _ _ _ _ AtBody BodyLoop)as LocalLoop.
assert(Before:w2n cell+8<=w2n(w_bs w))by(rewrite<-Eq;exact CellBs).
assert(NibB:FLOOKUP(globals b)YaH=Some(ValWord nibu))by(rewrite(proj2(Yal _ _(proj1 nibble_key_checked)Yi1 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)LocalLoop));exact Nu).
destruct(YeG1 start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base Fresh U P Cut0' New Src Bs InputIndex Dir Views HeapFloor(proj2 FloorRange)BufName CellBs SkEnd BRegion CellRegion BufRegion SkRegion)as(tx&log&Start&J0&Align&ArrB&Fit&Group&Catalog).
pose proof Group as(h&old&fresh&_&_&_&_&_&_&Ts0&_).
pose proof W as(h0&aa&dd&ee&_&_&_&_&Jw&_&_&Tw&_).
rewrite Tw in Ts0;injection Ts0 as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite(Yar _ _ Fixed(_,s)(YP _ _(proj1 M)_ _ Fresh)(eq_refl:keeps_key(strlit "journal")Ydm Qc2.fresh_tx_call=true)_ _ New);exact J0).
rewrite Jw in J1;injection J1 as<-.
rewrite Eq in Group,Catalog,SkEnd,Key.
assert(MidIndex:YEh mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer keybuf)keybuf).
{ destruct Catalog as(top&more&rs&zs&_&_&I&_).
exact(YeDl mid(w_bs w)pl rows n bo arr(w_ts w) (w_log w) (BuilderKeyBuffer keybuf)keybuf more rs zs I). }
assert(Initial:Yg1z b bo arr idx w pl rows n keybuf cell directory floor).
{ apply(Y45 bo arr idx w pl rows n keybuf cell directory floor mid b eq_refl).
exact(conj(conj W(conj Group MidIndex))Catalog). }
pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&LogEnd&OutEnd&ArrBeforeTx&_).
assert(MergeSite:reached wb s withdrawal_merge en)by exact R.
pose proof(Yn _ _ _ _ _ _ AtBody MergeSite)as CallerMerge.
pose proof Cut as LoopCut.
assert(Complete:Yg1z en bo arr idx w pl rows n keybuf cell directory floor).
{ exact(Yg2N bo arr idx w pl rows n keybuf cell directory floor
ltac:(lia)Before Fit ltac:(lia)ltac:(lia)input ctxt s0 k out rows(w2n n)lower D Out Order Rlow ltac:(now rewrite<-Eq)Nlim U P b en 0 Here
Initial Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
assert(We:Yg1t suffix stop en bo arr idx w).
{ apply(Yg2A suffix stop input ctxt s0 k out bo arr idx w rows(w2n n)lower D Out Order Rlow ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb Passive)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)Loop LoopCut). }
pose proof(proj2 We)as(_&_&_&Source&_).
destruct(Ye6b en w suffix stop Source)as(pins&Offsets&Pin).
assert(Nib0:FLOOKUP(globals en)YaH=Some(ValWord nibu))by(rewrite(proj2(Yal _ _(proj1 nibble_key_checked)Yi1 u _ _(proj1 Mu)ltac:(vm_compute;reflexivity)CallerMerge));exact Nu).
pose proof Complete as((Wen& (Gen&_)) &Cen).
assert(MergeKey:FLOOKUP(globals en)YbC=Some(ValWord keybuf))by(rewrite(YeCr s en _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))MergeSite);exact BufName).
destruct(Y9a en bo arr idx w Wen(YNP input ctxt s0 k s _ en D(Yn _ _ _ _ _ _ Out Site)MergeSite))as(KeyId&KeyLow&KeyEnd).
assert(Geo:system_builder_geometry en(w_bs w)(w_ts w)arr keybuf floor)by(constructor;[exact MergeKey|exact(conj KeyLow KeyEnd)|exact SkEnd|exact ArrB|exact Align|exact Fit|lia]).
exists s,idx,w,keybuf,pins,directory,floor.
split;[exact(Yn _ _ _ _ _ _ Out Site)|split;[exact R|split;[exact(eq_sym Eq)|]]].
refine(conj Wen(conj Geo(conj Gen(conj Pin(conj Offsets(conj Cen(conj Nib0(conj _ _))))))));lia.
Qed.
End QdMy.
Module QdMz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qav QZq QY9 Qxz QLz Qcy QX8 Q0T QTq QWW QWK QXn Qjg Qii QeE QdR QbN Qck Qjw QDP Qai Qag QvJ Qah Qa7 QgV Qaui QT7 QHq Qar.
Import alignment.
Import Qaum Qig Qdh Qfd Qep Qd8 Qhz QTx.
Theorem YkwD input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x index_body u ->
(forall aw,Ya x(strlit "aw")aw ->Yj x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya1 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl u(w_ts w)pins ->YqP u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcM u hp directory segments records zones ->YlB u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->Ycx segments records zones buf 64 ->Ywb directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->exists top more,w2n hp<=w2n top/\Ypc hp segments records zones more records zones/\
Ya1 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\
YqP z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones/\
YcM z top directory more records zones/\
YlB z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones/\
(forall a,YE7(w_ts w)cell pins a ->memory z a=memory u a) /\
YLj u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(Yn _ _ _ _ _ _ It Visit)as Site.
pose proof(Yn _ _ _ _ _ _ B Site)as Hit;pose proof(Yn _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ Cs _ _ Root)as Ce;pose proof(YP _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)YbC=Some(ValWord buf)).
{ rewrite(YeCr body u _ Ce Full),<-(YeCr body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaH Ys1 Ybm=true)Hit));exact Nib. }
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(YeFD input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val
hp directory segments records zones floor D(Yn _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin
Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
exact(YeDN start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
-
exact Cut.
Qed.
End QdMz.
Module QdN0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX QRX.
Open Scope N_scope.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qb3 Qgr QiS Qeb QDP.
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QJR QsV QnK QNl.
Import SourceSemantics.
Import QY1 Qog QVh QY8 QiQ Qcy Qgc Qgn Qai Qan Qcz Qaj QaV.
Local Abbreviation index_body:=(Yi guestFn_idx_start_account).
Import Qav QZq QY9 Qxz QLz Qcy QX8 QTq QWW QWK QXn Qjg Qii QeE QdR QbN Qck Qjw QDP Qai Qag QvJ Qah Qa7 QT7 QE3 QgV QE2 Q1e QHq Qar QUK Qew Q0S QB8 QyY Q0D QMm Q0T.
Import alignment.
Import Qvj Q0i Q1g QTx Q1h QOE Qb9 Qcj QXQ Qaz QkB Qdh Qfd Qhz Qep Qd8 Qig.
Import Qjm QjO Qc5 QN QT QJ Qaf Qax QU Qaa QY Qbj Qaqi QXA QaH Qak Qbw QarW QMm QdR Qbe Qda QXK Qarb QaQ QaW QDP Qaq QZ QaB Qay Qag QgV QE2 Q7I QaY QaN Qg5 QlZ Qjw QGn Qck Qac QyY Q0D QE3 QTq Qds Qou Qew QB8 Qfw Qez QdJa QdMz.
Open Scope N_scope.
Lemma YkwE {F} lower root(s:state 64 F)P:code s=Yh ->Yka1 lower root s P(Ywh YQo) ->Yka1 lower root s P account_scan_writer.
Proof.
intros C Updates f vs cmd ls rt Allowed Lookup en fin val Visit Ev Cut Live.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Reader|Writer].
2:{ exact(Updates f vs cmd ls rt Writer Lookup en fin val Visit Ev Cut Live). }
unfold Ywh in Reader;apply existsb_exists in Reader as(name&In&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In name[strlit "htab_item";strlit "memeq";strlit "u256_eq"])in In.
assert(Same:Yl fin=Yl en);[|rewrite Same;exact Live].
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yi guestFn_htab_item);exact(YHK(Yi guestFn_htab_item)eq_refl en fin _(YP _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yi guestFn_memeq);exact(Y09 en fin _(YP _ _ C _ _ Visit)Ev).
- lookup_merge_table_body Lookup(Yi guestFn_u256_eq);exact(YHK(Yi guestFn_u256_eq)eq_refl en fin _(YP _ _ C _ _ Visit)Ev).
Qed.
Theorem YkwF input ctxt s0 k body en b first mid w pl rows n bo arr idx buf cell pins nib lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_withdrawals)body ->reached(Yi guestFn_process_withdrawals)body Ybm en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached Ybm en YbB b ->Yl b=Yl en ->reached YbB b(While outer_guard Ydk)first ->Yl first=Yl b ->evaluate(While outer_guard Ydk,first)=(None,mid) ->lower<=clock mid ->Ya1 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Ywl en(w_ts w)pins ->withdrawal_scan_catalog en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->YpO mid/\
Ya1 mid(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P B B0 Here Entry Loop Cut Group Pin Catalog NibFloor SpongeFloor.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YP _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YP _ _ C _ _ B)as Cb.
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybn en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yx item))by(change(Yan(Yl b)tx 16(Yx item));rewrite B0;exact Slot).
assert(Peer:YTb en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yl(Yl x)=Yl x)by(intros[];reflexivity).
destruct(Y9a en bo arr idx w W(YNP input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya1 y bs pl rows n bo arr tx log builder/\Ywl y tx pins/\
YTb y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\
withdrawal_scan_catalog y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yl first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
exact(withdrawal_scan_catalog_frame en(Yl en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:timed_frame lower YbB b Q Ydk).
{ intros x out r It Body Good Time Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ pose proof(YeDJ b x tx(Yx item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YP _ _ Cb _ _ It)as Cx.
refine(checked_timed_frame lower Ydk x Q Cx(fun _=>false)account_scan_writer(YkwE lower _ x Q Cx _)ltac:(intros q X;discriminate X)Ydk ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Time Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run WriterTime(Gu&Pu&Present&Cell&Current).
unfold Ywh in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(Yn _ _ _ _ _ _ It Visit)as Under.
destruct(withdrawal_scan_catalog_frame(Yl u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\Ypc h parts records zones more rs zs/\
YcM result top directory more rs zs/\YlB result top bs pl rows n bo arr tx log builder more rs zs/\
Ya1 result bs pl rows n bo arr tx log builder/\
YqP result bs pl rows n bo arr tx log builder buf more rs zs/\
(forall a,YE7 tx cell pins a ->memory result a=memory u a) /\YLj u result bs pl rows n bo arr tx log builder).
{ destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yi guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YNP input ctxt s0 k body _ u D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeDv u result h directory parts records zones bs pl rows n bo arr tx log builder buf v
Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeDW input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(YeDl u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yi guestFn_idx_start_account).
destruct(YkwD input ctxt s0 k body en w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor
D Root At W KB Arr Align Hi Floor Before Nib NL Off U P WriterTime B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;exact(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep Write))))))).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YQo map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Ys0).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yi guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yi guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yi guestFn_add_code_change)|lookup_merge_table_body Lookup(Yi guestFn_bal_remove_change)];cbn[Ys0 List.In];tauto. }
refine(YeEw start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v
M(Yae _ _ _ D)ToMerge Floor Before Off Names Lookup B Under Run Gu Iu Pu Dir Snapshot BlockOwned TxOwned CellOwned _).
intros key Key.
refine(YeFV start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M)
(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X Y All Member SlotQ WidthQ.
assert(EqAddr:Yx q=Yx item).
{ pose proof(proj1 Px)as SlotI;change(Yj x tx 16=Word(Yx item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeBy x h0 bs pl rows n bo arr tx log builder xs ys item Px X Y All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Ya8 x h0 h0 q item(YaQ x h0 q Qready)
(YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write).
split;[exact GroupResult|split;[exact(Ye6a u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
apply(withdrawal_scan_catalog_frame result(Yl result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeBl h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|].
exact(YeFW h parts records zones more rs zs bs tx buf cell Progress
ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(timed_frame_loop lower YbB b Q outer_guard Ydk Step first mid None Here Loop Logic.I Cut Start)as Out.
destruct Out as(Gm&Pins&_&Value&_).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:YpO mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
exact(conj Empty Gm).
Qed.
End QdN0.
Module QdN1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ QaE QJ Qaa Qaf Qax Qao Qcl Qbi QG Qam QbN Qck Qi9 Qjw QlZ QgV QE2 Q7I QAm QU QcP QaT Qac QdJX QdJj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Ltac Yh1 H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZU _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkwG {F}(inc st:state 64 F):code inc=Yh ->reached Ybm inc Ytg st ->exists b first z outer,reached Ybm inc YbB b/\
Yl b=Yl inc/\reached YbB b(While outer_guard Ydk)first/\Yl first=Yl b/\
evaluate(While outer_guard Ydk,first)=(None,z) /\eval z Ye8A=Some outer/\st=set_var(strlit "outer")outer z/\reached YbB b YbJ z.
Proof.
intros Ci Path;destruct site_marks as(_&N1&N2).
destruct(YR8 _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ytg=Ybm)in E;rewrite<-E in N1;rewrite prep_marked in N1;discriminate N1. }
assert(E1:body=Yi guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yh)by exact Ci.
destruct incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybm inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybm inc YbB b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkZX t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YR8 _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ytg=YbB)in E;rewrite<-E in N2;rewrite prep_marked in N2;discriminate N2. }
assert(E2:body2=Yi guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbB b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct builder_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yh1 In4 Enter2. Yh1 In4 Enter2. Yh1 In4 Enter2. Yh1 In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yh)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkZX _ _ _ Cf YkZW In5). }
destruct(YkZU _ _ _ _ _ _ _ In5)as[(E&_)|(outer&Vo&_&In6)].
{ pose proof prep_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
assert(Cz:code z=Yh)by exact(none_code _ _ _ Cf Ez).
assert(Same:st=set_var(strlit "outer")outer z).
{ destruct prep_split as(e&r&Sp&Xr);rewrite Sp in In6.
destruct(seq_head _ _ _ _ _ In6)as[(_&E)|[In7|(w&Ew&In7)]].
- exact E.
- destruct(YkZV _ _ _ _ _ _ In7)as[E _];discriminate E.
- exfalso;rewrite<-Sp in In7;exact(YkZX _ _ _(none_code _(set_var(strlit "outer")outer z)_ Cz Ew)Xr In7). }
exists b,first,z,outer;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split;[exact Vo|split;[exact Same|refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2]]]]]]].
Qed.
Local Ltac scan_step H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in
destruct(YkZU _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YkwH {F}(inc st:state 64 F):code inc=Yh ->reached Ybm inc Ygm st ->exists b first z,reached Ybm inc YbB b/\
Yl b=Yl inc/\reached YbB b(While outer_guard Ydk)first/\Yl first=Yl b/\
evaluate(While outer_guard Ydk,first)=(None,z) /\reached YbB b YbJ z/\reached YbJ z Ygm st.
Proof.
intros Ci Path;destruct scan_site_marks as(_&N1&N2).
destruct(YR8 _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ygm=Ybm)in E;rewrite<-E in N1;rewrite scan_marked in N1;discriminate N1. }
assert(E1:body=Yi guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yh)by exact Ci.
destruct scan_incorporation_split as(q&Sq&Xq).
assert(Enter:reached Ybm inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached Ybm inc YbB b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkaF t st q(none_code _ _ _ Cb Et)Xq Later). }
destruct(YR8 _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ygm=YbB)in E;rewrite<-E in N2;rewrite scan_marked in N2;discriminate N2. }
assert(E2:body2=Yi guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached YbB b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct scan_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2. scan_step In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yl first=Yl b)by reflexivity.
assert(Cf:code first=Yh)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof scan_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkaF _ _ _ Cf scan_loop_scope In5). }
exists b,first,z;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact In5.
Qed.
End QdN1.
Module QdN2.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE.
Import QL7 Q0G SiteTracker QdEr.
Import QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 Qd8 QPC Q1B QY3 Q0Q QgT QeQ QjS Qbh.
Import QVV QdJX.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdGO QdEs Qj6 QdMy QdN0 QdJj QE2 QdN1 Qaa QCa Qdt QbN Qck Qjw Qb1 Qq9 QdGC Qao QgV QGn QMm QdFD QNl.
Local Opaque evaluate.
Theorem YkwI input ctxt s0 k high u inc b first mid:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->YfQ start(high+1) ->reached QG.entry_call start wb u ->reached wb u Ybm inc ->reached Ybm inc YbB b ->Yl b=Yl inc ->reached YbB b(While outer_guard Ydk)first ->Yl first=Yl b ->evaluate(While outer_guard Ydk,first)=(None,mid) ->high+1<=clock mid ->YpO mid/\ exists bs pl rows n bo arr tx log builder,Ya1 mid bs pl rows n bo arr tx log builder.
Proof.
intros D start U0 P0 Seeds Txs At Path Build Frame Visit Entry Loop Cut.
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaE _ _ _ _ Visit)as T2;pose proof(YaE _ _ _ _ Build)as T3.
pose proof(YaE _ _ _ _ Path)as T4.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
destruct(YkF8 start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(YkAx bb(strlit "process_withdrawals")Yi1 caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(YaE _ _ _ _(Yac _ _ _ _ R1))as T5.
destruct(Yk8y input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk96 input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")Yi1 caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1&_&_&_&_&Sw&Low&Sp&_) &_)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached Yi1 caller wb(set_locals ls(dec_clock caller))).
{ unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(YkwC input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs(Yn _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)as(s&idx&w&buf&pins&directory&floor&Root&To&Eq&W& [KB _ _ Arr Al Hi _] &Group&Pin&Off&Catalog&Nib&NibFloor&SpongeFloor).
destruct(YkwF input ctxt s0 k s inc b first mid w pl rows n bo arr idx buf cell pins nib high directory floor
D Root To W KB Arr Al Hi Sw ltac:(rewrite Eq;exact Low)Nib NibC Off U0 P0 Build Frame Visit Entry Loop ltac:(lia)Group Pin Catalog NibFloor SpongeFloor)as(E&G).
split;[exact E|do 9 eexists;exact G].
Qed.
End QdN2.
Module QdN3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ QaE QJ Qaa Qaf Qax Qao Qcl Qbi QG Qam QbN Qck Qi9 Qjw QlZ QgV QE2 Q7I QAm QU QcP QaT Qac QdJX QdJj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdMy QdN1 QTq Qasc.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Example wd_prep_cut:forallb(cut_entry Ykw8 prep_mark Yxl)(functions guestAst)=true/\
Yfc Ykw8 prep_mark Yxl wb=true/\
Yfc Ykw8 prep_mark Yxl Ytg=false/\
YeY Ykw8 wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_scan_cut:forallb(cut_entry Ykw8 scan_mark Yxl)(functions guestAst)=true/\
Yfc Ykw8 scan_mark Yxl wb=true/\
Yfc Ykw8 scan_mark Yxl Ygm=false/\
YeY Ykw8 wb=[withdrawal_merge;withdrawal_merge;withdrawal_merge;withdrawal_merge].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QdN3.
Module QdN4.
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
Import Qjm QjO Qc5 QN QT QJ Qaf Qax QGn QU Qaa QY Qbj.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_merge_tx_into_block).
Import asm.
Import Qaqi QXA QaH QDP Qak Qbw QarW QMm Qfw QdR Qay Qbe Qda.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QXK Qarb QaQ QaW QDP Qaq QZ QaB Qay Qag QgV QE2 Q7I QaY QaN Qg5 QlZ Qjw QGn Qac QdJX QQ Qb1 QdJW QeE Qas Qbq Qb9 QaI Qa9 Qa3 Qdi.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e/\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yh evaluate.
Lemma YkwJ {F}(z:state 64 F)outer bs pl rows n bo arr tx log builder:YpO z ->Ya1 z bs pl rows n bo arr tx log builder ->eval z Ye8A=Some outer ->Ye7s(set_var(strlit "outer")outer z) (strlit "outer")0.
Proof.
intros M(hp&old&fresh&_&_&_&_&_&_&Ts&_&Rows&_& (Items&_) &_)V.
destruct(Ybn z tx tx_rows fresh(Build_record_table 32 20 24 8)Rows ltac:(cbn;tauto))as(pre&r&post&Is&Row).
assert(Rdy:YaB z hp r).
{ refine(proj1(Items r _));rewrite Is;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity. }
destruct Row as((_&Cell) &_).
destruct M as(tx0&tab&T0& (_&Sl) &Zero).
rewrite Ts in T0;injection T0 as<-.
change(Yj z tx 32=Word(Yx r))in Cell;rewrite Cell in Sl;injection Sl as<-.
destruct Rdy as(_&_&_&_&_&_&_&_&Cases).
assert(Slot:Yan z(Yx r)24(n2w 0)).
{ split;[|exact Zero]. destruct Cases as[(Lay&_)|(pos&next& (( (Lay&_) &_) &_))];destruct Lay as(_&_&_&_&_&_&_&_&_& (Dom&_) &_);exact Dom. }
assert(Out:outer=ValWord(Yx r)).
{ unfold Ye8A in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Cell;change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Cell in V;injection V as<-;reflexivity. }
subst outer;exists(Yx r),(n2w 0);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact Slot|vm_compute;exact(N.le_refl 0)].
Qed.
Lemma YkwK {F} (s t:state 64 F)g p q:eval s g=Some(ValWord(n2w 0)) ->reached(While g p)s q t ->q=While g p.
Proof.
intros Zero Path. enough(q=While g p/\ t=s)by tauto.
induction Path as[|a v c u Path IH Step];[auto|].
destruct IH as[-> ->];inversion Step;subst;match goal with H:eval s g=Some(ValWord ?w) |- _=>first[constr_eq H Zero;fail 1|rewrite Zero in H;injection H as<-;contradiction]end.
Qed.
Lemma YkwL {F}(s t:state 64 F):YpO s ->reached YbJ s Ygm t ->False.
Proof.
intros(tx&tab&Ts&Slot&Count)Run;rewrite storage_tail_shape in Run.
destruct(YkZU _ _ _ _ _ _ _ Run)as[(E&_)|(v&Read&_&Prep)];[discriminate E|].
change(eval s(field_load "ts" 32)=Some v)in Read;rewrite(Ye6M s "ts" tx 32 tab Ts Slot)in Read;injection Read as<-.
rewrite prep_shape in Prep.
destruct(seq_head _ _ _ _ _ Prep)as[(E&_)|[At|(mid&AssignCap&Tail)]];[discriminate E|apply YkZV in At as(E&_);discriminate E|].
rewrite evaluate_eqn in AssignCap;cbn[Ye85 evaluate_body]in AssignCap.
lazymatch type of AssignCap with context[eval ?st ?exp]=>destruct(eval st exp)as[c|]eqn:LoadedValue;[|discriminate AssignCap];assert(O:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
unfold Ye84 in LoadedValue;cbn[eval]in LoadedValue;rewrite(Ybe _ _ _(n2w 24)O)in LoadedValue.
change(mem_load One(tab+n2w 24)%w(memaddrs s)(memory s)(structs s)=Some c)in LoadedValue.
cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as<-|discriminate AssignCap].
destruct(seq_head _ _ _ _ _ Tail)as[(E&_)|[At|(last&Reset&Finish)]];[discriminate E|apply YkZV in At as(E&_);discriminate E|].
destruct(seq_head _ _ _ _ _ Finish)as[(E&_)|[At|(x&_&End)]];[discriminate E| |apply from_return_only in End as(E&_);discriminate E].
assert(Zero:eval last outer_guard=Some(ValWord(n2w 0))).
{ rewrite evaluate_eqn in Reset;cbn[Ye86 evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _)in Reset;[injection Reset as<-|discriminate Reset].
cbn[outer_guard QasB.Ye7l eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(YkwK _ _ _ _ _ Zero At)as Eq;discriminate Eq.
Qed.
End QdN4.
Module QdN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcL QT QN QQ QaE QJ Qaa Qaf Qax Qao Qcl Qbi QG Qam QbN Qck Qi9 Qjw QlZ QgV QE2 Q7I QAm QU QcP QaT Qac QdJX QdJj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdKy QdMy QTq Qasc QyY.
Import lemmas.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Definition wd_m(p:prog 64):bool:=match p with|Seq(panLang.Call _ f[panLang.Load _(Op _[Var Global g;panLang.Const k]);_])_=>bool_decide(f=strlit "htab_union_into" /\ g=strlit "bs" /\ k=n2w 24)
|_=>false end.
Definition wd_sub f:=negb(bool_decide(f=strlit "merge_tx_into_block")) &&negb(bool_decide(f=strlit "incorporate_tx_into_block")) &&Ykw9 f.
Example wd_merge_cut:forallb(cut_entry Ykw8 wd_m wd_sub)(functions guestAst)=true/\
Yfc Ykw8 wd_m wd_sub wb=true/\
Yfc Ykw8 wd_m wd_sub merge_program=false/\
forallb(YaG wd_m wd_sub)(functions guestAst)=true/\
excludes_site wd_m wd_sub YbB=true.
Proof. repeat split;vm_compute;reflexivity. Qed.
Import QqF.
Example YkwM:exists left right,merge_program=Seq left right/\excludes_site wd_m wd_sub left=true/\excludes_site wd_m wd_sub right=true.
Proof. do 2 eexists;split;[reflexivity|vm_compute;split;reflexivity]. Qed.
Theorem YkwN {F}(inc st:state 64 F):code inc=Yh ->reached Ybm inc merge_program st ->exists b t,reached Ybm inc YbB b/\
Yl b=Yl inc/\evaluate(YbB,b)=(None,t) /\
Yl st=Yl t/\clock st<=clock t.
Proof.
intros Ci Path;destruct wd_merge_cut as(_&_&_&Closed&No).
destruct(YR8 _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)];[discriminate E|].
assert(E1:body=Yi guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yh)by exact Ci.
assert(Enter:reached Ybm inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,incorporation_body_exact in In2,Enter.
assert(Build:reached Ybm inc YbB b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
assert(Mark:wd_m merge_program=true)by reflexivity.
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
- rewrite E in Mark;discriminate Mark.
- pose proof(YaU _ _ Closed _ _ _ _ Cb No In3);congruence.
- exists b,t;split;[exact Build|split;[reflexivity|split;[exact Et|]]].
pose proof(none_code _ _ _ Cb Et)as Ct.
destruct(seq_head _ _ _ _ _ Later)as[(E&_)|[Next|(last&El&End)]].
+rewrite E in Mark;discriminate Mark.
+destruct(YR8 _ _ _ _ _ Next)as[(E&_)|(p&ls' &rt' & (vals&_&Look&_) &Edge)];[discriminate E|].
assert(Ep:p=merge_program).
{ unfold lookup_code in Look;rewrite Ct,merge_root_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _;reflexivity|discriminate Look]. }
assert(Ce:code(set_locals ls'(dec_clock t))=Yh)by exact Ct.
destruct YkwM as(l&r&Eq&X&Y).
rewrite Ep in Edge;rewrite Eq in Edge at 1.
destruct(seq_head _ _ _ _ _ Edge)as[(_& ->)|[Left|(m&Run&Right)]].
*split;[reflexivity|cbn[set_locals dec_clock set_clock clock];lia].
*pose proof(YaU _ _ Closed _ _ _ _ Ce X Left);congruence.
*pose proof(YaU _ _ Closed _ _ _ _(none_code _ _ _ Ce Run)Y Right);congruence.
+pose proof(YaU _ _ Closed(panLang.Return(panLang.Const(n2w 0)))_ _ _(none_code _ _ _ Ct El)eq_refl End);congruence.
Qed.
End QdN5.
Module QdN6.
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
Import Qjm QjO Qc5 QN QT QJ Qaf Qax QGn QU Qaa QY Qbj.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_merge_tx_into_block).
Import asm.
Import Qaqi QXA QaH QDP Qak Qbw QarW QMm Qfw QdR Qay Qbe Qda.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QXK Qarb QaQ QaW QDP Qaq QZ QaB Qay Qag QgV QE2 Q7I QaY QaN Qg5 QlZ Qjw QGn Qac QdJX QQ Qb1 QdJW QeE Qas Qbq Qb9 QaI Qa9 Qa3 Qdi.
Lemma from_return_only {F}(s t:state 64 F)e q:reached(panLang.Return e)s q t ->q=panLang.Return e/\ t=s.
Proof. intro R;induction R as[|a v q w R IH Step];[auto|destruct IH as[-> ->];inversion Step]. Qed.
Local Opaque Yh evaluate.
Import Qvv Qaz QgF Qbs Qcm QaI Qcq Qf0 Q3e.
 
Definition YkwO(bs:word 64):word 64:=n2w(w2n(YE bs)-64).
Theorem YkwP {F}(s:state 64 F)bs pl rows n bo arr tx log builder:Ya1 s bs pl rows n bo arr tx log builder ->exists hp old fresh,YhE s hp(Ydo(Ybq bs pl rows n log bo arr builder tx)tx)bs tx(YkwO bs)old fresh/\ List.Forall2(YaR s tx)tx_rows fresh/\
(forall r,List.In r fresh ->YaB s hp r).
Proof.
intros(hp&old&fresh&Ptr&Al&Lim&_&_&Bs&Ts&Old&Tx&Nd&Group&Fit).
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx)in*.
assert(Key:owns(YE bs)64)by(left;right;right;right;left;left;left;split;reflexivity).
destruct(Fit _ _ Key)as(Lo&_&Hi).
assert(End:w2n(YkwO bs)+128=w2n(YE bs)+64).
{ unfold YkwO;rewrite w2n_n2w,N.mod_small;[lia|change(w2n(YE bs)-64<2^64);pose proof(w2n_lt(YE bs))as Bound;change(w2n(YE bs)<2^64)in Bound;lia]. }
exists hp,old,fresh;split.
2:{ split;[exact Tx|intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_intror R))))]. }
unfold YhE;split;[exact Ptr|];split;[exact Al|];split;[exact Lim|];split;[exact Bs|];split;[exact Ts|];split;[exact Old|].
split.
- intros spec In;destruct(Ybn s tx tx_rows fresh spec Tx In)as(pre&r&post&Is&Row).
exists r;split;[rewrite Is;apply List.in_or_app;right;left;reflexivity|exact Row].
- split;[intros r R;apply(proj1(proj1 Group r(List.in_or_app _ _ _(or_introl R))))|].
split;[exact(Y4k s hp owns _ Group)|];split;[exact Nd|];split.
+intros q In b len c k(-> & ->)Seg;unfold Yc6;rewrite End.
replace(w2n(YE bs)+64-w2n(YE bs))with 64 by lia.
exact(proj2(proj1 Group q In)_ _ _ _ Key Seg).
+split;[exact Fit|];split;[exact Lo|];split;[lia|];split;[lia|].
split;[left;left|right];split;reflexivity.
Qed.
End QdN6.
Module QdN7.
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
Import Qjm QjO Qc5 QN QT QJ Qaf Qax QGn QU Qaa QY Qbj.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_merge_tx_into_block).
Import asm.
Import Qaqi QXA QaH QDP Qak Qbw QMm QdKy.
Definition YkwQ(p:prog 64):bool:=match p with|Dec k _(panLang.Load One(Op _[Var Local j;_]))_=>bool_decide(k=strlit "cap" /\j=strlit "outer")
|_=>false end.
Example outer_cap_closed:forallb(YaG YkwQ Ye1m)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Selected.
Variable site:prog 64.
Hypothesis selected:YkwQ site=true.
Lemma YkwR {F}(s dest:state 64 F)p q:reached(Seq p q)s site dest ->code s=Yh ->excludes_site YkwQ Ye1m p=true ->exists t,reached(Seq p q)s q t/\reached q t site dest.
Proof.
intros R C Closed;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[exfalso;pose proof selected as Mark;rewrite<-Bad in Mark;discriminate Mark|].
inversion E;subst.
- pose proof(YaU _ _ outer_cap_closed _ _ _ _ C Closed Rest)as Bad;rewrite selected in Bad;discriminate Bad.
- exists t;split;[eapply reached_child;[apply reached_root|exact E]|exact Rest].
Qed.
Lemma YkwS {F}(s dest:state 64 F)name sh e q:reached(Dec name sh e q)s site dest ->YkwQ(Dec name sh e q)=false ->exists v,eval s e=Some v/\reached q(set_var name v s)site dest.
Proof.
intros R No;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[exfalso;pose proof selected as Mark;rewrite<-Bad,No in Mark;discriminate Mark|].
inversion E;subst;eauto.
Qed.
Theorem YkwT {F}(s dest:state 64 F):code s=Yh ->(forall st,reached body s YSA st ->YpO st) ->site=merge_stage ->reached body s site dest ->forall cap,eval dest(panLang.Load One(Op asm.Add[Var Local(strlit "outer");panLang.Const(n2w 24)]))=Some cap ->cap=ValWord(n2w 0).
Proof.
intros C Zero Same R;assert(Start:reached body s body s)by(apply reached_root).
do 5(let middle:=fresh "middle" in destruct(YkwR _ _ _ _ R(YP _ _ C _ _ Start)eq_refl)as(middle&To&Rest);pose proof(Yn _ _ _ _ _ _ Start To)as Next;clear R To Start;rename Next into Start,Rest into R).
destruct(Zero _ Start)as(ts&tab&Ts&Slot&Count).
destruct(YkwS _ _ _ _ _ _ R eq_refl)as(v&Read&A).
lazymatch type of Start with reached _ _ _ ?st=>change(eval st(field_load "ts" 32)=Some v)in Read end.
rewrite(Ye6M _ "ts" ts 32 tab Ts Slot)in Read;injection Read as<-.
destruct(YkwS _ _ _ _ _ _ A eq_refl)as(b&_&B).
intros cap LoadedValue.
rewrite Same in B.
destruct(Ya2 _ _ _ _ B)as[(_& <-)|(piece&u&E&Into)].
2:{ exfalso;pose proof(reached_child _ _ _ _ _ _(reached_root _ _)E)as Visit.
assert(Cu:code u=Yh)by(eapply YP;[|exact Visit];exact(YP _ _ C _ _ Start)).
inversion E;subst;lazymatch type of Into with reached ?p _ _ _=>pose proof(YaU _ _ outer_cap_closed p _ _ _ Cu eq_refl Into)as Bad;discriminate Bad end. }
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with Ya ?st _ _=>change(mem_load One(tab+(n2w 24+n2w 0))%w(memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
reflexivity.
Qed.
End Selected.
Theorem YkwU {F}(s:state 64 F):code s=Yh ->(forall st,reached body s YSA st ->YpO st) ->outer_entries s 0.
Proof.
intros C Zero u v R Read;exists(n2w 0);split;[exact(YkwT merge_stage eq_refl s u C Zero eq_refl R v Read)|reflexivity].
Qed.
End QdN7.
Module QdN8.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpE Qmw Qb61 QoY QMX Qca QnD Qaq Qas QY Qae QJ Qaf QQ Qab Qaa Qai Qam QJP QbW Qac Qad QTk QiB QJp Qdw Qff Qb2 Qlo Qaz QfA QgF Qa4 Q7d QN QT Qxt Qqt QuR QP8 QjR Qc2 QD3 Qmr QwI Qd9 QaX Qlg Qda Qw1 QG Qbp QaM Qay Qbm QeC.
Import finite_map.
Import string.
Import mlstring.
Import QIL QaV Qbg Qav Qaj QSM Qlo Qa3 Qiv QyY QbN QoY Qck Qah QcD QNy QsS Qcj Qb9 Qb3 Qaq Qa9 Qbd Qaz QaH Qad QZ QaQ Qas Qb61 QgF QU QJ Qay Qew Qfw QdR.
Import alignment.
Import Qb64 QawB QWL QaI Qbe QNy QsS.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qip Qdk Ql6 QmK QeW Qg8 QkH QmM QmN QY QaH.
Import Qbm Qiw Qa0 Qol Qaq Qb3 QuP QvQ QXB QXj QaN5 Ql1 Qjm QfS QjY Qak Qde QV0 Qb65 QoX Qbq QBf QKR QaW Qag Qa7 Qc9 Qb64 QbA Qa3 Qas Qbd QaQ QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qvv Qb8s Qb8u Qb8v Qb8w Qb8t QawS QawP Q3x QXA QvQ QuP Qfw QbB QawN QawM QGA.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation Yqr:=(Yi guestFn_htab_get).
Import Qb8x Qb8y QmF Qo0 Qbz.
Import Qb8z.
Import Qb90 QMm QdCL QZ QarW.
Theorem YkwV {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec ow:mapped initial ->reached QG.entry_call initial(YAs off)s ->List.In bspec(block_rows++[YaF]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->YhE s hp owns bs ts arr old others ->(Yj s ts 32=panSem.Word ow/\Yj s ow 24=panSem.Word(n2w 0)) ->evaluate(YAs off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\YhE t h owns bs ts arr old' others/\(Yj t ts 32=panSem.Word ow/\Yj t ow 24=panSem.Word(n2w 0)).
Proof.
intros M At Ib Ob It Ot Wd Off T(Co&Zero)Run.
destruct(Yf56 initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
set(peers:=pre++post++others).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yx qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++YdD dst a::post);split;[exact G|split;[exact T2|]].
split;[rewrite(Yf4v s t hp owns bs ts arr old others peers ts 72 32 T OT ltac:(lia)Keep);exact Co|].
pose proof(YjyJ s hp qt(proj1(proj1 Grp qt(List.in_or_app _ _ _(or_intror Iqt)))))as(_&Bound).
rewrite<-Aqt in Zero|-*;unfold Yj in Zero|-*.
erewrite Keep;[exact Zero|right;exists qt;split;[unfold peers;rewrite !List.in_app_iff;tauto|exact(header_segment qt)]|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QdN7 QdKy Qbj Qax.
Theorem YkwW {F}(initial x:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial merge_program x ->YhE x hp owns bs ts arr old others ->YpO x ->outer_entries x 0.
Proof.
intros M A0 T0(ts' &ow&Ts' & (Dom&Ptr) &Zero).
pose proof T0 as(_&_&_&_&Ts&_);rewrite Ts in Ts';injection Ts' as<-.
assert(F0:Yj x ts 32=panSem.Word ow/\Yj x ow 24=panSem.Word(n2w 0))by auto.
apply YkwU;[exact(YP _ _(proj1 M)_ _ A0)|].
intros dest D0.
destruct(Ye6P _ _ _ _ D0(YP _ _(proj1 M)_ _ A0)eq_refl)as(u1&R1&To1&D1).
assert(V1:reached QG.entry_call initial(YAs 24)x)by(eapply reached_child;[exact A0|apply seq_left_run]).
destruct(YkwV initial _ _ _ owns bs ts arr _ others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)ow
M V1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(Yn _ _ _ _ _ _ A0 To1)as A1.
destruct(Ye6P _ _ _ _ D1(YP _ _(proj1 M)_ _ A1)eq_refl)as(u2&R2&To2&D2).
assert(V2:reached QG.entry_call initial(YAs 8)u1)by(eapply reached_child;[exact A1|apply seq_left_run]).
destruct(YkwV initial _ _ _ owns bs ts arr _ others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)ow
M V2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(Yn _ _ _ _ _ _ A1 To2)as A2.
destruct(Ye6P _ _ _ _ D2(YP _ _(proj1 M)_ _ A2)eq_refl)as(u3&R3&To3&D3).
assert(V3:reached QG.entry_call initial(YAs 40)u2)by(eapply reached_child;[exact A2|apply seq_left_run]).
destruct(YkwV initial _ _ _ owns bs ts arr _ others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)ow
M V3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(Yn _ _ _ _ _ _ A2 To3)as A3.
destruct(Ye6P _ _ _ _ D3(YP _ _(proj1 M)_ _ A3)eq_refl)as(u4&R4&To4&D4).
assert(V4:reached QG.entry_call initial(YAs 16)u3)by(eapply reached_child;[exact A3|apply seq_left_run]).
destruct(YkwV initial _ _ _ owns bs ts arr _ others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)ow
M V4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(Yn _ _ _ _ _ _ A3 To4)as A4.
destruct(Ye6P _ _ _ _ D4(YP _ _(proj1 M)_ _ A4)eq_refl)as(u5&R5&To5&D5).
assert(V5:reached QG.entry_call initial(YAs 48)u4)by(eapply reached_child;[exact A4|apply seq_left_run]).
destruct(YkwV initial _ _ _ owns bs ts arr _ others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)ow
M V5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
pose proof(Yn _ _ _ _ _ _ A4 To5)as A5.
destruct(Ya2 _ _ _ _ D5)as[(_& <-)|(p&u&E&Rest)].
- exists ts,ow;split;[exact(proj1(proj2(proj2(proj2(proj2 T5)))))|].
split;[split;[rewrite(YbD _ _ _ _(Yn _ _ _ _ _ _ To1(Yn _ _ _ _ _ _ To2(Yn _ _ _ _ _ _ To3(Yn _ _ _ _ _ _ To4 To5)))));exact Dom|exact(proj1 F5)]|exact(proj2 F5)].
- inversion E;subst;pose proof(YaU _ _(proj1 storage_decl_checks)_ _ _ _(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ A5 E)) (proj2 storage_decl_checks)Rest)as Bad;discriminate Bad.
Qed.
End QdN8.
Module QdN9.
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
Import Qjm QjO Qc5 QN QT QJ Qaf Qax QGn QU Qaa QY Qbj.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_merge_tx_into_block).
Import asm.
Import Qaqi QXA QaH QDP Qak Qbw QarW QMm Qfw QdR Qay Qbe Qda.
Local Abbreviation union_body:=(Yi guestFn_htab_union_into).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QXK Qarb QaQ QaW QDP Qaq QZ QaB Qay Qag QgV QE2 Q7I QaY QaN Qg5 QlZ Qjw QGn Qac QdJX QQ Qb1 QdJW QeE Qas Qbq Qb9 QaI Qa9 Qa3 Qdi.
Local Opaque Yh evaluate.
Import Qvv Qaz QgF Qbs Qcm QaI Qcq Qf0 Q3e QdN6 QdN8 QdKy QdL0 QG QcT Qab.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:mapped initial ->reached QG.entry_call initial merge_program x ->Ya1 x bs pl rows n bo arr tx log builder ->YpO x ->YbM x merge_program 812197114648575819775.
Proof.
intros M A Tables Empty.
destruct(YkwP x bs pl rows n bo arr tx log builder Tables)as(hp&old&fresh&Top&_).
pose proof(YkwW initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YkmD initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QdN9.
Module QdNA.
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
Import Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QGA Qbc QU QY QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda QaB QaX Qsb QaD QaP Qad QaL QA1 QIu QtH QarK Qas Qt6 QbA Qa9 Qcl QaT Qax Qao QcP QkZ QaCw ProtectedGlobal Qag Qsc QbBS Qaz5 QbBR Qaz4 Qat QaE Qab QbC.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qoa QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q3S Qim QdK2 QQ0 QjZ QdK3 QTO QCt QxQ QdK4 QdKC Q8f QdKD QdKE Qe4 Qni Qke Qnx Qo4.
Open Scope N_scope.
Import QbW Qjb QdKD QdKF QdKG QlY Qbf Qo4 Qaa QbM QgS Qoa Qtu FrameIterationWork QG.
Import QU QcJ QaO QQ Qyn QQI QdJk QkZ QbBT QaD Qaz4 Qaz5 QbBR ProtectedGlobal QbR Qat QaE QcS QbH QcB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QawM QawI QbQ Qa9 QbA Qa3 Qas QaI Qbh Qfh Qbm QaH Qad QT QU QQ QN QgM QaEo Qac QaQ Qao QaW QJ Qaq QZ Qae Qaf Qaa.
Import QawN Q5t QDs QdR Qiw QawO QawP QawC Q3x QWL QBf.
Import Qw5 QuP SiteTracker Qet QawQ.
Import Permutation.
Import QawT QawS Qef Qeo QawU QawK Qfh Qdi.
Import lemmas.
Import QeW Q7Y Qs6 Qef QcQ Qi5 QgU QaD QaZp Qcq QY QaP.
Import QDo QIE Qcp Q7e QmF QnH Qt6 QtF Qp2 Q8n Q0a Qme QD0 Q9u Qawk QiN QeQ QI9 Qip Qab QyJ Ql7 QHl QFw Qawl QbJ QaB QEg Qaws Qawr.
Import Qawt Qawu Qaww Q8D QUe Qcn QbL Qcs Qax QfE QaS QG QzO Qax1 QGA QbB QWn QuP QgG QaN QcWt Qak QZ.
Import QPK Qsz QoP QcT Qlk Qv8 QdP QcJ QaO Qa6p Qdf.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QX6 QuP QDP Qaal QWn.
Theorem YkwX {F}(s:state 64 F)bo arr idx w addr:mapped s ->withdrawal_tables s bo arr idx w ->Ya s(strlit "addr")addr ->QcT.YbM s(Yi guestFn_destroy_storage)8000000000000.
Proof.
intros M W A.
destruct(Yd4i _ _ _ _ _ W)as(tx&tab&Ts& (_&Slot) &Root).
apply(Ykhv s 0 M);[|vm_compute;reflexivity].
exists tx,tab,addr;exact(conj Ts(conj Slot(conj A(or_introl Root)))).
Qed.
End QdNA.
Module QdNB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QdNA QdJX QjK Qli Qug Qax Qaf Qaa Qci QcT.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Definition YkwY f:=in_list YjVJ f&&negb(bool_decide(f=strlit "destroy_storage")||bool_decide(f=strlit "destroy_account")).
Example wd_closed:forallb(YaG YkX YkwY)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_no {F} p(s t:state 64 F):code s=Yh ->excludes_site YkX YkwY p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaU _ _ wd_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Theorem YkwZ {F}(s e:state 64 F)bo arr idx w addr val:mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->reached commit s clear_storage e ->QcT.YbM e clear_storage 8000000000000.
Proof.
intros M S Lo Hi A V Run.
destruct(YklD _ _(proj1 M)Run)as(key&Key).
refine(YkwX e bo arr idx w key(path_mapped _ _ _ _ M Run)_ Key).
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Lft|(u&Write&Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
pose proof(Yd4r s u bo arr idx w addr val(Var Local(strlit "addr"))(Var Local(strlit "a"))M S Lo Hi A V Write)as U.
pose proof(YQ _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _=>destruct(step_call key0 sh0 f0 xs0 tail0 u YkX clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)as[(body&ls&rt&Ent&At)|(pc&ls&sh&v&mid& (vs&Args&L&_) &Call&_&_&Tail)]end.
{ pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yi guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
assert(Up:withdrawal_tables b bo arr idx w)by(exact(Yd4k bo arr idx w u b Mem G D B U)).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad&_)|[Test|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YQ _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad&_)|(q&x&Edge&Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YR8 _ _ _ _ _ Later)as[(Bad&_)|(body&ls1&rt&Ent&At)];[discriminate Bad|].
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq;change(body=Yi guestFn_destroy_account)in Eq;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad&_)|[First|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YQ _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YR8 _ _ _ _ _ First)as[(Bad&_)|(bb&ls2&rt2&Ent2&At2)];[discriminate Bad|].
destruct(YklB(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> &_).
destruct(YjVH(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_& ->).
exact Up.
Qed.
End QdNB.
Module QdNC.
Import QcR QbO7 Qar QbP.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG QY3 Qcmn Qcmo.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QdNB Qli QjK QOj Q3l QX6 Qbo QSa Qao Qug Qax Qci Qaa QcT QaT.
Local Abbreviation getter:=(Yi guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:=
(forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->forall x,reached credit_body s writer_commit x ->exists en loaded value hp next,reached credit_body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya x(strlit "addr")addr/\Ya x(strlit "a")hp/\fresh_output loaded x hp next/\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in Yuf credit_body.
Example wd_paths:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy wd_reach))(functions guestAst)=true/\
excludes_site YkX(no_destroy wd_reach)credit_body=true/\
forallb(YaG other_commit(in_list wd_reach))(functions guestAst)=true/\
excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->wd_writer_ready s ca ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out(Yn _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run(N.le_0_l _)). }
destruct wd_paths as(Cl&Cr&Sites&Root).
refine(cheap_through[strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaU _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QGq.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> &_);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz).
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
{ refine(Yd4S z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.
apply(N.le_trans j 8000000000000);[|apply N.le_add_r].
exact(YkwZ u e bo arr idx w ca hp(path_mapped _ _ _ _ M At)
(YAH x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QdNC.
Module QdND.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QfI Qli.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Definition account_reach:=Eval vm_compute in Yuf commit++(strlit "modify_state_commit"::Yuf(Yi guestFn_create_ether)).
Local Example commit_point_table:forallb(Qax.YaG writer_point(in_list account_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_tail:writer_tail(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&Later)];[apply changed_copy_refl|exfalso].
pose proof(Qax.YaU _ _ commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>exact(Qci.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.
Lemma store_tail off W e T:off+W<=56 ->(forall F(s:state 64 F)w,amount_shaped s ->eval s e=Some w ->8*N.of_nat(length(flatten w))<=W) ->writer_tail T ->writer_tail(Seq(Store(field off)e)T).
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
Lemma nb_store {F}(s t:state 64 F)hp v:w2n hp+56<=2952790016 ->Ya s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->evaluate(Store(field 8)(Var Local(strlit "nb")),s)=(None,t) ->changed_copy hp s t.
Proof.
intros Room Ptr Nb Sh Run;refine(changed_store s t hp 8 _ 32 ltac:(lia)Room Ptr _ Run).
intros w E;change(FLOOKUP(locals s)(strlit "nb")=Some w)in E;rewrite Nb in E;injection E as<-;exact(flat_width v _ Sh(or_intror eq_refl)).
Qed.
Lemma create_tail:writer_tail(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room Shape R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b&ls&rt&En&In)|(b&ls&rt&v&m&En&Run&Sh&_&In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qax.Yer _ _ commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yh)by exact(proj1 M).
pose proof(Qax.YaU _ _ commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yh)by exact(proj1 M).
pose proof(@Ytn F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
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
Example nonce_through:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy account_reach))(functions guestAst)=true/\
Qax.excludes_site YkX(no_destroy account_reach)(writer_body nonce_rest)=true/\
forallb(Qax.YaG other_commit(in_list account_reach))(functions guestAst)=true/\
Qax.excludes_site other_commit(in_list account_reach)(writer_body nonce_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition nonce_pinned_destroys cacheTag:=indexed_writer_destroys cacheTag nonce_rest account_reach(fun _=>false)nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through))).
Example nonce_body:Yi guestFn_increment_nonce=writer_body nonce_rest.
Proof. reflexivity. Qed.
Definition balance_rest:prog 64:=Seq(Store(field 8)(Var Local(strlit "amount")))(Seq writer_commit finish).
Definition create_rest:prog 64:=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish)).
Example create_through:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy account_reach))(functions guestAst)=true/\
Qax.excludes_site YkX(no_destroy account_reach)(writer_body create_rest)=true/\
forallb(Qax.YaG other_commit(in_list account_reach))(functions guestAst)=true/\
Qax.excludes_site other_commit(in_list account_reach)(writer_body create_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example create_body:Yi guestFn_create_ether=writer_body create_rest.
Proof. reflexivity. Qed.
Definition code_rest:prog 64:=Seq(Store(field 48)(Var Local(strlit "h")))(Seq writer_commit finish).
Example code_through:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy account_reach))(functions guestAst)=true/\
Qax.excludes_site YkX(no_destroy account_reach)(writer_body code_rest)=true/\
forallb(Qax.YaG other_commit(in_list account_reach))(functions guestAst)=true/\
Qax.excludes_site other_commit(in_list account_reach)(writer_body code_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition cleared_rest:prog 64:=Seq(Store(field 0)(Const(n2w 0)))(Seq(Store(field 48)(Var Global(strlit "empty_code_hash")))(Seq writer_commit finish)).
Example cleared_through:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy account_reach))(functions guestAst)=true/\
Qax.excludes_site YkX(no_destroy account_reach)(writer_body cleared_rest)=true/\
forallb(Qax.YaG other_commit(in_list account_reach))(functions guestAst)=true/\
Qax.excludes_site other_commit(in_list account_reach)(writer_body cleared_rest)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QdND.
Module QdNE.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QfI Qli.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QdND.
 
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Local Abbreviation field off:=(Op asm.Add[Var Local(strlit "a");Const(n2w off)]).
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation copy:=(Y9B(strlit "a")).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ykwa(T:prog 64):Prop:=forall F(s u:state 64 F)hp,mapped s ->Ya s(strlit "a")hp ->w2n hp+56<=2952790016 ->reached T s writer_commit u ->changed_copy hp s u.
Lemma Ykwb:Ykwa(Seq writer_commit finish).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_seq _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[_ ->]|(p1&s1&E&Later)];[apply changed_copy_refl|exfalso].
pose proof(Qax.YaU _ _ QdND.commit_point_table p1 s1 writer_commit u)as X.
unfold writer_commit in E;inversion E;subst.
assert(B:p1=commit)by(match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>exact(Qci.entry_body _ _ _ _ _ _(proj1 M)H)end);subst.
specialize(X(proj1 M)ltac:(vm_compute;reflexivity)Later);vm_compute in X;discriminate X.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[discriminate E|inversion E].
Qed.
Lemma Ykwc:Ykwa(DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")[panLang.Load(Comb[One;One;One;One])(field 8);Var Local(strlit "amount")](Seq(Store(field 8)(Var Local(strlit "nb")))(Seq writer_commit finish))).
Proof.
intros F s u hp M Ptr Room R.
destruct(step_call _ _ _ _ _ _ writer_point writer_commit u eq_refl eq_refl R)as[(b&ls&rt&En&In)|(b&ls&rt&v&m&En&Run&Sh&_&In)].
- exfalso;assert(Ok:in_list account_reach(strlit "u256_add")=true)by(vm_compute;reflexivity).
pose proof(Qax.Yer _ _ QdND.commit_point_table s _ _ _ _ _(proj1 M)En Ok)as X.
assert(Cb:code(set_locals ls(dec_clock s))=Yh)by exact(proj1 M).
pose proof(Qax.YaU _ _ QdND.commit_point_table b _ writer_commit u Cb X In)as Y;vm_compute in Y;discriminate Y.
- pose proof En as(vs&_&L&_);rewrite(proj1 M)in L.
assert(Cb:code(set_locals ls(dec_clock s))=Yh)by exact(proj1 M).
pose proof(@Ytn F 8(strlit "u256_add")eq_refl vs b ls rt L(set_locals ls(dec_clock s))m _ Cb Run)as Pure.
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
refine(changed_copy_trans hp s m2 u C3(Ykwb F m2 u hp(YQ _ _ _ _ Run2 Mx)_ Room I2)).
unfold Ya;rewrite(copy_pointer _ _ _ C3);exact Ptr.
Qed.
Section Path.
Variable T:prog 64.
Hypothesis tail:Ykwa T.
Local Abbreviation body:=(writer_body T).
Theorem Ykwd {F}(s w:state 64 F)addr:mapped s ->Ya s(strlit "addr")addr ->
(forall en loaded value,reached body s getter en ->Yl en=Yl s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yo loaded hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->reached body s writer_commit w ->exists en loaded value hp next,reached body s getter en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya w(strlit "addr")addr/\Ya w(strlit "a")hp/\fresh_output loaded w hp next/\table_heap_frame loaded w hp next.
Proof.
intros Map Addr Position Way.
unfold writer_body at 1 in Way.
assert(Arg:forall ls rt b,QJ.entry_call s(strlit "get_account")[Var Local(strlit "addr")]b ls rt ->b=getter/\Ya(set_locals ls(dec_clock s))(strlit "addr")addr).
{ intros ls rt b(vs&Args&Lookup&_);rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
destruct(QbI.Yd2 _ _ _ _ _ _ _ _(proj1 Qli.writer_callees)Lookup)as(x&E&Name& ->).
injection E as<-;split;[reflexivity|exact Name]. }
destruct(step_call _ _ _ _ _ _ writer_point writer_commit w eq_refl eq_refl Way)as[(b&ls&rt&En&In)|(b&ls&rt&value&loaded&En&ReadRun&Shape&Ret&AtCopy)].
{ destruct(Arg _ _ _ En)as(-> &_);exfalso;refine(getter_no_point _ _ _ In);exact(proj1 Map). }
destruct(Arg _ _ _ En)as(-> &AddrIn).
assert(ReadAt:reached body s getter(set_locals ls(dec_clock s)))by(eapply reached_child;[constructor|eapply bound_run;exact En]).
destruct(Position _ _ _ ReadAt eq_refl AddrIn ReadRun)as(hp&Heap&Align&Cap).
assert(ToCopy:reached body s(Seq copy T)(set_var(strlit "a")value(set_locals(locals s)loaded)))by(eapply reached_child;[constructor|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ En ReadRun Shape Ret)]).
set(before:=set_var(strlit "a")value(set_locals(locals s)loaded))in*.
pose proof(path_mapped _ _ _ _ Map ToCopy)as Mb.
destruct(step_seq _ _ _ writer_point writer_commit w eq_refl eq_refl AtCopy)as[In|(copied&Copy&Later)].
{ exfalso;refine(copy_no_point _ _ _ In);exact(proj1 Mb). }
destruct(Ydd2 before copied(strlit "a")hp Mb Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
pose proof(reached_child _ _ _ _ _ _ ToCopy(seq_right_run _ _ _ _ Copy))as AtTail.
assert(Room:w2n hp+56<=2952790016)by(pose proof(proj2(table_heap_span _ _ _ _ Frame))as Limit;change(w2n Yz)with 2952790016 in Limit;lia).
destruct(tail F copied w hp(path_mapped _ _ _ _ Map AtTail)Ptr Room Later)as[Names Dm By La Lp _ _ Other].
assert(Address:Ya w(strlit "addr")addr).
{ unfold Ya;rewrite La,(Ybi(strlit "addr")copy eq_refl _ _ _ Copy Logic.I).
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
 
Definition Ykwe {F}:=@Ykwd create_rest Ykwc F.
End QdNE.
Module QdNF.
Import QcR QbO7 Qar QbP.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG QY3 Qcmn Qcmo.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QdNB Qli QjK QOj Q3l QX6 Qbo QSa Qao Qug Qax Qci Qaa QcT QaT.
Local Abbreviation getter:=(Yi guestFn_get_account).
Import QdNC QdNE.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out credit_body s ->withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->cheap_destroys credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(Ykwe s x ca M Akey Pos R).
Qed.
End QdNF.
Module QdNG.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa QY3 Qcmn Qcmo QdNF QjK QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdraw_credit_call s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->Ya s(strlit "w")(Ygr rows(n2w j)44) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs&Args&L&Tick).
assert(Code:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yh)by(exact(YP _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybe s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-|discriminate L].
lazymatch goal with|- cheap_destroys _ ?e=>set(en:=e)in*end.
assert(Path:reached Yas out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yzu;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin&End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QdNG.
Module QdNH.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa QY3 Qcmn Qcmo QdNF QjK QJ.
Import QdNG SiteTracker Qor Qeq Qbe Qci.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->cheap_destroys credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out withdrawal_iteration s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Run))as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))as C.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad&_)|(raw&V&B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(YuA s _ _ _ _ 44 Rows Iw)in V;injection V as<-.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad&_)|(amt&_&B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YOD _ _=>set(b:=YOD)in*end.
destruct(Qeq.Yl0 _ _ _ _ _ _ _ _ B2)as[(Bad&_)|(pc&ls&rt&val&mid& (vs&Args&Look&_) &Get&_&Tail)];[discriminate Bad|].
assert(Cb:code b=Yh)by exact C.
rewrite Cb in Look;pose proof(YbV 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(Qeq.lreach_seq _ _ _ _ _ Tail)as[(Bad&_)|[Left|(last&_&Right)]];[discriminate Bad| |pose proof(Qci.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qeq.YFC _ _ _ _ _ _ Left)as(_& ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with|- withdrawal_complete_tables_layout ?g _ _ _ _=>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdNH.
Module QdNI.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import SourceSemantics Parameters.
Import QagQ Qcmq Qcmm QbO3 QbO1 Qauq Qaaf Qgr QDP Qai QG Qaf QbT Qaj Qay Qaam QY QZ Qak QgU QRF QAD QaL QgG.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Local Abbreviation commit_body:=(Yi guestFn_modify_state_commit).
Import Qcmr QbOI QasL Qg5 QiP Qa0 QdP QaN QaIm Qds Qaa QY3 Qcmn Qcmo QdNF QjK QJ.
Import QdNG SiteTracker Qor Qeq Qbe Qci.
Import QdNH Q0Q QdKz.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->n<=2^32 ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->forall s t j,reached Yas out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yas out(While withdrawal_guard withdrawal_iteration)x/\
withdrawal_complete_tables_layout x bo arr idx w/\Ya x(strlit "wd")rows/\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site&W&Rows&Nw&j&Iw&Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfT withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yc7s s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhO(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhO(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhO(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(Ykll _ _ _ I _ _ Base Step Run)as[(Bad&_)|(s&flag& (Site&W&Rows&Nw&j&Iw&Bound) &G&Nz&Tick&Lex)];[discriminate Bad|].
pose proof(Yc7s s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QdNI.
Module QdNJ.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE QL7 Q0G QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 Qd8 QPC Q1B QY3 Q0Q QgT QeQ QjS Qbh.
Import QVV QdJX.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdMy QdNI QdNH SiteTracker Qor Qeq Qci QgT QbOI.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yi1 u ->reached Yi1 u wb s ->Yl s=Yl u ->Ya s(strlit "pl")pl ->YbR u bo arr pl rows n bs cell ->YcG u bs ->lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YSy YeaN Yi1 start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0&out&_&Out&_&CallSite).
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyU u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs&Low&Plend&Rlow&Rend&Rslot&Nslot) & (idx&O) &InputIndex&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&HeapFloor&FloorRange&BufName&SkEnd&BRegion&CellRegion&BufRegion&SkRegion).
assert(Csx:code s=Yh)by exact(YP _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(Qeq.lreach_seq _ _ _ _ _ Way)as[(E&_)|[In|(mid&New&Rest)]];[discriminate E|apply Qeq.YFC in In as(Bad&_);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(Yg2C start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w&suffix&stop&W&Passive).
destruct(YtW start s mid 0 M Base Fresh U P Cut0' New)as(base&H&T&G&Dom&Byte&Older).
pose proof W as(mid_heap&a&d&e&Hm&Al&Hi&SkW&J&Cap&Bb&Ts&_&_&_&_&_&_&Bgap&Btend&Lr&Lw&Ls&End&_);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(YhL _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1&e2&Sh& -> & ->);rewrite Sh in At,Rest.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Rest)as[(E&_)|(cnt&ReadN&Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E&_)|(ptr&ReadP&Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yat;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as ->end.
destruct(Qor.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E&_)|(i&Zv&Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as<-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in*end.
destruct(Qeq.lreach_seq _ _ _ _ _ Rest3)as[(E&_)|[In|(last&_&Later)]];[discriminate E| |pose proof(Qci.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YAH mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yat;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yat;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(Ye8h input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:YiwZ b w).
{ apply(Ynp mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(Yiwj s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(Ynp u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)In).
Qed.
End QdNJ.
Module QdNK.
Import QagZ.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QeA QaZ QaD5 QdI Qi6 Qay QcX QgA Qfu QPU Q7q.
Import Parameters.
Import Qa88 Qag1 Qa86 Qa0 QPU Q7q Qag2 Qag3 Qec QaC Qag6 Qag5 QaD3 QxG.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import Qag7 Qds QaO Qay QaY Qak.
Import ast.
Import Qae Qag8 QaI5 QaS4 Qad QaI3 Qzk QfH Qcd QaP QaZ Qah Qri Qag9 QlM Qag Qkc QagA Qnh QagB Qagc.
Import Qagd Qcq5 Qcq7 Qcpy Qcq4 Qcq1.
Import Qcq8 Qcpx Qcpw QdKS Qay.
Import SiteTracker QJ Qaw Qagc Qagd.
Import Qcl Qax QQX QdMy QbOI.
Local Abbreviation enc:=(Yi guestFn_process_withdrawals).
Local Abbreviation bl:=(Yi guestFn_create_ether).
Definition Ykwf(p:prog 64):bool:=match p with|DecCall a _ f[Var Local k] (Seq(panLang.Call _ g _) (DecCall j _ h _ _))=>bool_decide(a=strlit "a" /\ f=strlit "get_account" /\ k=strlit "addr" /\ g=strlit "acct_copy" /\ j=strlit "nb" /\ h=strlit "u256_add")
|_=>false end.
Definition Ykwg(f:funname):=bool_decide(f=strlit "create_ether").
Definition Ykwh(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>Ykwg f|_=>false end.
Definition Ykwi f:=Ykw9 f.
Example wc_checks:forallb(YqQ Ykwf Ykwg)(functions guestAst)=true/\
forallb(YaG(YhY Ykwf(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY Ykwf(fun _=>false))(fun _=>true)enc=true/\
forallb(YaG Ykwh Ykwi)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Ykwi)(functions guestAst)=true/\
excludes_site(fun _=>false)Ykwi enc=true/\
List.filter Ykwh(Qci.subs enc)=[withdraw_credit_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ykwj {F}(s t:state 64 F):code s=Yh ->reached enc s bl t ->exists u ls rt,lreach enc s withdraw_credit_call u/\
QJ.entry_call u(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]bl ls rt/\t=set_locals ls(dec_clock u).
Proof.
intros C At;destruct wc_checks as(D&P&Top&T&Fm&H&Only).
destruct(Yf2 Ykwf(fun _=>false)Ykwg D P enc s t bl C Top eq_refl At eq_refl)as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold Ykwg in N;apply bool_decide_spec in N;subst f.
assert(Mk:Ykwh p=true)by(destruct p;try contradiction;destruct Here as(-> &_);reflexivity).
pose proof(YM3 Ykwh Ykwi enc s p u T Fm H C Path Mk)as Lex.
assert(I:List.In p(List.filter Ykwh(Qci.subs enc)))by(apply List.filter_In;split;[exact(Qci.lreach_sub _ _ _ _ Lex)|exact Mk]).
rewrite Only in I;destruct I as[<-|[]];destruct Here as(_& <-).
exists u,ls,rt;auto.
Qed.
End QdNK.
Module QdNL.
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
Import Qgt QjJ QGI QK1 QnX QwW Qlq Qwl QwK Qva QrK Qwp QEQ QpX Q3l QjK QJ QQ QN QT Qaa QcT.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yi guestFn_create_ether).
Definition wd_clear:=[(strlit "destroy_storage",Ykl5)].
Definition wd_cost P(p:prog 64):option N:=option_map QjJ.rc(Qlq.cost(QjJ.known(Yc7 P)sharp_rows)YgN 40 p[]).
Definition wd_credit_price:N:=186512071819953123387.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:List.Forall(YbU root start)P ->wd_cost P p=Some n ->Yb2 root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qlq.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as<-|discriminate Q].
exact(Qlq.Yajh root start YsM YgN YMM Yke4 sharp_rows _ 40 _ o(YVO F) (YOl _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):mapped s ->cheap_destroys credit_body s ->YbM s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(YbU credit_body s)wd_clear).
{ constructor;[|constructor].
intros ps p sh Lookup.
assert(E:FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yi guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as<- <- <-.
intros u r t k At _;exact(D u At r t k). }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QdNL.
Module QdNM.
Import Qbc Qaz Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU Qbv.
Import Parameters.
Import Qa7 Qbi QG Qay QQ QaZ Qaa QaT Qda.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qav QY Qan QaB Qd7 Qcq Qb7.
Import alignment.
Import QgG.
Import extra.
Import option.
Import Qca Qar Qr7.
Import asm.
Import list.
Import alist.
Import Qcz Qii.
Import ffi.
Import QKB QeH QHq.
Import Qig.
Import QRF QZj Qds Q0e QZ2 QrH QTq Q0F QXn QeE.
Import QL7 Q0G SiteTracker QdEr.
Import QtE Q0r QZF QRq.
Import Q0X.
Import QPC QZ3 QWW QWK Q0l QNl Q1v Q0W Qii QfJ Q1M QWh QeR QvV Qq9 QbW Qam QcA Qab QaM QaV QeC Qd7 Qep Qdh Qq7 Qac QPH Qbm Qda Qbj Qdp Qex Qdw Qlo QgF Qbq QnF Qib QaP Qud QT Qag QU Qca Qan Qmr QQ Qaf Qc2 QJ QN QdQ QjR Qay Qgr QDP Qas Qaq Qdc Qcj Qb1 QaW Qbd Qa9 QaH QgU QaD Qcq QY QZ QbT Qar QG Qaa Qb8 QcF QhH QXg QeT QoY Qa3 Qae Qai QaQ Qru QbQ QdD QJi Qax Qa7 QbA QcI Qn7 Qcm Qbs Qjg Qad Qne QtJ QvP QpD QaS Qco QCJ Qq2 QuR Q1N Q12 QlU Qbi.
Import HostMemory.
Import QQu Q0P QRj.
Import Qez Qr7 Qd8 QPC Q1B QY3 Q0Q QgT QeQ QjS Qbh.
Import QVV QdJX.
Open Scope N_scope.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Abbreviation sysbody:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdGO QdEs Qj6 QdMy QdN0 QdJj QE2 QdN1 Qaa QCa Qdt QbN Qck Qjw Qb1 Qq9 QdGC Qao QgV QGn QMm QdFD QNl.
Local Opaque evaluate.
Import Qca QQ Qab.
Theorem Ykwk input ctxt s0 k high u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start high ->YC QG.entry_call start high ->YbY start high ->YfQ start(high+1) ->reached QG.entry_call start wb u ->high+1<=clock u ->exists bo arr pl rows n bs cell,Ya u(strlit "pl")pl/\YbR u bo arr pl rows n bs cell/\YcG u bs.
Proof.
intros D start U0 P0 Seeds Txs At Cut.
destruct withdraw_once as(Once&Lex&Mark&Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
destruct(YkF8 start u _ _ _ Once Lex Mark C At)as(bb&caller&args&ls&rt&Rb&R&Site&Enter& ->).
rewrite Shape in R,Site.
change(high+1<=clock caller-1)in Cut.
destruct(YkAx bb(strlit "process_withdrawals")Yi1 caller args eq_refl R Site)as(z1&v1&h&t0&E1&V&E2&E3&Lh&Lt&R1).
pose proof(YaE _ _ _ _(Yac _ _ _ _ R1))as T5.
destruct(Yk8y input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&nib&Pl&Bs&Cat&Ch&Done).
destruct(Yk96 input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")Yi1 caller args(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs&Ms&Pls&Nu&Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof(proj1(proj2(proj2(proj1(proj1 Cs)))))as Link.
exists bo,arr,pl,rows,n,bs,cell.
split;[|split;[exact(YyU caller(set_locals ls(dec_clock caller))bo arr pl rows n bs cell Ms eq_refl Cu)|exact(Ynp caller(set_locals ls(dec_clock caller))bs eq_refl Link)]].
unfold YN in Site;cbn in Site;destruct Site as(_& <-).
destruct Enter as(vs&Args&Look&Tick).
change(extra.OPT_MMAP(eval caller)[Var Local(strlit "pl")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Pls;rewrite Pls in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "process_withdrawals")=Some([(strlit "pl",One)],(wb,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
Qed.
End QdNM.
Module QdNN.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Definition Ykwl(f:mlstring):bool:=negb(named(List.map strlit["clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"destroy_account";"destroy_storage";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"increment_nonce";"modify_state_commit";"move_ether";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_selfdestruct";"op_staticcall";"process_create_message";"process_message";"process_message_call";"run_frames";"set_account_balance";"set_code";"set_delegation";"start_child"])f).
Import FrameIterationWork Q3l QX6.
Definition Ykwm:=[strlit "process_transaction";strlit "process_unchecked_system_transaction";strlit "process_withdrawals"].
Example top_paths:forallb(Yws Ykwm YkX Ykwl)(functions guestAst)=true/\
excludes_site YkX Ykwl QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Definition Ykwn(start e:S):=exists h,reached QG.entry_call start YU h/\reached YU h clear_storage e.
Definition outside_price(start:S)p(s:S):=forall e,reached p s clear_storage e ->Ykwn start e \/QcT.YbM e YLM Ykl5.
Definition outside_body(start:S)p:=forall s,reached QG.entry_call start p s ->outside_price start p s.
Definition Ykwo(start:S):=outside_price start QG.entry_call start.
Theorem Ykwp start:mapped start ->outside_body start(Yi guestFn_process_transaction) ->outside_body start(Yi guestFn_process_unchecked_system_transaction) ->
(forall s,reached QG.entry_call start wb s ->cheap_destroys wb s) ->Ykwo start.
Proof.
intros M Tx Sys Wd e Path.
destruct(YsZ Ykwm YkX Ykwl(proj1 top_paths)_ _ _ _(proj1 M) (proj2 top_paths)Path ltac:(vm_compute;reflexivity))as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
pose proof(path_mapped _ _ _ _ M Ac)as Mx.
pose proof(QcR.YbN _ _ _ _ _ _ _ _ _ Ac Here En)as Body.
unfold Ykwm,named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- pose proof(QdFD.Y1P x _ args b ls rt(Yi guestFn_process_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Tx _ Body e Inside).
- pose proof(QdFD.Y1P x _ args b ls rt(Yi guestFn_process_unchecked_system_transaction)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
exact(Sys _ Body e Inside).
- pose proof(QdFD.Y1P x _ args b ls rt(Yi guestFn_process_withdrawals)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as E;subst b.
right;exact(Wd _ Body e Inside).
Qed.
End QdNN.
Module QdNO.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Definition Ykwq:=[strlit "create_ether"].
Definition Ykwr(f:mlstring):bool:=named(List.map strlit["_decode_step";"_decode_witness_node";"_decode_witness_node_body";"_decode_witness_node_mpt";"_resolve_step";"_rlp_validate_items_body";"add_balance_change";"add_code_change";"add_nonce_change";"add_storage_write";"alloc";"bal_ensure_account";"bal_list_remove_idx";"bal_remove_change";"bswap64";"compact_to_nibbles";"create_ether";"decode_account_from_leaf";"decode_witness_to_mpt";"get_code";"get_pre_tx_account";"get_pre_tx_storage";"heap_mark";"heap_release";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_item";"htab_new";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"htab_union_into";"idx_start_account";"idx_start_storage";"incorporate_tx_into_block";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"lst_new";"lst_push";"lst_upsert_idx";"memcpy";"memeq";"memzero";"merge_tx_into_block";"mpt_fail";"mul64x64";"node_new_branch";"node_new_ext";"node_new_hashed";"node_new_leaf";"nodedb_lookup";"process_withdrawals";"record_pre_state_read";"remove_storage_write";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"st_le32";"st_le64";"state_fresh_tx";"stor_lookup";"trap_with";"trie_lookup";"trie_walk";"u256_eq";"u256_from_be";"u256_mul";"update_builder_from_tx";"ws_account_leaf";"ws_get_account_optional";"ws_get_code";"ws_get_storage";"ws_storage_root_of";"ws_storage_trie"])f.
Example wd_paths:forallb(Yws Ykwq YkX Ykwr)(functions guestAst)=true/\
excludes_site YkX Ykwr wb=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Facts.
Hypothesis YcZ:covered_starts YfC.
Hypothesis Yfy:covered_starts YEa.
Theorem Ykws:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->cheap_destroys wb sys).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ)(Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))).
intros input ctxt s0 k((D&Un) &Facts&Meter&Runs&_)sys Root.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+2)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
assert(Seeds:YbY(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
pose proof(YlO 2 _ _ _ _ Root)as R.
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(Ykwk input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo&arr&pl&rows&n&bs&cell&Pl&Prior&Link).
unfold YfC in Un;cbv zeta in Un;destruct Un as(M0&Sites0&_).
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites0))as(U0&P0).
destruct withdraw_once as(Once&Lex&Mark&Shape).
destruct(YkF8 _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb&caller&args&ls&rt&Rb&At&Site&Enter&Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)Yi1 caller)by exact(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ At)).
assert(Body:reached Yi1 caller wb sys).
{ rewrite Eq;unfold YN in Site;cbn in Site;destruct Site as(_& <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yl sys=Yl caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(Yf0 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yl caller=Yl(Yf0 2 sys))by exact(eq_sym Frame).
refine(cheap_through Ykwq Ykwr wb sys(proj1 wd_paths)(proj2 wd_paths)C _).
intros f q x args1 b ls1 rt1 N Ac Here En.
unfold Ykwq,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Ac))as Mx.
pose proof(QdFD.Y1P x _ args1 b ls1 rt1(Yi guestFn_create_ether)Mx En ltac:(vm_compute;do 2 eexists;reflexivity))as Ebody;subst b.
pose proof(QcR.YbN _ _ _ _ _ _ _ _ _ Ac Here En)as Path.
set(st:=set_locals ls1(dec_clock x))in*.
destruct(Ykwj sys st C Path)as(en&locals&ret&L&Ent&Esite).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl(YyU _ _ _ _ _ _ _ _ _ Ms Back Prior)
(Ynp _ _ _ Back Link)L locals ret Ent)as Cheap.
rewrite Esite;exact Cheap.
Qed.
End Facts.
End QdNO.
Module QdNP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation driver:=(Yi guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Lemma Yb3i(start s:S)p u:reached QG.entry_call start driver s ->reached driver s p u ->p=driver \/p=Seq Yb7 stop \/p=Yb7 \/p=stop \/exists h,reached QG.entry_call start YU h/\reached YU h p u.
Proof.
intros Root Path;induction Path as[|q t p u Before IH Child];[now left|].
destruct IH as[->|[->|[->|[->|(h&At&Way)]]]].
- change(child_run(Dec(strlit "go")One(Const(n2w 1)) (Seq Yb7 stop))t p u)in Child.
inversion Child;subst;right;left;reflexivity.
- inversion Child;subst;[right;right;left|right;right;right;left];reflexivity.
- unfold Yb7 in Child;inversion Child;subst.
+right;right;right;right;exists(dec_clock t);split;[exact(Yn _ _ _ _ _ _ Root(reached_child _ _ _ _ _ _ Before Child))|apply reached_root].
+right;right;left;reflexivity.
- inversion Child.
- right;right;right;right;exists h;exact(conj At(reached_child _ _ _ _ _ _ Way Child)).
Qed.
Lemma outside_driver start:outside_body start driver.
Proof.
intros s Root e Way;left;destruct(Yb3i start s _ _ Root Way)as[E|[E|[E|[E|J]]]];try discriminate E;exact J.
Qed.
Theorem Ykwt:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yi guestFn_process_transaction)) ->covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yi guestFn_process_unchecked_system_transaction)) ->covered_starts(fun _ _ s0 k=>Ykwo(set_clock k s0)).
Proof.
intros Tx Sys;refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _ Tx(Yav _ _ Sys(Ykws YcZ Yfy))))).
intros input ctxt s0 k((M&_) &T&S0&W);exact(Ykwp _ M T S0 W).
Qed.
End QdNP.
Module QdNQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import Qach QT QN QU QaY Qak Qaw QdG QGz Qah QaO Qde QaRL QQ QY QaRK Qgw Qgp Qac.
Import lemmas.
Import SourceSemantics.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk Qah Qgp QQ QnO Qgw QcY QbD.
Import Base.
Import Parameters.
Import panSem.
Import Qix Qgw QT Qax QaT Qcl QmV Qbj QcU QQ QaK QfR Qai Qcw Qac Qah Qaf Qao QJ QcP Qb4 QbE QN QG Qj1 Qau.
Import Qj4 QdG QcGg Qd5J QaX Qd9 QjM Qq5 QZ QnO QU Qak QaC.
Import panLang.
Open Scope N_scope.
Local Abbreviation Yj1:= (Yi guestFn_frame_start).
Local Definition startup_name(f:funname) :=bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark(p:prog 64) :=match p with Dec k _ _(Dec d _ _(Seq(Call _ f _)_)) =>bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
|_=>false end.
Local Definition startup_call_mark p:=Yb5y(strlit "frame_start")p.
Local Definition startup_tail_mark p:=Yb61 p||Yhqs p.
Local Example startup_origins_checked:YzL startup_body_mark YlH startup_name/\
YzL startup_call_mark startup_tail_mark YlH/\
excludes_site(YhY startup_body_mark YlH)(fun _=>true)QG.entry_call=true/\
excludes_site(YhY startup_call_mark startup_tail_mark)(fun _=>true)QG.entry_call=true/\
startup_body_mark QG.entry_call=false/\startup_call_mark QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition invokes_startup(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>startup_name f|_=>false end.
Local Example only_startup_call:List.forallb startup_call_mark(YeY invokes_startup QG.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example startup_body_checked:startup_body_mark Yj1=true.
Proof. reflexivity. Qed.
Local Lemma child_start_tail_exact p:Yhqs p=true ->p=Qgw.YXe.
Proof.
unfold Yhqs;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call&Zero).
apply Yb62 in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.
Local Definition prologue_name(f:funname) :=bool_decide(f=strlit "frame_prologue").
Local Definition prologue_mark(p:prog 64) :=match p with Seq _(Dec k _ _(Seq(If _(Dec v _ _ _)_)_)) =>bool_decide(k=strlit "msg")&&bool_decide(v=strlit "v")
|_=>false end.
Local Definition invokes_prologue(p:prog 64) :=match p with Call _ f _|DecCall _ _ f _ _=>prologue_name f|_=>false end.
Local Definition prologue_call:prog 64:=match Yj1 with Dec _ _ _(Dec _ _ _(Seq c _))=>c|_=>panLang.Skip end.
Local Example prologue_origins_checked:YzL prologue_mark YlH prologue_name/\
excludes_site(YhY prologue_mark YlH)(fun _=>true)QG.entry_call=true/\
prologue_mark QG.entry_call=false/\prologue_mark prologue=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example only_prologue_call:YeY invokes_prologue QG.entry_call=[prologue_call].
Proof. vm_compute;reflexivity. Qed.
Local Example prologue_route_checked:unique_route[declaration_tail;declaration_tail;seq_first]invokes_prologue Yj1 prologue_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh evaluate.
Theorem Ykwu {F}(start entry:state 64 F):code start=Yh ->reached QG.entry_call start Yj1 entry ->exists caller,Yl entry=Yl caller/\clock entry+1<=clock caller/\
(reached QG.entry_call start Yce caller \/
(reached QG.entry_call start Qgw.YXe caller/\reached Qgw.YXe caller Yj1 entry)).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0&P0) & (D1&P1) &E0&E1&Off0&Off1).
destruct(Yf2 _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Tick:clock(set_locals ls(dec_clock s))+1<=clock s).
{ destruct Enter as(vs&_&_&Nz);change(clock s-1+1<=clock s);lia. }
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc4 invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply Yb62 in Exact.
change(p=start_call)in Exact;subst p.
destruct(Yf2 _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent&pre&Path&InTail& [Tail|(g&a&l&r&Bad&_)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply Yb65 in Root;subst parent.
exists s;split;[reflexivity|split;[exact Tick|left]].
change(child_run(Seq start_call YuM)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|split;[exact Tick|right]].
unfold Qgw.YXe in InTail.
inversion InTail;subst;split;[exact Path|].
eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Edge].
Qed.
Import Qbz.
Theorem Ykwv {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start prologue en ->exists entry,reached QG.entry_call start Yj1 entry/\
Yl en=Yl entry/\clock en+1<=clock entry/\reached Yj1 entry prologue en.
Proof.
intros Code Visit.
destruct prologue_origins_checked as((D0&P0) &E0&Off0&Mk).
destruct(Yf2 _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit Mk)as(p&s&At&Edge& [Impossible|(f&args&ls&rt&Name&Call&Enter& ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_prologue p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(Yc4 invokes_prologue _ _ _ _ Code At Mark)as Member.
rewrite only_prologue_call in Member;destruct Member as[<-|[]].
destruct(YeG _ _ _ _ _ _ prologue_route_checked Code At)as(entry&Origin&Follow).
assert(Same:Yl s=Yl entry/\clock s=clock entry).
{ destruct Follow as(b1&u1&B1&R1&b2&u2&B2&R2&b3&u3&B3&R3&_& <-).
cbn in B1;injection B1 as<-;cbn in B2;injection B2 as<-;cbn in B3;injection B3 as<-.
cbn[Yi guestFn_frame_start body]in R1.
inversion R1;subst;clear R1;inversion R2;subst;clear R2;inversion R3;subst;split;reflexivity. }
destruct Enter as(vs&_&_&Nz).
exists entry;split;[exact Origin|split;[exact(proj1 Same)|]].
split;[rewrite<-(proj2 Same);change(clock s-1+1<=clock s);lia|].
exact(reached_child _ _ _ _ _ _(YdJ _ _ _ _ _ Follow)Edge).
Qed.
End QdNQ.
Module QdNR.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation driver:=(Yi guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgw QdNP.
Definition Ykww(p:prog 64):bool:=match p with|Seq(panLang.Call(Some(None,None))f[])(panLang.Return(Const _))=>bool_decide(f=strlit "frame_start")|_=>false end.
Definition before_child(f:mlstring):bool:=negb(named(List.map strlit["generic_call";"generic_create";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"start_child"])f).
Example child_paths:forallb(Yws[strlit "run_frames"]Ykww before_child)(functions guestAst)=true/\
excludes_site Ykww before_child QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma child_price(start s:S):mapped start ->reached QG.entry_call start YXe s ->outside_price start YXe s.
Proof.
intros M R e At.
destruct(YsZ _ _ _(proj1 child_paths)_ _ _ _(proj1 M) (proj2 child_paths)R ltac:(vm_compute;reflexivity))as(f&q&x&args&b&ls&rt&N&Ac&Here&En&Inside).
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(QdFD.Y1P x _ args b ls rt driver(path_mapped _ _ _ _ M Ac)En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(outside_driver start _(QcR.YbN _ _ _ _ _ _ _ _ _ Ac Here En)e(Yn _ _ _ _ _ _ Inside At)).
Qed.
End QdNR.
Module QdNS.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import finite_map.
Import QbEA Qci QdNP.
Definition harmless f:=Ykwl f&&negb(named(List.map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"verify_stateless_new_payload"])f).
Lemma Ykwx:forallb(YaG YkX harmless)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition routes p names:=forallb(fun q=>negb(YkX q))(Qci.subs p) &&forallb(fun f=>harmless f||named names f)(Qci.callees p).
Local Opaque harmless YkX.
Definition route_price(start:S)p(s:S)f:=forall q x args b ls rt,lreach p s q x ->YN q f args ->QJ.entry_call x f args b ls rt ->outside_price start b(set_locals ls(dec_clock x)).
Lemma destroy_matches:YkX clear_storage=true.
Proof. vm_compute;reflexivity. Qed.
Theorem outside_routes start p s names:mapped s ->routes p names=true ->
(forall f,named names f=true ->route_price start p s f) ->outside_price start p s.
Proof.
intros M R K e Visit;unfold routes in R;apply andb_true_iff in R as[No Calls].
destruct(YfX5 _ _ _ _ Visit)as[L|(q&x&f&args&b&ls&rt&L&H&E&Rest)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as X;cbn beta in X;rewrite destroy_matches in X;discriminate.
- pose proof(proj1(forallb_forall _ _)Calls _(YKc _ _ _ _(lreach_sub _ _ _ _ L)H))as X.
apply orb_true_iff in X as[A|N];[|exact(K f N q x args b ls rt L H E e Rest)].
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
pose proof(Yer _ _ Ykwx x f args b ls rt C E A)as Ex.
pose proof(YaU _ _ Ykwx b(set_locals ls(dec_clock x))_ _ C Ex Rest)as Z.
rewrite destroy_matches in Z;discriminate.
Qed.
Definition outside_writer start p f:=forall s,reached QG.entry_call start p s ->route_price start p s f.
Lemma delegate_body start p s f b:mapped start ->reached QG.entry_call start p s ->
(exists ps sh,FLOOKUP Yh f=Some(ps,(b,sh))) ->outside_body start b ->route_price start p s f.
Proof.
intros M R D K q x args bd ls rt L H E.
pose proof(Yn _ _ _ _ _ _ R(Yac _ _ _ _ L))as A.
pose proof(QdFD.Y1P x f args bd ls rt b(path_mapped _ _ _ _ M A)E D)as X;subst bd.
exact(K _(QcR.YbN _ _ _ _ _ _ _ _ _ A H E)).
Qed.
Lemma route_depth0_prepare start:mapped start ->outside_body start(Yi guestFn_set_delegation) ->outside_body start(Yi guestFn_depth0_prepare).
Proof.
intros M H0 s R.
refine(outside_routes start(Yi guestFn_depth0_prepare)s[strlit "set_delegation"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "set_delegation") (Yi guestFn_set_delegation)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_frame_prologue start:mapped start ->outside_writer start(Yi guestFn_frame_prologue)(strlit "move_ether") ->outside_body start(Yi guestFn_frame_prologue).
Proof.
intros M H0 s R.
refine(outside_routes start(Yi guestFn_frame_prologue)s[strlit "move_ether"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
Qed.
Lemma route_frame_start start:mapped start ->outside_body start(Yi guestFn_frame_prologue) ->outside_body start(Yi guestFn_frame_start).
Proof.
intros M H0 s R.
refine(outside_routes start(Yi guestFn_frame_start)s[strlit "frame_prologue"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "frame_prologue") (Yi guestFn_frame_prologue)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
Lemma route_process_message start:mapped start ->outside_body start(Yi guestFn_frame_start) ->outside_body start(Yi guestFn_depth0_prepare) ->outside_body start(Yi guestFn_process_message).
Proof.
intros M H1 H2 s R.
refine(outside_routes start(Yi guestFn_process_message)s[strlit "run_frames";strlit "frame_start";strlit "depth0_prepare"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|N]]];[ | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "run_frames") (Yi guestFn_run_frames)M R ltac:(vm_compute;do 2 eexists;reflexivity) (outside_driver start)).
- exact(delegate_body _ _ _(strlit "frame_start") (Yi guestFn_frame_start)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(delegate_body _ _ _(strlit "depth0_prepare") (Yi guestFn_depth0_prepare)M R ltac:(vm_compute;do 2 eexists;reflexivity)H2).
Qed.
Lemma route_process_create_message start:mapped start ->outside_writer start(Yi guestFn_process_create_message)(strlit "create_finish") ->outside_body start(Yi guestFn_process_message) ->outside_writer start(Yi guestFn_process_create_message)(strlit "increment_nonce") ->outside_writer start(Yi guestFn_process_create_message)(strlit "destroy_storage") ->outside_body start(Yi guestFn_process_create_message).
Proof.
intros M H0 H1 H2 H3 s R.
refine(outside_routes start(Yi guestFn_process_create_message)s[strlit "create_finish";strlit "process_message";strlit "increment_nonce";strlit "destroy_storage"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|N]]]];[ | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message") (Yi guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
Qed.
Lemma route_process_message_call start:mapped start ->outside_body start(Yi guestFn_process_create_message) ->outside_body start(Yi guestFn_process_message) ->outside_body start(Yi guestFn_process_message_call).
Proof.
intros M H0 H1 s R.
refine(outside_routes start(Yi guestFn_process_message_call)s[strlit "process_create_message";strlit "process_message"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|N]];[ | |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_create_message") (Yi guestFn_process_create_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
- exact(delegate_body _ _ _(strlit "process_message") (Yi guestFn_process_message)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
Qed.
Lemma route_process_transaction start:mapped start ->outside_writer start(Yi guestFn_process_transaction)(strlit "clear_account_preserving_balance") ->outside_body start(Yi guestFn_process_message_call) ->outside_writer start(Yi guestFn_process_transaction)(strlit "increment_nonce") ->outside_writer start(Yi guestFn_process_transaction)(strlit "create_ether") ->outside_writer start(Yi guestFn_process_transaction)(strlit "set_account_balance") ->outside_body start(Yi guestFn_process_transaction).
Proof.
intros M H0 H1 H2 H3 H4 s R.
refine(outside_routes start(Yi guestFn_process_transaction)s[strlit "clear_account_preserving_balance";strlit "process_message_call";strlit "increment_nonce";strlit "create_ether";strlit "set_account_balance"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|[N|[N|[N|[N|N]]]]];[ | | | | |discriminate];apply bool_decide_spec in N;subst f.
- exact(H0 s R).
- exact(delegate_body _ _ _(strlit "process_message_call") (Yi guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H1).
- exact(H2 s R).
- exact(H3 s R).
- exact(H4 s R).
Qed.
Lemma route_process_unchecked_system_transaction start:mapped start ->outside_body start(Yi guestFn_process_message_call) ->outside_body start(Yi guestFn_process_unchecked_system_transaction).
Proof.
intros M H0 s R.
refine(outside_routes start(Yi guestFn_process_unchecked_system_transaction)s[strlit "process_message_call"] (path_mapped _ _ _ _ M R)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite !Bool.orb_true_iff in N.
destruct N as[N|N];[ |discriminate];apply bool_decide_spec in N;subst f.
- exact(delegate_body _ _ _(strlit "process_message_call") (Yi guestFn_process_message_call)M R ltac:(vm_compute;do 2 eexists;reflexivity)H0).
Qed.
End QdNS.
Module QdNT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdj Qno QcP QbC Qcl QaEz Qaf Qao QaT Qax Qfe QaK Qam QCb Qah QaF3.
Local Opaque evaluate Yh guestAst.
Lemma Ykwy {F}(s t:state 64 F)v:evaluate(Yb9y,s)=(Some(panSem.Return v),t) ->Yy t=Yy s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem Ykwz {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start YaY en ->exists prep,reached QG.entry_call start preparation prep/\reached preparation prep YaY en/\Yy en=Yy prep.
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Yf2 _ _ _ D P QG.entry_call start en YaY C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybq2 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc4 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(Yko _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(Yko _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(Yko _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(Yko _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
exists u8;split;[exact P8|];split.
- eapply reached_child;[|exact Edge].
eapply reached_child;[|exact X5].
eapply reached_child;[|exact X6].
eapply reached_child;[|exact X7].
eapply reached_child;[apply reached_root|exact X8].
- change(Yy s=Yy u8).
assert(G5:Yy s=Yy u5)by(unfold YbA3 in X5;inversion X5;subst;reflexivity).
assert(G6:Yy u5=Yy u6)by(unfold YbA4 in X6;inversion X6;subst;reflexivity).
assert(G7:Yy u6=Yy u7).
{ pose proof(YP _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(Yb9y,One)))by(vm_compute;reflexivity).
unfold Y8J in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Ykwy _ _ _ H)end. }
assert(G8:Yy u7=Yy u8)by(inversion X8;subst;reflexivity).
now rewrite G5,G6,G7,G8.
Qed.
End QdNT.
Module QdNU.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import finite_map.
Import QbEA Qci QdNP QWn QU QdNS QdNT QaK Qdj QtK Qd5z QcUF.
Definition Ykx0(f:funname):=bool_decide(f=strlit "destroy_storage").
Lemma Ykx1:forallb(YqQ YkX Ykx0)(functions guestAst)=true/\
forallb(YaG(YhY YkX(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY YkX(fun _=>false))(fun _=>true)QG.entry_call=true/\
YkX QG.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykx2(start e:S):mapped start ->reached QG.entry_call start clear_storage e ->Y29 e ->QcT.YbM e YLM Ykl5.
Proof.
intros M R(tx&tab&Ts& (_&Slot) &Root).
destruct Ykx1 as(D&P&Top&Off).
destruct(Yf2 YkX(fun _=>false)Ykx0 D P QG.entry_call start e clear_storage(proj1 M)Top Off R destroy_matches)as(p&u&Path&_& [Bad|(f&args&ls&rt&N&Here&En&E)]);[discriminate Bad|].
unfold Ykx0 in N;apply bool_decide_spec in N;subst f.
destruct(YklB u _ _ _ _(YP _ _(proj1 M)_ _ Path)En)as(_&a&A).
refine(Ykhv e inner_limit(path_mapped _ _ _ _ M R)_ ltac:(vm_compute;reflexivity)).
exists tx,tab,a;refine(conj Ts(conj Slot(conj _(or_introl Root))));rewrite E;exact A.
Qed.
Theorem Ykx3:covered_starts(fun _ _ s0 k=>YiQy(set_clock k s0)1).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ)Yfy)).
intros input ctxt s0 k((D&Facts) &Meter&_).
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock k s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
exact(proj2(YjXt input ctxt s0 k 0 D U1 P1 Res(fun _=>conj Sys Tx))(N.le_0_l _)).
Qed.
Theorem Ykx4:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)YaY).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ(Yov 1 _ Ykx3))).
intros input ctxt s0 k((M&_) &Writers)depth Site.
destruct(Ykwz _ _(proj1 M)Site)as(prep&At&Step&Same).
refine(outside_routes _ YaY depth[strlit "set_delegation"] (path_mapped _ _ _ _ M Site)ltac:(vm_compute;reflexivity)_).
intros f N;unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
intros q x args b ls rt L H E e R.
pose proof(Yac _ _ _ _ L)as Lex.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Lex))as Mx.
pose proof(QdFD.Y1P x _ args b ls rt Yct Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
pose proof(QcR.YbN _ _ _ _ _ _ _ _ _ Lex H E)as V.
destruct(Writers _ _ _(YlO 1 _ _ _ _ At)(YlO 1 _ _ _ _ Step)Same(YlO 1 _ _ _ _ V))as(_&_&_&Empty&_).
right;refine(Ykx2 _ _ M(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ V R))_).
exact(Empty _(YlO 1 _ _ _ _ R)ltac:(change(1<=clock e+1);lia)).
Qed.
End QdNU.
Module QdNV.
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
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QagP Qaai QbWo QuU Qbo Qb2e QcE5 QcE6 QcEB QbXD QaD QrH QcQ QcEC Qb2f QTl QvE Qd0 QcA QTe Qb2b QbWn.
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Definition Ykx5(flag:bool)(p:prog 64):bool:=match p with|Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=edit_name flag)
|_=>false end.
Section Edit.
Variable flag:bool.
Local Abbreviation cut:= (before_mark(Ykx5 flag)Ypl).
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YOF allowed cut=true/\
(keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. destruct flag;vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=(if flag&&negb balance then[edit_args balance]else[]) /\
FLOOKUP Yh(edit_name balance)=Some(edit_params balance,(YqO balance,One)).
Proof. destruct flag,balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:code caller=Yh ->args=edit_args balance ->Ya caller(strlit "sender")key ->QJ.entry_call caller(edit_name balance)args body ls rt ->body=YqO balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem Ykx6 target(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>Ycy bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YhJ tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS price ->reached YfS price Ypl s ->caller_path(Ykx5 flag)target e Ypl s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall balance u v r,reached YfS price(YqO balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(YqO balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YJ<=w2n bo ->
(forall b len a,regions b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory v a=memory u a) ->watch u ->watch v) ->
(forall u v r,reached YfS price YrI u ->evaluate(YrI,u)=(Some(panSem.Return r),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp Site))as Ms.
destruct(Yz0 _ _ _ _ _ Path)as(last&Before&Last).
destruct(YBb _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YW0 start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)]. split;[change(Ycy bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YhJ tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlF cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeU cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y6Z(Ykx5 flag)Ypl s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yl z)eq_refl).
pose proof(Yc2 _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(YfF _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct(flag&&negb balance)%bool;[destruct Actual as[Eq|[]]|contradiction].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YiR _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaO _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrI,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)]. exact(conj Lz(conj Cz(Yemt bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(YbV 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)]. split;[exact Lz|split;[exact Cz|]];unfold YhJ,Yd7,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y2V _ s pair(proj1 Ms)YOF allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydti;exact(YcsU cut s pair p Sp).
Qed.
End Edit.
End QdNV.
Module QdNW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QuU.
Local Abbreviation mark:=(Yfd "acct").
Import Qb2f QdNV.
Section Site.
Variable flag:bool.
Variable target:prog 64.
Local Example shape_checks:first_before mark(Ykx5 flag)YsR=Some second_account_site/\
arithmetic_prefix mark YsR=true/\spine_slot mark(strlit "sender")YsR=true/\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]Ypl.
Proof. destruct flag;vm_compute;repeat split;reflexivity. Qed.
Import Qb2e QTe QcQ.
Theorem Ykx7 input ctxt s0 k out p e lower key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YsR p ->caller_path(Ykx5 flag)target e YsR p ->lower<=clock e ->Ya p(strlit "sender")key ->exists bound,reached YsR p Ypl bound/\
caller_path(Ykx5 flag)target e Ypl bound/\
Ya bound(strlit "sender")key/\
forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),w2n YG<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->query_owned regions key ->Ycy bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->Ycy bs pl rows n bo arr tx log buf regions bound/\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\
(forall b len a,regions b len ->YB b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhJ tx storage p ->YhJ tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First&Pure&Slots&Shape).
destruct(YwK mark(Ykx5 flag)_ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y6V _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(YxA _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YPw(Ykx5 flag)target e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]Ypl eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yi guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YEv input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+intros storage Below Above Empty.
assert(Ee:YhJ tx storage en).
{ change(YhJ tx storage s);unfold YhJ,Yd7,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)Low Tx Key U P Ls Ce Q Name Run ltac:(lia)Below Above Ee).
Qed.
End Site.
End QdNW.
Module QdNX.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QagQ QdH Qbm QcJ QZ QbWn QzJ Qli QdNB QjK QdJX Qax Qci Qaa Qug.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Definition Ykx8 f:=copy_allow f||in_list point_reach f.
Example edit_closed:forallb(YaG YkX Ykx8)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ykx9 {F} p(s t:state 64 F):code s=Yh ->excludes_site YkX Ykx8 p=true ->reached p s clear_storage t ->False.
Proof.
intros C X At;pose proof(YaU _ _ edit_closed _ _ _ _ C X At)as Bad;vm_compute in Bad;discriminate Bad.
Qed.
Theorem YkxA {F} root(start b t:state 64 F)balance hp:mapped start ->reached root start(YgPi balance)b ->Yo b hp ->w2n hp<=w2n Yz ->YgPk b balance ->reached(YgPi balance)b clear_storage t ->exists mid,reached root start YwT mid/\reached YwT mid clear_storage t/\
YdVr b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yz/\
Ya mid(strlit "a")hp/\ FLOOKUP(locals mid)(strlit "addr")=FLOOKUP(locals b)(strlit "addr").
Proof.
intros M R H Hi Amount Run;pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Bad|(u&Copy&Rest)]];[discriminate Bad|exfalso;refine(Ykx9 _ _ _(proj1 Mb)_ Bad);vm_compute;reflexivity|].
destruct(YdVt b u hp Mb H Hi Copy)as(A&Room&G&Old).
destruct(seq_head _ _ _ _ _ Rest)as[(Bad&_)|[Bad|(mid&Put&Commit)]];[discriminate Bad|exfalso;refine(Ykx9 _ _ _(proj1(YQ _ _ _ _ Copy Mb))_ Bad);destruct balance;vm_compute;reflexivity|].
assert(Width:forall v,eval u(YgPg balance)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v Ev;destruct balance.
- destruct(Yc5 b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
change(FLOOKUP(locals u)(strlit "amount")=Some v)in Ev;rewrite Bind in Ev;cbn[YD7]in Ev;rewrite FLOOKUP_UPDATE in Ev.
specialize(Amount eq_refl v Ev);lia.
- pose proof(YgPj u _ _ v Ev);lia. }
set(off:=YgPf balance);assert(Small:off<=8)by(unfold off,YgPf;destruct balance;lia).
assert(At:w2n(hp+n2w off)%w=w2n hp+off)by(apply Yq;pose proof(w2n_lt Yz);lia).
destruct(YLG _ _ u mid None _ 32(Ybe u _ hp(n2w off)A)ltac:(rewrite At;pose proof(w2n_lt Yz);lia)Width Put)as(Gm&Writes).
exists mid;split;[eapply reached_child;[eapply reached_child;[exact R|apply seq_right_run;exact Copy]|apply seq_right_run;exact Put]|].
split;[exact Commit|split].
2: { split;[exact Room|].
destruct(Yc5 b u(Some(strlit "a"))(strlit "acct_copy")[Var Local(strlit "a")]Copy)as(pc&ls&sh&val&z&_&_&_&Bind).
pose proof(proj1(YeWy u mid _ _ Put))as L.
split;[unfold Ya;rewrite L;exact A|rewrite L,Bind;cbn[YD7];rewrite FLOOKUP_UPDATE;reflexivity]. }
split;[rewrite Gm;exact G|].
intros a Low;rewrite Writes;[apply Old;exact Low|left;lia].
Qed.
End QdNX.
Module QdNY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QbWn QagP Qaai QbWo QuU Qbo QTe Qb2e QcE5 QjK QaM QdNX Qli QdJX Qci Qaa.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Theorem YkxB input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(YqO balance)s ->
(forall en nib,reached Yas out(Yi guestFn_get_account)en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->reached(YqO balance)s clear_storage t ->lower<=clock t ->exists mid,reached(YqO balance)s YwT mid/\
reached YwT mid clear_storage t/\
Ycy bs pl rows n bo arr tx log buf regions mid/\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\
(forall b len a,regions b len ->YB b len a ->memory mid a=memory s a) /\
Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhJ tx storage s ->YhJ tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YqO balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(step_call(strlit "a")One(strlit "get_account") [Var Local(strlit "addr")] (YgPi balance)s YkX clear_storage t ltac:(destruct balance;vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Run)as[(pc&ls&rt&Ent&At0)|(pc&ls&rt&value&z&Ent&Get&Shape&Ret&Rest)].
{ pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Ms)Ent)as E;change(pc=Yi guestFn_get_account)in E;subst pc.
exfalso;refine(Ykx9 _(set_locals ls(dec_clock s))_(proj1 Ms)_ At0);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Self(bound_run _ _ _ _ _ _ _ _ _ Ent))as Enter.
pose proof(reached_child _ _ _ _ _ _ Self(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Get Shape Ret))as Next.
destruct Ent as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with reached _ ?st _ _=>set(b:=st)in*end.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(YaE _ _ _ _ Rest)as Rem;change(clock t<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Amount:YgPk b balance).
{ intros Bal x X;apply(YgPn start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(YkxA _ s b t balance h Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yo mid top)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbg.reached_byte_order _ _ _ _ At);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid;split;[exact At|split;[exact Commit|split]].
- exact(YZ0 b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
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
exact(Yemt bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QdNY.
Module QdNZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly.
Import panLang.
Import QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX QfV Q8t Qk2 Q4Z Q8V QaYG Q3e QNh Q41 QjR Qc2 QaM Qai Qa7 Qbv QG Qav Qru Qon QaZJ Qd7 Qhc QZ Qcq QeH QaD QaZM QaZN QdQ QaQ QbQ QaW QaP QaZO QbA QaZP Qa3 Qas QDP Qdc Qf0 Qrj Qag Qgr Qb3 QgU Qaaf Qaag Qi5 Qab Qaak Qaam Qay Qak QY QAD Qbm QaZ QRF QWn Qaal Qbe Qah QbJ QgG QdNA QdJX QjK Qli Qug Qax Qaf Qaa Qci QcT.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qar QDP Qgr Qcq QaD QgU Qb1 Qdc Qbq QcK Qbd QaW Qad Qae QZ Qbs Qcm Qaq QY QaH.
Open Scope N_scope.
Import QHq Qcj Qas QbA Qa9 Qa3 QbP QbQ Qez Qb30 Qig Qfd Qd8 QTx Qdh Qhz QauC QQ.
Import Parameters.
Import QFl QHm.
Import Ast.
Import QcE7 Qi5 QFo QT Qez Qac QN QJ QU Qcy Qaz QaQ Qab QcE8 QcE9 QAD Qbm QaB Qeb QaW Qaf Qay.
Import extra.
Import QcEA Q61 QbPE QWn QcQ Qaam Qah Qaai QRF Qaw QaB QcJ QgG QcEB QdNB.
Local Ltac avoid_wd C R:=exfalso;lazymatch type of R with reached ?a ?st _ ?t=>refine(wd_no a st t C _ R);vm_compute;reflexivity end.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Theorem YkxC(s e:state 64 F)val:mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor extra storage s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->reached commit s clear_storage e ->Y29 e.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q(Lu&Cu&J&Cap&Sl&Rt)A V Run.
destruct(seq_head _ _ _ _ _ Run)as[(Bad&_)|[Lft|(u&Write&Rest)]];[discriminate Bad|avoid_wd(proj1 M)Lft|].
destruct(Yd4p s u(strlit "set_account") (Var Local(strlit "addr")) (Var Local(strlit "a")) (Yi guestFn_set_account)key val(proj1 M)ltac:(vm_compute;reflexivity)A V Write)as(en0&fin0&rv0&Exec0&K0&Val0&Entry0&Exit0).
assert(Me0:mapped en0)by(change(mapped(Yl en0));rewrite Entry0;exact M).
destruct(YaD(YEf TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ en0 fin0 rv0 eq_refl Exec0)as(u0&Put0&End0).
pose proof(eq_trans Exit0(YjL _ _ _ _ End0))as Out0.
destruct(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor extra storage s en0 Entry0(conj Lu(conj Cu(conj J(conj Cap(conj Sl Rt))))))as(L0&C0&J0&Cap0&Sl0&Rt0).
destruct(ordinary_sender_write_call en0 u0 bs pl rows n bo arr tx log buf cell dir floor extra(Var Local(strlit "addr"))(Var Local(strlit "a"))key val
Me0 L0 C0 Low Past Tx Floor Cell Buf Code J0 Cap0 K0 Val0 Q Put0)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl0)as(Sv&Root).
pose proof(YQ _ _ _ _ Write M)as Mu.
lazymatch type of Rest with reached(DecCall ?key0 ?sh0 ?f0 ?xs0 ?tail0)_ _ _=>destruct(step_call key0 sh0 f0 xs0 tail0 u YkX clear_storage e ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rest)as[(body&ls&rt&Ent&At)|(pc&ls&sh&v&mid& (vs&Args&L&_) &Call&_&_&Tail)]end.
{ pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mu)Ent)as E;change(body=Yi guestFn_acct_is_empty)in E;subst body;avoid_wd(proj1 Mu)At. }
rewrite(proj1 Mu)in L;lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbV 8(strlit "acct_is_empty")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 Mu)Call)as Data end.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
set(b:=set_var(strlit "e")v(set_locals(locals u)mid))in Tail.
pose proof Lv as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybn _ _ _ _ _ Tr InPeer)as(xs&q0&ys&Eq& (Access&Field) &_).
assert(Up:Y29 b).
{ exists tx,storage;unfold Yan,Yd7,Yj;change(globals b=globals u)in G;change(memory b=memory u)in Mem;change(memaddrs b=memaddrs u)in D.
rewrite G,Mem,D;change(FLOOKUP(globals(Yl u))(strlit "ts")=Some(ValWord tx) /\
(memaddrs(Yl u)(tx+n2w 32)%w/\memory(Yl u)(tx+n2w 32)%w=Word storage) /\memory(Yl u)(storage+n2w 56)%w=Word(n2w 0)).
rewrite Out0;refine(conj Ts(conj(conj Access Sv)_));exact(eq_trans Root Rt0). }
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Call Mu)).
destruct(seq_head _ _ _ _ _ Tail)as[(Bad&_)|[Test|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YQ _ _ _ _ E Mb))Done].
destruct(reached_step _ _ _ _ Test)as[(Bad&_)|(q&x&Edge&Later)];[discriminate Bad|].
inversion Edge;subst.
match type of Later with reached(if ?cond then _ else _)_ _ _=>destruct cond;[|avoid_wd(proj1 Mb)Later]end.
destruct(YR8 _ _ _ _ _ Later)as[(Bad&_)|(body&ls1&rt&Ent&At)];[discriminate Bad|].
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mb)Ent)as Eq1;change(body=Yi guestFn_destroy_account)in Eq1;subst body.
destruct(seq_head _ _ _ _ _ At)as[(Bad&_)|[First|(z&E&Done)]];[discriminate Bad| |avoid_wd(proj1(YQ _(set_locals ls1(dec_clock b))_ _ E Mb))Done].
destruct(YR8 _ _ _ _ _ First)as[(Bad&_)|(bb&ls2&rt2&Ent2&At2)];[discriminate Bad|].
destruct(YklB(set_locals ls1(dec_clock b))_ _ _ _(proj1 Mb)Ent2)as(-> &_).
destruct(YjVH(set_locals ls2(dec_clock(set_locals ls1(dec_clock b))))_ _(proj1 Mb)At2 ltac:(vm_compute;reflexivity))as(_& ->).
exact Up.
Qed.
End SenderCommit.
End QdNZ.
Module QdNa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5 Q9D QbWn QagP Qaai QbWo QuU Qbo QTe Qb2e QcE5 QcE6 QcEB QbXD QaD QrH QcQ QdNY QdNZ QdNX QdJX Qli QaM Qci QWn.
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Theorem YkxD input ctxt s0 k out price s t lower balance bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS price ->reached YfS price(YqO balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached Yas out(Yi guestFn_get_account)en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YhJ tx storage s ->reached(YqO balance)s clear_storage t ->lower<=clock t ->Y29 t.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(Yn _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YkxB input ctxt s0 k out s t lower balance bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)as(mid&Visit&Commit&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YW0 start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(YaE _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Yvg input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(Yn _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp(Yn _ _ _ _ _ _ Site Visit)))as Mm.
destruct(seq_head _ _ _ _ _ Commit)as[(Bad&_)|[Call|(u&Exec&Done)]];[discriminate Bad| |exfalso;refine(Ykx9 _ _ _(proj1(YQ _ _ _ _ Exec Mm))_ Done);vm_compute;reflexivity].
destruct(YR8 _ _ _ _ _ Call)as[(Bad&_)|(body&ls&rt&Ent&At)];[discriminate Bad|].
pose proof(Qci.entry_body _ _ _ _ _ _(proj1 Mm)Ent)as E;change(body=Yi guestFn_modify_state_commit)in E;subst body.
destruct Ent as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A,V;rewrite A,V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yi guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Arg:Ya(set_locals ls(dec_clock mid))(strlit "addr")key/\Ya(set_locals ls(dec_clock mid))(strlit "a")copied).
{ unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <-;split;reflexivity. }
exact(YkxC bs pl rows n bo arr tx log buf cell dir floor regions key storage(set_locals ls(dec_clock mid))t copied Mm
ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage mid(set_locals ls(dec_clock mid))eq_refl(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))) (proj1 Arg) (proj2 Arg)At).
Qed.
End QdNa.
Module QdNb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg Qcf QcP.
Local Abbreviation mark:=(Yfd "sender").
Import Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QaB QbT.
Import Qb2c Qb2N QFg Qc5.
Local Abbreviation check:= (Yi guestFn_check_transaction).
Import Q9D QcED QcEI QcEK QTe QbXD QcEG QcEL QcEN QdX QhQ QdNW QdNV QdNa Qb2f QbWn QWn.
Definition edit_f(flag:bool):=if flag then strlit "set_account_balance" else strlit "increment_nonce".
Definition edit_x(flag:bool):list(exp 64):=if flag then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Theorem YkxE flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)key in
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycy bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\YhJ tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out YfS p ->caller_path(Ykx5 flag)target e YfS p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->reached YfS p body(set_locals ls(dec_clock e)) ->QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->reached body(set_locals ls(dec_clock e)) (Yi guestFn_destroy_storage)t ->lower<=clock t ->Y29 t.
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp&Cp&Ep)PathB Ent Destroy TimeT.
destruct(YPw(Ykx5 flag)target e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")YaeK YsR eq_refl Path)as(pc&ls0&rt0&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yh)by(exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yaj p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9D.check_decl Look)as ->.
set(en:=set_locals ls0(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9D.Yena p vs check ls0 rt0 C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt0);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value
D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz&Cz&Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
assert(Re:reached YfS p YsR bound)by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
assert(High:forall b len,regions b len ->w2n bs<=w2n b)by(intros b len[[_ Hi]|[-> ->]];lia).
destruct(Ykx7 flag target input ctxt s0 k out bound e lower key D U P Out(Yn _ _ _ _ _ _ Site Re)Tail Cut Sb)as(q&Seen&Way&Send&Transfer).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor regions SB ltac:(lia)Low Buf ltac:(lia)High Q Lz Cb)as(Lq&Cq&_&Saved).
pose proof(Saved storage ltac:(lia)Above Ez)as Eq.
pose proof(Yn _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YW0 start p lower bo M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Out Site)ltac:(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root YfS p))as(Jp&_);rewrite J in Jp;injection Jp as<-.
destruct(Ykx6 flag target(fun _=>True)input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above High
ltac:(auto)ltac:(auto)ltac:(auto) (conj Lq(conj Cq Eq))Logic.I)as((Le&Ce' &Ee) &_).
assert(Name:Ya e(strlit "sender")key).
{ unfold Ya;rewrite(QSq.YxA _ _ _ _ _(strlit "sender")Way ltac:(destruct flag;vm_compute;reflexivity));exact Send. }
pose proof(YP _ _ C _ _(cut_path_reaches _ _ _ _ _ Path))as CodeE.
destruct(QcED.sender_edit_entry flag e(edit_x flag)body ls rt key CodeE eq_refl Name Ent)as(-> &Addr).
set(ent:=set_locals ls(dec_clock e))in*.
exact(YkxD input ctxt s0 k out p ent t lower flag bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Out Site PathB Bo(proj1(Names _ _ PathB))ltac:(intros en1 nib At1 Nib NB b len O;specialize(High b len O);lia)SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Addr Le(withdrawal_scan_catalog_frame e ent _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ce')Above Ee Destroy TimeT).
Qed.
End QdNb.
Module QdNc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK QWn Qtn Qj0 Qkr Qjn Qb3D QbI QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QcG6 SiteTracker QdDj.
Import QdNV QdNb Q6u QnD Qd0.
Section Edit.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Fixpoint edit_spine(p:prog 64):bool:=match p with|Seq a b=>if Ykx5 flag p then negb(mentions f b)else negb(mentions f a)&&edit_spine b|Dec _ _ _ b=>edit_spine b|DecCall _ _ g _ b=>negb(bool_decide(g=f))&&edit_spine b|_=>false end.
Lemma YkxF {F}(en e:state 64 F)p q args:edit_spine p=true ->lreach p en q e ->YN q f args ->exists tail,caller_path(Ykx5 flag)(Seq(panLang.Call(Some(None,None))f args)tail)e p en.
Proof.
revert en;induction p;intros en Check At Here;cbn[edit_spine]in Check;try discriminate Check.
all:lazymatch type of At with|lreach(Seq ?a ?b)_ _ _=>destruct(Ykx5 flag(Seq a b))eqn:H in Check;
[apply negb_true_iff in Check;destruct(lreach_seq _ _ _ _ _ _ _ At Here)as[First|(z&Run&Bad)];
[|rewrite(Yk3C _ _ _ _ _ _ Bad Here)in Check;discriminate];unfold Ykx5 in H;destruct a;try discriminate H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end;destruct(lreach_plain _ _ _ _ _ First)as(-> & ->);destruct Here as(-> & ->);exists b;apply at_mark;exact H|apply andb_true_iff in Check as(No&Next);apply negb_true_iff in No;destruct(YK2 _ _ _ _ _ _ _ At Here No)as(z&Run&Rest);destruct(IHp2 z Next Rest Here)as(tail&Way);exists tail;eapply after_seq;eassumption]
|lreach(Dec _ _ _ _)_ _ _=>destruct(lreach_dec _ _ _ _ _ _ _ _ _ At Here)as(v&Read&Sh&Rest);destruct(IHp _ Check Rest Here)as(tail&Way);exists tail;eapply after_dec;[reflexivity|exact Read|exact Sh|exact Way]
|lreach(DecCall _ _ _ _ _)_ _ _=>apply andb_true_iff in Check as(No&Next);destruct(YgU _ _ _ _ _ _ _ _ At)as[(-> &_)|(pc&ls&rt&val&mid&Call&Run&Sh&Rt&Rest)];
[destruct Here as(-> &_);apply negb_true_iff in No;assert(X:bool_decide(f=f)=true)by(apply bool_decide_spec;reflexivity);congruence|destruct(IHp _ Next Rest Here)as(tail&Way);exists tail;eapply after_bind;[reflexivity|exact Call|exact Run|exact Sh|exact Rt|exact Way]]end.
Qed.
End Edit.
Section Site.
Variable flag:bool.
Local Abbreviation f:=(edit_f flag).
Lemma Yi8Q {F}(en e:state 64 F)q args:lreach Yai en q e ->YN q f args ->exists mid tail,evaluate(Qc2.fresh_tx_call,en)=(None,mid) /\args=edit_x flag/\
caller_path(Ykx5 flag)(Seq(panLang.Call(Some(None,None))f args)tail)e(Ydg false)mid.
Proof.
intros Path Here.
assert(All:allcalls f Yai=[edit_x flag])by(destruct flag;vm_compute;reflexivity).
pose proof(YfF _ _ _ _ _ _ Path Here)as A;rewrite All in A;destruct A as[Eq|[]].
rewrite Yh9g in Path.
destruct(YK2 _ _ _ _ _ _ _ Path Here ltac:(destruct flag;vm_compute;reflexivity))as(mid&Run&Rest).
destruct(YkxF flag mid e(Ydg false)q args ltac:(destruct flag;vm_compute;reflexivity)Rest Here)as(tail&Way).
exists mid,tail;exact(conj Run(conj(eq_sym Eq)Way)).
Qed.
End Site.
End QdNc.
Module QdNd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Import panLang.
Import QHm Q3B Q6d Qvh QSY Q4j QdK Qav Q3C Q4y QgN Qbg Qb3 QT QaM QRc Qah.
Import Q4k QpH Q6z Q5i QN3 QaN Qml QnD Qau QbP Qtx Qaw ProtectedGlobal Qa2 Qam QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QHT QiB QpT Qd7 Qon Q7Q QYj Q61 Q3D QSq Qcf Q7D Qbp Q5D QW5 Qfc Q8x QOL QbI QjF QaV.
Import extra.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB QbT.
Import Qb2c QFg Q9D QuU.
Import QcEK QcEy QcFR QcED QcFS Qb2u Qay QcFU QcFV QcFN QbX6 QcFT QgF QYj QPO QRc Qcj Q5D QcFP QcFO QpE Qlo QPI QJP QjR QcFB QcF8 Qcb QcFQ Qb2f Qgo Qbi QaT Qkh QXD QcE4 QcEO Q8J QTe Qag QeH Qa7 QN3 Qb2N QHT QcEG QbWt QdX QhQ Qob Qb7 QbXD QSq QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qam Qdp QbW Qq9 Qmr Qc2 Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QnD QiB QP8 Qb1 Qar Qez QaN QeD Qa4 QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN.
Import Parameters.
Import QL7 Qez Qb1 Qar QG QN QT QJ Qaf QQ Qab Qaa QaV QbJ Qae.
Import QcEQ QHT Qam QnD Qca Qc2 QaB Qay Qda Qai QcFR QcEa QcEZ Qcb QcFW QcFi.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import QdNV QdNb QcR QWn.
Section Site.
Variable flag:bool.
Local Example edit_price_path:first_before(Yfd "price")(Ykx5 flag)(Ydg false)=Some YfS.
Proof. destruct flag;vm_compute;reflexivity. Qed.
 
Theorem YkxG tail body ls rt t input ctxt s0 k first en m e lower bs pl rows n bo arr ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=Yga first bo arr pl rows n bs ws in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) ->
(forall u v r,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) ->reached QG.entry_call start Yai en ->evaluate(Qc2.fresh_tx_call,en)=(None,m) ->caller_path(Ykx5 flag) (Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)e(Ydg false)m ->lower<=clock e ->mapped first ->YnC start first bo arr ->w2n ws+8<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->QJ.entry_call e(edit_f flag)(edit_x flag)body ls rt ->reached body(set_locals ls(dec_clock e)) (Yi guestFn_destroy_storage)t ->lower<=clock t ->Y29 t.
Proof.
intros D start guard U P Seed Body Input At Fresh Path Time Mf Output Low Sponge Bo Arr Code Ent Destroy TimeT.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(Ycp _ _ _ U P)as(Up&Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(Yhoj _ _ Fresh);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter)by(intros iter T R;exact(Input iter ltac:(lia)R)).
destruct(Yhn7 start first(lower+1)bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)as(decoded&recipient&Dec& (Named&Rc&Rng&RF&hp&fp&sp&Ap&_&Room) &Al&KR).
destruct(YwK(Yfd "price") (Ykx5 flag)_ _ _ _ _ Path edit_price_path)as(p&Head&Tail).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(Yhok input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Seed Body Input At Named Fresh Head ltac:(lia)Mf Output Low Sponge Bo ltac:(lia))as(key&ts&log&buf&dir&floor&Sender&Fit&Q&Fl&Buf&Size&L&C&BoP&J&Qs&Ls&Hts&PriceWords&storage&Above&Empty).
assert(Rm:reached QG.entry_call start(Ydg false)m)by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(Yn _ _ _ _ _ _ Rm(cut_path_reaches _ _ _ _ _ Head))as Rp.
destruct ProofBatch0117.QcE4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc4 Yh2 _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
set(target:=Seq(panLang.Call(Some(None,None))(edit_f flag)(edit_x flag))tail)in*.
assert(To:reached YfS p body(set_locals ls(dec_clock e))).
{ eapply QcR.YbN with(f:=edit_f flag)(args:=edit_x flag)(rt:=rt);[eapply reached_child;[exact(cut_path_reaches _ _ _ _ _ Tail)|apply seq_left_run]|split;reflexivity|exact Ent]. }
exact(YkxE flag target body ls rt t input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage
D U P Ro Site Tail Time BoP J Sponge ltac:(lia)Arr Fl ltac:(lia)Low Size Code Fit Qs Sender Above(conj Ls(conj C Empty))To Ent Destroy TimeT).
Qed.
End Site.
End QdNd.
Module QdNe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7d Qca Qcq QeR QG Qdw Qb2 Qa4 Qdp Qahn QqW Qp3 QGu Qb7 Qsh Qa7 Qag QQ Qaj Qaf QJ QN QT Qab Qaa QU Qav Qai Qan Qaz QaD QY Qlg Qany Qane Qu7 Qac Qbp QaN.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import Qbz Qxt QbXE Qb2M Qd9 Qag QoO Qqt QbW QaX QG QQ QN QT QJ QaM Qai Qab Qgo Qaa Qah Qa4.
Import alignment.
Import Qdw Qdp Qex QRv QcD.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qdl Qan Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah QaB Qgi QaX Q7Z Qgz Qb2 QeC.
Import words alignment.
Import QFl QFo QsG QsO Qd8 Qdh Qfd Qog Qgn Qgc Qcz Qan QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz QaH Qcy QaP QHm Q3B Q6d Qvh QSY Q4j QdK Q3C Q4y QgN Qbg Qb3.
Import Q4k QpH Q6z Q5i Qml QbP Qtx ProtectedGlobal Qa2 QCE Qbz.
Import Q60 QPL Q6Z Q4M QqZ QCm QPO QgF QwB QaG QmO QF5 Qkg QcP Q7u Q7v QpT Qd7 Q7Q QYj Q61 Q3D Q7D Q5D QW5 Qfc Q8x QOL QbI.
Import Q9X Qb2b Q2O Qbe Q9C Qet SiteTracker QuX Qew Qfw QiA QbB.
Import Qb2c QFg Q9D QuU Qb2f Qkh QcE4 QcEO Q8J QTe QeH Qa7 QN3 Qb2N QcEQ QcER Qob Qb7 QcES Qw1 QBT QBL Qff Qb2 Qlo QRk Qjn Qb28 Qb29 Qb1z Qb2G Qb2g Qb2W QRc QSq QcET Qb2u QcFW QpE QcFB QcFN QPI QbX6 QcFT QIL QcFk QcFm QcFl QXD Qcb Qb38 QcFn QSS Qxt Qlg Qqt QHr QcFt QcFv QEU QaE Qat Qah Qgo Qau Qcw QcG QbT QZ Qbi Qb62 QoO QWI QWS Qa1 Qag QJP QVE QaX QbC Qbp QaT QLG Qb1L Q8h Qcf Qao QG QJ QN QT QU QQ Qab Qaa Qav Qaj Qbj Qaf Qai QcA QaM Qdp QbW Qq9 Qmr Qca QvV QD3 Qon QY Qae Qad QeC Qax Qmw Qac QGR QTk QGG QiB QP8 Qb1 Qar Qez QeD QjF Qbm Qaw QZA Qc5 Qbr QaB QaV QbN QHT QnD Qc2 Qa4 QaN Qdg Qam.
Import QoO Qxt QMu QTZ Qdw Q6u.
Open Scope N_scope.
 
Theorem YkxH input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yai sc ->lower<=clock sc ->exists b sys bo arr pl rows n bs cell,reached QG.entry_call start YaV b/\lower<=clock b/\
reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys/\lower<=clock sys/\
globals sys=globals b/\memory sys=memory b/\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\Ya b(strlit "pl")pl/\
w2n YG<=w2n cell/\w2n cell+8<=w2n bs/\YbR b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(YIm start sc M Site)as(init&head&ordinal&ls0&val&last&Seen&ToEn&_).
pose proof(YaE _ _ _ _ ToEn)as Ti.
destruct(Yhp8 input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia)ltac:(lia))as(b&bret&h&hret&Rb&_&Beacon&_&_&Ch&Hist&Ci&_).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S&A).
pose proof Beacon as Run;rewrite A in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid0&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yh(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Yi guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as Eq;subst pc.
assert(Rsys:reached YaV b(Yi guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached YaV b Yj8 b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkH _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(YaE _ _ _ _ Rsys)as Tsb.
destruct(Yhp5 input ctxt s0 k b _ lower D Rb Rsys ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&cell&Ws&Pl&Sp&Lo&Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End QdNe.
Module QdNf.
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
Import QT Qag QU Qca Qan QaM QQ Qab QJ Qaa QN Qaq Qam QiB.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qaj Qav QQ QaK QaF Qaa Qac Qct Qam Qab QaM QU Qer QdF Qan Qaz Qbv Qej Qey QaB QkF Qch QvN QbQ1 QwX Qvp Qv5 Qia Qjd Qjj QmX Qjv Qet Qb2 QbW Qdw Qa7 Qb7 Qaq Qdp Qex Qfr Qi8 QbRV QbRU QtP Qca Qwm QfJ Q0u QcE3 QZK QiB QpT QXD Q6u QpE QPI QIL QcFt QSM Qlg Qqt QRv QcG3 QcG4 QwI QJp Qur QGe QcHC Q4F QcHD QbWe QJi QcHI QMy QTK QcHK QcHL QcHM QcHN Qc2y.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import QND QcHO QcHP QlA Qc2z QcC6 QdNe QbXK QcBt.
Definition YkxI(start en:state 64 HostMemory.HostMemory)lower:=exists b bo arr pl rows n bs ws,let guard:=Yga b bo arr pl rows n bs ws in(forall init,reached QG.entry_call start(Seq Yek Yfu)init ->guard init) /\
(forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->guard u ->guard v) /\
(forall iter,lower<=clock iter ->reached QG.entry_call start YdB iter ->YyP iter) /\
mapped b/\YnC start b bo arr/\w2n ws+8<=w2n bs/\
w2n YG<=w2n bs/\w2n bs+80<=w2n bo/\w2n bo<=w2n arr/\w2n(YE bs)+64<=w2n arr+128/\guard en.
Theorem YkxJ input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yhp start(lower+1) ->reached QG.entry_call start Yai en ->lower+1<=clock en ->YkxI start en(lower+1).
Proof.
intros D start U P Res64 Ren Time.
assert(Res:YhsX(fun ws=>w2n YG<=w2n ws)start(lower+1)).
{
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res64 b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhTL input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgQv YkW sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(YhiA input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv
D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhhq YkW sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
}
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(YkxH input ctxt s0 k en(lower+1)D U P Ren Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(Yn _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(YekO input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(YekR input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9p input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(YhpB input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(Yexl input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:Yga b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YQx b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&BodyGap&Spans).
destruct(YXx start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXN input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yal _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")Ydm Yoc=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yal _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm Yoc=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(Yj8,b)=(None,bret) ->lower+1<=clock bret ->
(Yga b bo arr pl rows n bs ws b/\YjT b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws bret/\YjT bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaV b Yj8 b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y2u input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(Yn _ _ _ _ _ _ Rb CallAt)(YP _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YP _ _(proj1 M)_ _ Rbefore)(Yn _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YkM b Yjs h ->evaluate(Ygx,h)=(None,hret) ->lower+1<=clock hret ->
(Yga b bo arr pl rows n bs ws h/\YjT h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->Yga b bo arr pl rows n bs ws hret/\YjT hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yjs h Ygx h).
{ change(reached(Seq Ygx YhQ)h Ygx h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y2u input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low
Rs(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YP _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(Yn _ _ _ _ _ _ ToB(Yn _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->lower+1<=clock init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(YhsG input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yexz b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yek Yfu)init ->Yga b bo arr pl rows n bs ws init/\YjT init bs bo)by(intros init R;pose proof(JointAt init R(Y8Y start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhs1 start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YfH start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yai x ->lower+1<=clock x ->Yga b bo arr pl rows n bs ws x/\YjT x bs bo).
{ intros x Rx Tx.
exact(Yexy start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yai u ->evaluate(Yai,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->Yga b bo arr pl rows n bs ws u ->Yga b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
exists b,bo,arr,pl,rows,n,bs,ws.
refine(conj Init(conj Body(conj(fun iter T R=>proj1(Spans iter T R))(conj(path_mapped _ _ _ _ M Rb)(conj Seed(conj Low(conj Sponge(conj BsBo(conj BoArr(conj _(proj1(StateAt en Ren Time)))))))))))). lia.
Qed.
End QdNf.
Module QdNg.
 
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
Import QKN Q9b.
Import Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU Qacu Qw4 Qayn Qnz QbD QbG Qayo QGF Qayp Qe7 Qayq.
Import extra.
Import option.
Import Qat QaE QcS Ql8 Qc5 QaP QbX Qbt Qauy Qc0 QbF Qav2 QYi Qca Qez Qar QiV Qfc QtD Qr7 Q6H Qaz2 QazI QazJ QCB QcQ QazK.
Import SiteTracker QaL QgE Qi7 QanC QaG.
Import asm.
Import list.
Import alist.
Import QcF Qci QcR QzM Qgx Qe5 QnZ Qd2 QxC Qf5 Qxy QFu QazO Qfh Qcp QeQ QjS QiN Qlx Q5C Qb0N Qb0O Q6c.
Import Q8M QaiJ Quk QvS QaiK Q4v Qcl QdM QcP QgP Qfe QlW QaO Qa8 Qa5 Qfn Qhi Qnh QoL Qbb QoV QmT Qdr QiY QdU Qdd QmS QkR Qfs QpN QdH QaRa QaRb Qsb QgM QSW.
Import QjG Qch Qc8 Qb0Q.
Import QaC QbJ QaY QfN QcX Qgy Qtl QmJ QjL Qhm QZB QZP QcD Qe8 Qfv QzF QcJ QaF2 Qw3 Q2q QAl QV1 QiW QCb QdG Qgp Qby QiZ Qcx Qaan QgQ Qbf Qto Q52 Qac3.
Import Qzz Q85 QuT QeY QCW QAk QbM QcB QqM QAH QqW QaNW QaNX Qxx Qabr QaNU QTo QTu QUh Q4Q QrL Qb5 QaNb Qb0R QaY9 QHX Q1U QLV QaYC QiT QaYF Qsh Qb0S QQq QaYQ Qb0T Qb0U Qb0V QMS Qyl QjC QxM Qxj Qrh Qm2 QQK Qcz Qjg Qii QxR QZG Qb0W Qac4 QEx Qa0 Qpc QPV QaF1 QaF0 QgO QMQ QfZ QsC.
Import ffi.
Import Qkr QC0 Q50 Qabq QaKS Qc2 QPP QaN7 Qgh QaRE QaRF QaRG QAe QvB QaRI Q9V QaRY QaRZ QOb QAc QaHJ QoM QaRH QjO QlD QaRe QaYD Q28 Qabo Q0C QeM QnP Qiy QbI Qdk QbH.
Import Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QdP Qn8 Qmb Qji Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qcd Qj1 QmV Qld Qll Qi3 Qcs Qco QfX QfR Qqp Qow QqO Qv6 QiU Qfl Qy8 Qrj Qqs Qvi QwQ.
Import QlM QdA Qfu QEi QzH Qik QrU QF0 QBJ Qzp QDG QB7 Qmt QEt.
Import QjR QBY Q41 Qg1 QdR Qlj.
Import QlG QmD QmE Qjf QfU Qdi QdO QlI Qiw Qjm Qgj QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y.
Import Qlh.
Import QoX QGa QIZ Qkn Qgc Qgn Qj5 QaY5 QaY6 QaY7.
Import QaM QNN QKB.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjp Qn7 QhH Qar QY QNT QK5 Qca Qbz Qax Qbg QaD QOh QHm Qb8 Qfm QcSe QeT QcSm QQC Qaq Qas Qne Qaz QOD QPv Qbo Qcj QCB QcF QcI Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QgN Qym QA4 Qdm.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QjR Qaz.
Import Qc2.
Import QbB QLW QiH QpV Qp3 QGu QxH Qym QA4 Qdm QaV QBY Qvb Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 Qcy QgN QsV Qbm Qof QFI QiQ QaM QNN QcSl QcSn Qb0b Q0x QZ6 Qb0Z QcSo.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Import QaX Qa4 Qbr QEx Qb3s Qfn Qdm QcH QuT QcTE QYY QHp QcoH Qd9 Qd1y.
Definition YkxK(start:state 64 HostMemory.HostMemory)msg site q sc els e u ls rt val mid c:=In site[Yhl;YcP] /\q=site/\reached QG.entry_call start site sc/\Ya sc(strlit "m")msg/\
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Yho els One/\
e=set_locals els(dec_clock sc) /\reached site sc Yho e/\Ya e(strlit "msg")msg/\
follows_route YoK Yho e YdG u/\follows_route[seq_first;conditional_yes]YdG u create_branch u/\
reached QG.entry_call start create_branch u/\reached YdG u create_branch u/\Ya u(strlit "msg")msg/\
QJ.entry_call u(strlit "account_deployable")YDS(Yi guestFn_account_deployable)ls rt/\
evaluate(Yi guestFn_account_deployable,set_locals ls(dec_clock u))=(Some(panSem.Return val),mid) /\
reached create_branch u QcH.creation_body c/\Yl c=Yl mid/\clock c<=clock mid/\
Ya c(strlit "msg")msg/\reached QG.entry_call start QcH.creation_body c.
Theorem YkxL(start c:state 64 HostMemory.HostMemory):mapped start ->reached QG.entry_call start QcH.creation_body c ->exists msg site sc els e u ls rt val mid,YkxK start msg site site sc els e u ls rt val mid c.
Proof.
intros Map Rc;pose proof(proj1 Map)as C.
destruct(YiO4 _ _ _ _ _ start c creation_callers C Rc)as(p&v&m&lc&In0&Rv&Mv&Mc&Ec&Eqc&VC).
destruct In0 as[<-|[]].
rename m into msg.
destruct(YeG _ _ _ _ start v create_route_checked C Rv)as(e&Re&Steps).
destruct(YiO4 _ _ _ _ _ start e route_callers C Re)as(site&sc&m&els&In2&Rsc&Msc&Me&Enter&Ee&CE).
pose proof(YcSQ _ _ _ _(strlit "msg")e v create_route_checked ltac:(vm_compute;reflexivity)(YP _ _ C _ _ Re)Steps)as Lm.
assert(m=msg)by(unfold Ya in Mv,Me;rewrite Mv,Me in Lm;injection Lm as E0;exact(eq_sym E0)).
subst m.
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho e creation_call v)in Steps.
destruct(YGZ _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YVo e u p(YP _ _ C _ _ Re)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start YdG u)by exact(Yn _ _ _ _ _ _ Re(YdJ _ _ _ _ _ Prefix)).
pose proof(YGZ[seq_first;conditional_yes][binding_tail;seq_second]YdG u creation_call v Suffix)as(q&b&Pick&Rest).
pose proof Pick as Shape;rewrite(proj2 Yq1)in Shape.
destruct Shape as(q1&u1&D1&E1&q2&u2&D2&E2&Q&T);cbn[descend]in D1,D2;injection D1 as<-;injection D2 as<-;subst q u2.
assert(b=u)by(inversion E1;subst;inversion E2;subst;reflexivity).
subst b.
pose proof(YdJ _ _ _ _ _ Pick)as Inner.
pose proof(Yn _ _ _ _ _ _ Ru Inner)as Rb.
destruct Rest as(cont&z& [= <-] &Bind&f&y& [= <-] &Guard&_&T);subst y.
change(child_run create_branch u YJw z)in Bind;change(child_run YJw z creation_call v)in Guard.
destruct(Yma _ _ _ _ _ _ _ _ u z YbVw(YP _ _ C _ _ Rb)Bind)as(pc&ls&rt&val&mid&EnterD&RunD& ->).
assert(Tail:reached create_branch u creation_call v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Guard]).
unfold YJw in Guard;inversion Guard;subst.
lazymatch goal with E:evaluate(If YCL Ys6 panLang.Skip,_)=(None,_) |- _=>apply YbVv in E;subst end.
pose proof(Qci.entry_body u _ _ _ _ _(YP _ _ C _ _ Rb)EnterD)as Body;change(pc=Yi guestFn_account_deployable)in Body;subst pc.
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya in Mv|- *;cbn[set_var set_locals locals]in Mv;rewrite FLOOKUP_UPDATE in Mv;exact Mv).
exists msg,site,sc,els,(set_locals els(dec_clock sc)),u,ls,rt,val,mid.
unfold YkxK.
assert(Late:clock(set_locals lc(dec_clock(set_var(strlit "dep")val(set_locals(locals u)mid))))<=clock mid)by(change(clock mid-1<=clock mid);lia).
repeat match goal with|- _/\ _=>split end;try assumption;try reflexivity.
exact(Yn _ _ _ _ _ _ Tail VC).
Qed.
End QdNg.
Module QdNh.
 
 
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0 QxE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import QgE QPE Q9B QTL QZg QMY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qad QaL Qiz Qak QaG QbG.
Import QaD Qse QHN QM5 Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq.
Import Qaf QkT QgI QRP QdT.
Import Qcyu.
Import QcyM Qclw Qcyv Qcyw QcGV QgE Qej.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdF.
Import Qer QmZ Qb5 QbnR.
Import Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl.
Import QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI.
 
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qu0 Qd1y QYY Qo9 QuT Qdm Qfn QcH Qbr QmT QcI Qby.
 
 
Import Qd2a QczT Qczs QcyS Qczb QfO QnM QmA QdW Qj7 Qas Qbg Qd2b QaN Qmi QCb Qt1 Qfe Qczi Qd2Z Qd2I QPE Qd2e.
Local Opaque evaluate Yh guestAst.
 
Import QdNg Qtn QWn.
Theorem YkxM input ctxt s0 k lower(c:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YmZ start(lower+1) ->YfQ start(lower+1) ->Yhp start(lower+1) ->lower+1+1<=clock c ->reached QG.entry_call start QcH.creation_body c ->exists sc bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base,YLN start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base.
Proof.
intros D start U P Systems Txs Rest TimeP R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YkxL start c M R)as(msg&site&sc&els&e&u&lsd&rtd&val&mid&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc).
assert(ToP:reached site sc QcH.creation_body c).
{ exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Steps)(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Pick)DC))). }
pose proof(YaE _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (Yn _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YMI input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YKW input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YDv start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNQ input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YRd input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm)
(Y5L input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
exists sc,bo,arr,pl,rows,n,bs,ws,msg,tx,log,buf,dir,floor,fence,first,packet,stop,base;exact Entry.
Qed.
Import Qek Qel Qe4 Qim QyV Qc8 QuC Qch Qai Qcb Qav.
Theorem YkxN:covered_starts(fun _ _ s0 k=>forall c,reached QG.entry_call(set_clock k s0)QcH.creation_body c ->Y29 c).
Proof.
refine(YbT _ _ _(Yav _ _ YgS(Yav _ _(Yov 3 _ YcZ)(Yov 3 _ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&_)c Root.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+3)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(Ycp _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(YkxM input ctxt s0(k+3)1(Yf0 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (YlO 3 _ _ _ _ Root))as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&Cold&_) &_).
exact(Y8Q _ _ _ Cold).
Qed.
End QdNh.
Module QdNi.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import finite_map.
Import QbEA Qci QdNP QWn QU QdNS QdNT QaK Qdj QtK Qd5z QcUF QdNU QdNh QcH QdDj Qj0 Qug Qah QaH QcQ QY.
Local Abbreviation creation:=(Yi guestFn_process_create_message).
Lemma creation_direct_memory(c x:S)q args:mapped c ->lreach creation c q x ->YN q(strlit "destroy_storage")args ->Yy x=Yy c.
Proof.
intros M L H.
cbv[Yi guestFn_process_create_message body]in L.
destruct(Qj0.YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&_&_&Lex)].
{ destruct H as[Bad _];discriminate Bad. }
pose proof(QdFD.Y1P c _ _ b ls rt Yb9y M E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
destruct(QdDj.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&_&_&Tail).
destruct(QdDj.lreach_seq _ _ _ _ _ _ _ Tail H)as[First|(z&_&Later)].
- destruct(QdDj.lreach_plain _ _ _ _ _ First)as(_& ->).
exact(Ykwy _ _ _ Run).
- pose proof(QdDj.Yk3C _ _ _ _ _ _ Later H)as Bad;vm_compute in Bad;discriminate.
Qed.
Theorem direct_creation_destroy:covered_starts(fun _ _ s0 k=>outside_writer(set_clock k s0)creation(strlit "destroy_storage")).
Proof.
refine(YbT _ _ _(Yav _ _ YcZ YkxN)).
intros input ctxt s0 k((M&_) &Empty)c R q x args b ls rt L H E e Rest.
pose proof(path_mapped _ _ _ _ M R)as Mc.
pose proof(creation_direct_memory _ _ _ _ Mc L H)as Same.
pose proof(Yac _ _ _ _ L)as Lex.
pose proof(YP _ _(proj1 Mc)_ _ Lex)as Cx.
destruct(YklB x args b ls rt Cx E)as(-> &_).
destruct(YjVH(set_locals ls(dec_clock x))clear_storage e Cx Rest ltac:(vm_compute;reflexivity))as(_& ->).
pose proof(Yn _ _ _ _ _ _ R(QcR.YbN _ _ _ _ _ _ _ _ _ Lex H E))as Site.
right;refine(Ykx2 _ _ M Site _).
destruct(Empty c R)as(tx&tab&Ts& (Access&Slot) &Root).
assert(G:globals x=globals c)by exact(f_equal snd Same).
assert(A:memory x=memory c)by exact(f_equal fst Same).
assert(Ad:memaddrs x=memaddrs c)by exact(eq_trans(proj2(path_mapped _ _ _ _ Mc Lex))(eq_sym(proj2 Mc))).
exists tx,tab;change(FLOOKUP(globals x)(strlit "ts")=Some(ValWord tx) /\ Yan x tx 32 tab/\Yd7 x tab).
unfold Yan,Yd7,Yj;rewrite G,Ad,A;exact(conj Ts(conj(conj Access Slot)Root)).
Qed.
End QdNi.
Module QdNj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK QWn Qtn Qj0 Qkr Qjn Qb3D QbI QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QcG6 SiteTracker QdDj.
Local Abbreviation increment:=(YtH(strlit "increment_nonce")[Var Local(strlit "target")]).
Local Abbreviation clear:= (YtH(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YhpY)).
Theorem YkxO {F}(en site:state 64 F)msg tx fence q args:mapped en ->Ya en(strlit "msg")msg ->storage_before en tx fence ->lreach creation_body en q site ->YN q(strlit "increment_nonce")args ->exists z,reached creation_body en YhpY z/\
evaluate(YtH(strlit "mark_account_created")[Var Local(strlit "target")],z)=(None,site) /\
reached creation_body en(Seq increment Ye5)site/\
args=[Var Local(strlit "target")] /\
Yy z=Yy en/\memaddrs z=memaddrs en/\be z=be en/\
forall key,Yj en msg 32=Word key ->Ya z(strlit "target")key.
Proof.
intros M Msg Storage Path Here.
change(lreach(DecCall(strlit "snapshot")One(strlit "state_snapshot") []target_decl)en q site)in Path.
destruct(YgU _ _ _ _ _ _ _ _ Path)as[(-> &_)|(p&ls&rt&value&mid&Ent&Snap&S1&S2&DecPath)].
{ destruct Here as[X _];discriminate. }
assert(Step:child_run creation_body en target_decl(set_var(strlit "snapshot")value(set_locals(locals en)mid))).
{ cbv[creation_body Yi guestFn_process_create_message body];econstructor;eassumption. }
destruct Ent as(vs&Args&Look&Tick).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
rewrite(proj1 M)in Look.
pose proof(YbV 10(strlit "state_snapshot")eq_refl vs p ls rt Look(set_locals ls(dec_clock en))mid _(proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D&_&B&_).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
destruct(QdDj.lreach_dec _ _ _ _ _ _ _ _ _ DecPath Here)as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(Yfh v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear YhpY)caller)by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(QdDj.YK2 _ _ _ _ _ _ _ SeqPath Here eq_refl)as(z&Clear&Rest).
assert(Rz:reached creation_body en YhpY z)by(eapply reached_child;[exact Rc|econstructor;exact Clear]).
unfold YhpY in Rest.
destruct(QdDj.YK2 _ _ _ _ _ _ _ Rest Here eq_refl)as(marked&ExecuteMark&Next).
destruct(QdDj.lreach_seq _ _ _ _ _ _ _ Next Here)as[Plain|(y&_&Bad)].
2:{ pose proof(QdDj.Yk3C _ _ _ _ _ _ Bad Here)as X;vm_compute in X;discriminate. }
destruct(QdDj.lreach_plain _ _ _ _ _ Plain)as(-> & ->).
destruct Here as[_ Eq];subst args.
assert(AtMark:reached creation_body en(Seq increment Ye5)marked)by(eapply reached_child;[exact Rz|econstructor;exact ExecuteMark]).
destruct(Y58 caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
assert(Fn:FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yi guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Md)Fn Lookup)as ->.
assert(Empty:storage_before(set_locals env(dec_clock caller))tx fence).
{ refine(YDo en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(YPy(set_locals env(dec_clock caller))fin v Md(Y8Q _ tx fence Empty)Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1&_&B1&_).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact ExecuteMark|split;[exact AtMark|split;[reflexivity|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]]]].
intros key Cell;assert(Nd:Ya d(strlit "msg")msg)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(YIK d(strlit "msg")32 w Read)as(ptr&Named&ReadCell).
unfold Ya in Nd,Named;rewrite Nd in Named;injection Named as<-.
change(Yj mid msg 32=Word w)in ReadCell;unfold Yj in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(Yj en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as<-.
unfold caller,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdNj.
Module QNm.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import Qao QjK QOj.
 
Local Abbreviation destruct_body:=(Yi guestFn_op_selfdestruct).
Local Abbreviation finish_body:=(Yi guestFn_finish_child).
Definition destruct_reach:=Eval vm_compute in Yuf destruct_body.
Definition finish_reach:=Eval vm_compute in Yuf finish_body.
 
Definition cut_before l f:=no_destroy l f&&negb(bool_decide(f=strlit "modify_state_commit")).
Lemma destruct_through {F}(s:state 64 F):code s=Yh ->
(forall x args b ls rt c,reached destruct_body s c x ->YN c(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys destruct_body s.
Proof.
intros C All;refine(cheap_through[strlit "move_ether"](cut_before destruct_reach)destruct_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
Lemma finish_through {F}(s:state 64 F):code s=Yh ->
(forall x args b ls rt c,reached finish_body s c x ->YN c(strlit "set_code")args ->QJ.entry_call x(strlit "set_code")args b ls rt ->cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys finish_body s.
Proof.
intros C All;refine(cheap_through[strlit "set_code"](cut_before finish_reach)finish_body s ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C _).
intros f c x args b ls rt N Ac Here En;unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
exact(All x args b ls rt c Ac Here En).
Qed.
End QNm.
Module QMf.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import SiteTracker Qao QaU Qbn QQ.
 
Fixpoint plain_calls(p:prog 64):bool:=match p with|Seq a b|If _ a b=>plain_calls a&&plain_calls b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>plain_calls b|Call(Some(_,Some _))_ _=>false|_=>true end.
 
End QMf.
Module QdNk.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qax Qug QjK QGq QOj Qli QMf QdT.
Import SiteTracker Qao QaU Qbn QQ QN Qcv.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
 
Lemma call_marked f c args:YN c f args ->invokes f c=true.
Proof. intro H;destruct c;cbn in H;try contradiction;destruct H as[->_];apply bool_decide_spec;reflexivity. Qed.
Lemma run_code {F}p(s t:state 64 F)r:evaluate(p,s)=(r,t) ->code s=Yh ->code t=Yh.
Proof. intros E C;rewrite<-C;exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ E)))))))). Qed.
Section Down.
Variables(mark:prog 64->bool)(allowed:funname->bool).
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Context {F:Type}.
Lemma outside_run p(s:state 64 F)q u:code s=Yh ->excludes_site mark allowed p=true ->mark q=true ->reached p s q u ->False.
Proof. intros C X Q R;pose proof(YaU mark allowed closed p s q u C X R);congruence. Qed.
Lemma down_dec v sh e b(s:state 64 F)q u:mark(Dec v sh e b)=false ->mark q=true ->reached(Dec v sh e b)s q u ->exists val,eval s e=Some val/\reached b(set_var v val s)q u/\fst(evaluate(Dec v sh e b,s))=fst(evaluate(b,set_var v val s)) /\reached(Dec v sh e b)s b(set_var v val s).
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst.
match goal with H:eval s e=Some ?v0|-_=>rename v0 into val;rename H into Ev end;exists val;split;[exact Ev|split;[exact Later|split;[|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Ev;rewrite(proj2(bool_decide_spec _)eq_refl).
match goal with|-_=fst(evaluate(?p,_))=>destruct(evaluate(p,set_var v val s))as[r0 t0]eqn:Run;change(evaluate(p,set_locals(locals s|+(v,val))s)=(r0,t0))in Run end.
rewrite Run;reflexivity.
Qed.
Lemma down_seq a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yh ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed a=true ->exists m,evaluate(a,s)=(None,m) /\reached b m q u/\fst(evaluate(Seq a b,s))=fst(evaluate(b,m)).
Proof.
intros R C N Q X;destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(m&Run&In)];[destruct(outside_run _ _ _ _ C X Q In)|].
exists m;split;[exact Run|split;[exact In|]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Run.
assert(Fix:fix_clock s(None,m)=(None,m))by(rewrite<-Run;apply fix_clock_evaluate);rewrite Fix;reflexivity.
Qed.
Lemma down_left a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yh ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed b=true ->reached a s q u.
Proof.
intros R C N Q X;destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(m&Run&In)];[exact In|].
destruct(outside_run b m _ _(run_code _ _ _ _ Run C)X Q In).
Qed.
Lemma down_call key sh f args b(s:state 64 F)q u:reached(DecCall key sh f args b)s q u ->code s=Yh ->mark(DecCall key sh f args b)=false ->mark q=true ->allowed f=true ->exists val m,reached b(set_var key val(set_locals(locals s)m))q u/\code m=Yh/\fst(evaluate(DecCall key sh f args b,s))=fst(evaluate(b,set_var key val(set_locals(locals s)m))).
Proof.
intros R C N Q A;destruct(step_call _ _ _ _ _ _ mark _ _ N Q R)as[(body&ls&rt&En&In)|(body&ls&rt&val&m&En&Run&S1&S2&In)].
- destruct(outside_run body(set_locals ls(dec_clock s))_ _ C(Yer mark allowed closed s f args body ls rt C En A)Q In).
- exists val,m;split;[exact In|split;[exact(run_code _ _ _ _ Run C)|]].
destruct En as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];rewrite Args,Lookup,(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate,Run.
rewrite(proj2(bool_decide_spec _)S1),(proj2(bool_decide_spec _)S2).
match goal with|-_=fst ?e'=>destruct e' as[r0 t0]eqn:Last end.
reflexivity.
Qed.
Lemma down_if e a b(s:state 64 F)q u:mark(If e a b)=false ->mark q=true ->reached(If e a b)s q u ->exists w,eval s e=Some(ValWord w) /\reached(if negb(bool_decide(w=n2w 0))then a else b)s q u/\
fst(evaluate(If e a b,s))=fst(evaluate(if negb(bool_decide(w=n2w 0))then a else b,s)) /\reached(If e a b)s(if negb(bool_decide(w=n2w 0))then a else b)s.
Proof.
intros N Q R;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst;eexists;split;[eassumption|split;[exact Later|split;[|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]].
rewrite(evaluate_eqn _ _)at 1;cbn[evaluate_body];match goal with H:eval _ e=_|-_=>rewrite H;cbn[ValWord];destruct(negb _);reflexivity end.
Qed.
Lemma down_handled dst tag key h f args(s:state 64 F)q u:reached(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s q u ->code s=Yh ->mark(panLang.Call(Some(dst,Some(tag,(key,h))))f args)=false ->mark q=true ->excludes_site mark allowed h=true ->exists body ls rt,QJ.entry_call s f args body ls rt/\reached body(set_locals ls(dec_clock s))q u/\reached(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s body(set_locals ls(dec_clock s)).
Proof.
intros R C N Q X;destruct(reached_step _ _ _ _ R)as[[->_]|(p1&s1&E&Later)];[congruence|].
inversion E;subst;[do 3 eexists;split;[eassumption|split;[exact Later|exact(reached_child _ _ _ _ _ _(reached_root _ _)E)]]|].
match goal with H:evaluate(_,_)=(Some(Exception _ _),_) |-_=>pose proof(run_code _ _ _ _ H C)as Cu end.
refine(match outside_run _ _ _ _ _ X Q Later with end);exact Cu.
Qed.
End Down.
 
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation setter:=(Yi guestFn_set_code).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Definition create_family:=Eval vm_compute in Yuf create_body.
Example create_family_checked:forallb(YaG code_call(in_list create_family))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example setter_allowed:in_list create_family(strlit "set_code")=true.
Proof. vm_compute;reflexivity. Qed.
End QdNk.
Module QdNl.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qax Qug QjK QGq QOj Qli QMf QdT.
Import SiteTracker Qao QaU Qbn QQ QN Qcv.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
Import QdNk.
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Lemma slot_here {F}k w(s:state 64 F):Ya(set_var k(ValWord w)s)k w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. Qed.
Lemma slot_next {F}k x v w(s:state 64 F):k<>x ->Ya s x w ->Ya(set_var k v s)x w.
Proof. intros N H;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H]. Qed.
Ltac slot:=repeat first[eassumption|apply slot_here|apply slot_next;[discriminate|]].
 
Local Abbreviation finish_code:=(Yi guestFn_finish_child).
Definition finish_family:=Eval vm_compute in Yuf finish_code.
Definition no_create f:=in_list finish_family f&&negb(bool_decide(f=strlit "create_finish")).
Example no_create_checked:forallb(YaG code_call no_create)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma loaded_word {F}(s:state 64 F)x base off val:eval s(panLang.Load One(Op asm.Add[Var Local x;panLang.Const(n2w off)]))=Some val ->Ya s x base ->exists w,val=ValWord w/\Yj s base off=panSem.Word w.
Proof.
intros E H.
assert(A:eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])=Some(ValWord(base+n2w off)%w)).
{ exact(QU.Ybe s x base(n2w off)H). }
assert(W:exists w,val=ValWord w).
{ cbn[eval]in E;change(match eval s(Op asm.Add[Var Local x;panLang.Const(n2w off)])with Some(Val(Word w0))=>mem_load One w0(memaddrs s)(memory s)|_=>None end=Some val)in E||idtac.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
cbn in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
injection E as<-;match goal with|-exists w,Val ?m=_=>let q:=fresh in destruct m as[q];exists q;reflexivity end. }
destruct W as(w& ->);exists w;split;[reflexivity|exact(Yme s _ _ _ A E)].
Qed.
Lemma cmp_equal {F}(s:state 64 F)e k w:eval s(panLang.Cmp asm.Equal e(panLang.Const k))=Some(ValWord w) ->exists x,eval s e=Some(ValWord x) /\w=if bool_decide(x=k)then n2w 1 else n2w 0.
Proof.
intro E;cbn[eval]in E;destruct(eval s e)as[val|]eqn:V;[|discriminate E].
destruct val as[m| |];try discriminate E;destruct m as[x].
exists x;split;[reflexivity|];injection E as<-;try reflexivity;unfold asm.word_cmp;cbn;reflexivity.
Qed.
Local Ltac settle B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:negb b=true)by exact B;rewrite E in H;clear E end.
Local Ltac settle_no B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:b=true)by exact B;rewrite E in H;cbn[negb]in H;clear E end.
Definition first_part:prog 64:=match finish_code with
Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq a _))))))))))) =>a|_=>panLang.Skip end.
End QdNl.
Module QdNm.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qax Qug QjK QGq QOj Qli QMf QdT.
Import SiteTracker Qao QaU Qbn QQ QN Qcv.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
Import QdNk.
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Import QdNl.
Local Abbreviation finish_code:=(Yi guestFn_finish_child).
 
End QdNm.
Module QdNn.
Import QuE Qdo.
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
Import QaA Qgf Qb3 QIx QbiV Qb6 Qqz Qbfe Qbin Qbff Qar QY QT QU Qsq QaD Qcd QQ Qab QJ QaV Qac Qny QCY QcYS QcV1 QcQN QhD QiI Qaa QaI QN Qaq QHM Qbo Qcu Qm1 Qla Qas Q7i QcI QfM.
Import words alignment.
Import QbLD Q5u QcA Qpj QbLF QbJ Qaf Qyk Qac Qbm QbLE QHM Qae Qait Qay QwA Qdo QcQO Qb6 Qwy Qhe Qm5 Qaz QcQW Qdz Qab QaA Qb3 QY QT QU Qcv Qan QZ Qap QaF QQ QJ QaV Q19 QcQY QcQN QeN Qaa QaI QN Qaq QG Qbo Qcu Qad QcYN QcYO QcYP QcYR QcYT QcV1 QhD QEP Qar Qb8 Qai QaD QgK Qa6.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qag Qcaz Q3s Qbi QJz QIW QaT Qax Qug Qbin Qa7 QRr QdC Qee QjK QOj Qli QdND QNm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition scratchStart:N:=2952790016.
 
Local Abbreviation root:=(Yi guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation guard_step:=(If Y49 YH3 panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
 
Section Middle.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached YiJ s(Yi guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->P x ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Lemma setter_middle u:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(guard_step,s)=(None,u) ->P s ->P u.
Proof.
intros Ts Hash Code Len Test Ps.
pose proof(reached_root YiJ s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run guard_step account_step s))as Guard.
destruct(Yqs _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached YiJ s YH3 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y49 YH3 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfss s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YQ _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(change(scratchStart<=w2n a0)in A0;lia))Ps)Ev).
Qed.
End Middle.
 
Definition updates_mark(p:prog 64):bool:=Ypk p YiJ.
Definition code_reach:=Eval vm_compute in Yuf root.
Example updates_shape:YiJ=Seq guard_step account_step.
Proof. reflexivity. Qed.
Example code_cut_checked:forallb(cut_entry updates_mark YkX(cut_before code_reach))(functions guestAst)=true/\
Yfc updates_mark YkX(cut_before code_reach)root=true/\
Yfc updates_mark YkX(cut_before code_reach)(Yi guestFn_destroy_storage)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example code_selected:YeY updates_mark root=[YiJ;YiJ].
Proof. vm_compute;reflexivity. Qed.
Example updates_separate:forallb(YaG updates_mark(in_list code_reach))(functions guestAst)=true/\
forallb(fun f=>membc f code_reach)(Qci.callees root)=true/\
forallb(fun g=>forallb(fun f=>membc f code_reach)(Qci.callees(Qci.bodyof g)))code_reach=true/\
forallb(separated updates_mark(in_list code_reach))(Qci.subs root)=true/\
forallb(fun g=>forallb(separated updates_mark(in_list code_reach))(Qci.subs(Qci.bodyof g)))code_reach=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example updates_marked:updates_mark YiJ=true.
Proof. vm_compute;reflexivity. Qed.
Example Ykht:forallb(YaG YkX(cut_before code_reach))(functions guestAst)=true/\excludes_site YkX(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example code_hash_checked:forallb(fun d=>negb(cut_before code_reach(fst d))||keeps_key(strlit "empty_code_hash")(cut_before code_reach)(fst(snd(snd d))))(functions guestAst)=true/\keeps_key(strlit "empty_code_hash")(cut_before code_reach)guard_step=true.
Proof. vm_compute;split;reflexivity. Qed.
Example route_marks:YkX(Seq guard_step account_step)=false/\YkX(Yi guestFn_destroy_storage)=true.
Proof. vm_compute;split;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:YgB).
End TrackCache.
End QdNn.
Module QdNo.
Import QuE Qdo.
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
Import QaA Qgf Qb3 QIx QbiV Qb6 Qqz Qbfe Qbin Qbff Qar QY QT QU Qsq QaD Qcd QQ Qab QJ QaV Qac Qny QCY QcYS QcV1 QcQN QhD QiI Qaa QaI QN Qaq QHM Qbo Qcu Qm1 Qla Qas Q7i QcI QfM.
Import words alignment.
Import QbLD Q5u QcA Qpj QbLF QbJ Qaf Qyk Qac Qbm QbLE QHM Qae Qait Qay QwA Qdo QcQO Qb6 Qwy Qhe Qm5 Qaz QcQW Qdz Qab QaA Qb3 QY QT QU Qcv Qan QZ Qap QaF QQ QJ QaV Q19 QcQY QcQN QeN Qaa QaI QN Qaq QG Qbo Qcu Qad QcYN QcYO QcYP QcYR QcYT QcV1 QhD QEP Qar Qb8 Qai QaD QgK Qa6.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qag Qcaz Q3s Qbi QJz QIW QaT Qax Qug Qbin Qa7 QRr QdC Qee QcR QjK QOj Qli QdND QNm QuE Qdo Qb6 QDN QbUs Qar QY QT QU QZ QbA8 QaD QQ Qxn QJ QCY QhD QvA QN Qbo Qcu Qad Qm1 Qla Qas Q7i QcI QfM.
Import QbiY Qbg3 QbiV QdT QaV Qkq QaU Qbn SiteTracker Qao Qcv QaF Qap QcV1.
Import QGq QMf QdNk QdNl QdNm QdNn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yi guestFn_finish_child).
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation setter:=(Yi guestFn_set_code).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
 
 
Example hash_name_kept:forallb(fun d=>negb(in_list code_reach(fst d))||keeps_key(strlit "empty_code_hash")(in_list code_reach)(fst(snd(snd d))))(functions guestAst)=true/\keeps_key(strlit "empty_code_hash")(in_list code_reach)setter=true.
Proof. vm_compute;split;reflexivity. Qed.
Example updates_inside:excludes_site updates_mark(in_list code_reach)(If Y49 YH3 panLang.Skip)=true/\excludes_site updates_mark(in_list code_reach)(writer_body code_rest)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition after_alloc:prog 64:=match setter with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition after_hash:prog 64:=match after_alloc with Seq _ b=>b|_=>panLang.Skip end.
Example updates_later:updates_mark setter=false/\updates_mark after_alloc=false/\updates_mark after_hash=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma setter_shaped {F}(e u:state 64 F):code e=Yh ->FLOOKUP(locals e)(strlit "amount")=None ->
(forall v,FLOOKUP(globals e)(strlit "empty_code_hash")=Some v ->shape_of v=One) ->reached setter e YiJ u ->amount_shaped u.
Proof.
intros C NoAmount Hash R.
pose proof(Yal _ _(proj1 hash_name_kept)setter e _ u C(proj2 hash_name_kept)R)as(_&Keep).
destruct(step_call _ _ _ _ _ e updates_mark _ u(proj1 updates_later)updates_marked R)as[(b&ls&rt&En&In)|(b&ls&rt&hv&m&En&Run&Sh&_&R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(Yer _ _(proj1 updates_separate)e _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(run_code _ _ _ _ Run C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ u R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(m2&Hashed&R2&_).
assert(C2:code m2=Yh)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(down_call updates_mark _(proj1 updates_separate)_ _ _ _ _ _ _ u R2 C2(proj2(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(ev&m3&R3&C3&_).
match type of R3 with reached _ ?st _ _=>assert(u=st)as Same end.
{ destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
change(child_run(Seq(If Y49 YH3 panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")ev(set_locals(locals m2)m3))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later). }
assert(L1:FLOOKUP(locals m2)(strlit "amount")=None/\FLOOKUP(locals m2)(strlit "h")=Some hv).
{ match type of Hashed with evaluate(?q,?st)=_=>pose proof(YlD(strlit "amount")q eq_refl _ _ _ Hashed Logic.I)as A1;pose proof(YlD(strlit "h")q eq_refl _ _ _ Hashed Logic.I)as A2 end.
rewrite A1,A2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact NoAmount|reflexivity]. }
split;[|split].
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "amount")=Some v)in V;rewrite(proj1 L1)in V;discriminate V.
- intros v V;rewrite Same in V;cbn[set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V.
change(FLOOKUP(locals m2)(strlit "h")=Some v)in V;rewrite(proj2 L1)in V;injection V as<-;exact Sh.
- intros v V;rewrite Keep in V;exact(Hash v V).
Qed.
 
Definition setter_mark(p:prog 64):bool:=Ypk p setter.
Definition no_setter f:=in_list finish_family f&&negb(bool_decide(f=strlit "create_finish")||bool_decide(f=strlit "set_code")).
Lemma excluded_inside {F} mark allow root(h:state 64 F)c x:forallb(YaG mark allow)(functions guestAst)=true ->code h=Yh ->excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(YDu mark allow Table p s q u(YP _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->YN c f args ->allow f=true.
Proof.
destruct c;cbn[YN excludes_site];try contradiction;intros Ok[<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.
Section TrackCache.
Context(cacheTag:YgB).
End TrackCache.
End QdNo.
Module QdNp.
Import QuE Qdo.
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
Import QaA Qgf Qb3 QIx QbiV Qb6 Qqz Qbfe Qbin Qbff Qar QY QT QU Qsq QaD Qcd QQ Qab QJ QaV Qac Qny QCY QcYS QcV1 QcQN QhD QiI Qaa QaI QN Qaq QHM Qbo Qcu Qm1 Qla Qas Q7i QcI QfM.
Import words alignment.
Import QbLD Q5u QcA Qpj QbLF QbJ Qaf Qyk Qac Qbm QbLE QHM Qae Qait Qay QwA Qdo QcQO Qb6 Qwy Qhe Qm5 Qaz QcQW Qdz Qab QaA Qb3 QY QT QU Qcv Qan QZ Qap QaF QQ QJ QaV Q19 QcQY QcQN QeN Qaa QaI QN Qaq QG Qbo Qcu Qad QcYN QcYO QcYP QcYR QcYT QcV1 QhD QEP Qar Qb8 Qai QaD QgK Qa6.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qag Qcaz Q3s Qbi QJz QIW QaT Qax Qug Qbin Qa7 QRr QdC Qee QcR QjK QOj Qli QdND QNm QuE Qdo Qb6 QDN QbUs Qar QY QT QU QZ QbA8 QaD QQ Qxn QJ QCY QhD QvA QN Qbo Qcu Qad Qm1 Qla Qas Q7i QcI QfM.
Import QbiY Qbg3 QbiV QdT QaV Qkq QaU Qbn SiteTracker Qao Qcv QaF Qap QcV1.
Import QGq QMf QdNk QdNl QdNm QdNn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition scratchStart:N:=2952790016.
Import Qvu QbG QdNo.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yi guestFn_finish_child).
 
Lemma code_hash_word input ctxt s0 k p(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p s ->forall v,FLOOKUP(globals s)(strlit "empty_code_hash")=Some v ->shape_of v=One.
Proof.
intros D R v V.
destruct(YqU _ _ _ _(strlit "empty_code_hash")R(YZG input ctxt s0 k D _ ltac:(right;left;reflexivity)))as(w&W).
rewrite W in V;injection V as<-;reflexivity.
Qed.
Section TrackCache.
Context(cacheTag:YgB).
End TrackCache.
End QdNp.
Module QdNq.
 
Import QcI QfM.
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
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 Qla QclD Qu0.
Import QdNj Qli QdND QjK QdNp SiteTracker Qa7 Qao.
Lemma nonce_locals ls rt(key:word 64):lookup_code Yh(strlit "increment_nonce") [ValWord key]=Some(Yi guestFn_increment_nonce,(ls,rt)) ->FLOOKUP ls(strlit "amount")=None/\ FLOOKUP ls(strlit "h")=None.
Proof.
assert(Decl:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Decl;destruct(_&&_)%bool;[|discriminate].
intros[= <- <-];split;vm_compute;reflexivity.
Qed.
Theorem priced_creation_nonce stamp input ctxt initial k(entry marked:S)q args b ll rt msg bs pl rows n bo arr tx log buf fence first owns world kb X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yeo st ->reached Yeo st creation_body entry ->Ya entry(strlit "msg")msg ->YCe entry bs tx log msg fence first owns ->Yax entry ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->lreach creation_body entry q marked ->YN q(strlit "increment_nonce")args ->QJ.entry_call marked(strlit "increment_nonce")args b ll rt ->Ydu stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->cheap_destroys b(set_locals ll(dec_clock marked)).
Proof.
intros D start U P Init Route Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Here Enter Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Init)Route)as M.
destruct(YkxO _ _ _ _ _ _ _ M Msg Storage Path Here)as(z&AtZ&Execute&AtMark& -> &Data&Dom&Byte&Named).
clear Path Here.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(YhpM entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yj entry msg 32=Word key)by(unfold Yj in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y54 z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:Ydu stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(Yyv stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybv z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YHr entry z Data Dom Byte Links)as W.
pose proof(Yvn z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y58 z marked _ _ Execute)as(pc&ls&sh&rv&fin& (argv&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yh(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yi guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yd2 _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(YnG z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiUL stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YSP en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yca en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yh(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yi guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yd2 _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yi guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(YnG fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(YlU creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
assert(Amount:amount_shaped u).
{ split;[|split].
- intros v L;change(FLOOKUP ll(strlit "amount")=Some v)in L;rewrite(proj1(nonce_locals _ _ _ Look))in L;discriminate.
- intros v L;change(FLOOKUP ll(strlit "h")=Some v)in L;rewrite(proj2(nonce_locals _ _ _ Look))in L;discriminate.
- exact(code_hash_word input ctxt initial k _ u D(Yn _ _ _ _ _ _ Init(Yn _ _ _ _ _ _ Route V))). }
exact(attempt_writer_destroys stamp nonce_rest account_reach(fun _=>false)nonce_tail(proj1 nonce_through)(proj1(proj2 nonce_through))(proj1(proj2(proj2 nonce_through)))(proj2(proj2(proj2 nonce_through)))X world kb input ctxt initial k st u key 0 bs pl rows n bo arr tx log buf msg fence first
D Init(Yn _ _ _ _ _ _ Route V)U P Mm Amount Tu Arg(or_intror Ku)J Sponge(fun _ _ _=>N.le_0_l _)
(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
End QdNq.
Module QdNr.
 
Import QcI QfM.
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
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 Qla QclD Qu0.
Import QdNj Qli QdND QjK QdNp SiteTracker.
Import QdNq QdNS QdNh QdNg Qd2I Qek Qel Qe4 Qim QyV Qc8 QuC Qch Qai Qcb Qav QaX Qbz Qa7 Qao.
Theorem covered_creation_nonce:covered_starts(fun _ _ s0 k=>outside_writer(set_clock k s0)creation_body(strlit "increment_nonce")).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ) (Yav _ _(Yov 3 _ YcZ)(Yov 3 _ Yfy)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+3)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(Ycp _ _ _ U1 P1)as(U2&P2).
destruct(proj2 Meter 0 U1 P1)as((_&Inside) &_).
destruct(Inside(N.le_0_l _))as((_& (Sys&Tx&Res&_) &_) &_).
destruct(YkxM input ctxt s0(k+3)1(Yf0 3 c)D U2 P2 Sys Tx Res ltac:(change(3<=clock c+3);lia) (YlO 3 _ _ _ _ Root))as(sc&bo&arr&pl&rows&n&bs&ws&msg&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry).
destruct Entry as(_&Sp&Pl&_& (BL&Lb&Ba&Atx&_) &_&Key&_&_&_&Msg&Seed&Links&_& (ws0&kb&X&Old) &_).
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first ws0 kb X(Yf0 3 c)Old)as(stamp&Pin).
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites0))as(U0&P0).
destruct(YkxL _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(Y9b _ _(proj1 M0)(Yn _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Steps)(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Pick)DC)))as Route.
assert(LX:w2n log+YJ<=w2n tx)by lia.
right;exact(priced_creation_nonce stamp input ctxt s0 k c x q args b ll rt msg bs pl rows n bo arr tx log buf fence first base ws0 kb X st
D U0 P0 Init Route Msg(YhrI(Yf0 3 c)c _ _ _ _ _ _ _ eq_refl Seed) (YHr(Yf0 3 c)c eq_refl eq_refl eq_refl Links)BL ltac:(lia)ltac:(lia)ltac:(lia)L H E(pinned_frame stamp(Yf0 3 c)c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Pin)e R).
Qed.
End QdNr.
Module QdNs.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import finite_map.
Import QbEA Qci QdNP QWn QU QdNS QdNT QaK Qdj QtK Qd5z QcUF QdNU QdNi QdNr.
Definition YkxP p f:=covered_starts(fun _ _ s0 k=>outside_writer(set_clock k s0)p f).
Local Abbreviation tx:=(Yi guestFn_process_transaction).
Theorem YkxQ:YkxP(Yi guestFn_frame_prologue)(strlit "move_ether") ->YkxP(Yi guestFn_process_create_message)(strlit "create_finish") ->YkxP tx(strlit "clear_account_preserving_balance") ->YkxP tx(strlit "increment_nonce") ->YkxP tx(strlit "create_ether") ->YkxP tx(strlit "set_account_balance") ->covered_starts(fun _ _ s0 k=>Ykwo(set_clock k s0)).
Proof.
intros Move Finish Clear Nonce Credit Balance.
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yi guestFn_process_message_call))).
{ refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _ Move(Yav _ _ Finish(Yav _ _ Ykx4(Yav _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k((M&_) &V&F&D&N&C).
pose proof(route_process_message _ M(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
apply Ykwt.
- refine(YbT _ _ _(Yav _ _ YcZ(Yav _ _ Call(Yav _ _ Clear(Yav _ _ Nonce(Yav _ _ Credit Balance)))))).
intros input ctxt s0 k((M&_) &P&C&N&E&B);exact(route_process_transaction _ M C P N E B).
- refine(YbT _ _ _(Yav _ _ YcZ Call)).
intros input ctxt s0 k((M&_) &P);exact(route_process_unchecked_system_transaction _ M P).
Qed.
End QdNs.
Module QdNt.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import finite_map.
Import QbEA Qci QdNP QWn QU QdNS QdNT QaK Qdj QtK Qd5z QcUF QdNU QdNh QcH QdDj Qj0 Qug Qah QaH QcQ QY.
Local Abbreviation creation:=(Yi guestFn_process_create_message).
Import Qdm QdAg QdAL.
Local Abbreviation ending:=(strlit "create_finish").
Lemma YkxR(c x:S)q args:lreach creation c q x ->YN q ending args ->exists u,reached creation c Yjr u/\lreach Yjr u q x.
Proof.
intros L H;cbv[Yi guestFn_process_create_message body]in L.
destruct(Qj0.YgU _ _ _ _ _ _ _ _ L)as[(-> &_)|(b&ls&rt&val&u&E&Run&Sh&Shape&Lex)].
{ destruct H as[Bad _];discriminate. }
destruct(QdDj.lreach_dec _ _ _ _ _ _ _ _ _ Lex H)as(v&Read&Good&Tail).
destruct(QdDj.YK2 _ _ _ _ _ _ _ Tail H eq_refl)as(w&Clear&A).
destruct(QdDj.YK2 _ _ _ _ _ _ _ A H eq_refl)as(y&Mark&B).
destruct(QdDj.YK2 _ _ _ _ _ _ _ B H eq_refl)as(z&Inc&C).
destruct(Qj0.YgU _ _ _ _ _ _ _ _ C)as[(-> &_)|(p&loc&sh&child&last&En&Child&Hc&Hs&End)].
{ destruct H as[Bad _];discriminate. }
exists(set_var(strlit "child")child(set_locals(locals z)last));split;[|exact End].
apply Yac;cbv[Yi guestFn_process_create_message body].
eapply lrs;[|eapply l_cont;[exact En|exact Child|exact Hc|exact Hs]].
eapply lrs;[|eapply l_seqr;exact Inc].
eapply lrs;[|eapply l_seqr;exact Mark].
eapply lrs;[|eapply l_seqr;exact Clear].
eapply lrs;[|eapply l_dec;[exact Read|exact Good]].
eapply lrs;[apply lr0|eapply l_cont;eassumption].
Qed.
Definition finish_names:=[strlit "set_code"].
Definition YkxS f:=harmless f||bool_decide(f=strlit "create_finish")||bool_decide(f=strlit "set_code").
Example finish_closed:forallb(Yws finish_names YkX YkxS)(functions guestAst)=true/\
excludes_site YkX YkxS Yjr=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Abbreviation setter:=(Yi guestFn_set_code).
End QdNt.
Module QdNu.
Import QdAV QQO QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB Qu0 Q00 Qyd QY4 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import QgE QPE Q9B QTL QZg QMY Qad QaL Qiz Qak QaG QbG QaD Qse QHN QM5 Q0z QSy QZR QtA QgJ QbmU QxN QcyM QcyQ Q9A Qclp QXi QczS Qcm8 Qaf QkT QgI QRP QdT QczR QcG Qdx Qco Qmd Qcn QcyR QczT QczU QczQ Qcm7 QczV QnM Qnp Qls Qmm QfO QwC Qj7 QdW QcI QhH QlS Qb9 Qod QcF QaH Qas Qa3 Qiv Qcj Qa9 QaA QaW Qbd QaR QZ QbL Qax QfE Qfl QaS Qc4 QaI Qcyz Qcyx Qcyv QczW Qczk Qczl Qcyy Qcl1 Qclj Qckk QuN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdF Qej.
Import Qer Qey Qt1 QmA Qb5 Qan Qcg Qa8 Qb5t Qb5x Qcl0.
Import Qczn Qczp QciI Qchs QAX Qcz0 Qdj Qjz QM2 QaF Qczm Qfo QcSP Qxq.
 
Import QaF3 QQO Qcyx Qd2Z Qd2I Qd2d Qd2e Qd2j Qd2F Qd9g Qczq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example depth_floor_checks:YjY[]YaY=true/\Yhm YaY=true/\excludes_site Yl1 Ymb YaY=true.
Proof. vm_compute;auto. Qed.
 
Import Qcl1 Qcl0 QdAU Qd9y Qd9w Qcyy Qod Qr8 QhD QJq QZ4 QlS QcI QhH Qfm Qc0 Qas Qckv.
Theorem YkxT input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p depth finish h done last:S)child v ret bank:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->reached QG.entry_call start Yay p ->YAR start cut bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAQ start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->YCM p dir arr tx owns ->reached preparation p YaY depth ->Yy depth=Yy p ->evaluate(YaY,depth)=(Ydy true v,finish) ->cut<=clock finish ->reached Yay p Yj6 h ->Yl h=Yl finish ->Ya h(strlit "msg")msg ->Ya h(strlit "prep_reservoir")bank ->evaluate(Yj6,h)=(Some(panSem.Return ret),done) ->Yl last=Yl done ->Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last/\Yy7 last msg.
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
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;apply Protect;left;exact I).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(StateP:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p)by exact(conj Live(conj Fields(conj Fee(conj Bag Active)))).
pose proof(Yn _ _ _ _ _ _(YrR p)To)as Depth.
pose proof(Yn _ _ _ _ _ _ Rp Depth)as Rd.
pose proof(path_mapped _ _ _ _ Mp Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
destruct(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p depth Pack Region Room BsLog LogTx Mp Entry Dom Byte StateP)as(LiveD&FieldsD&FeeD&BagD&ActiveD).
pose proof(f_equal fst Entry:memory depth=memory p)as MemD.
pose proof(f_equal snd Entry:globals depth=globals p)as GlD.
destruct(YE9 start depth(proj1 M)Rd)as(_&rec&Cur&Order).
pose proof Layout as(_&_&rec1&Cur1&Gap).
assert(rec1=rec)by(rewrite GlD,Cur1 in Cur;now injection Cur).
subst rec1.
assert(Cap:w2n rec<=w2n(child+n2w 112)%w).
{ destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SrcD:Qu0.wrapper_packet_origin start cut YaY depth msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ J Depth))))))). }
destruct(Qd2F.creation_depth_live input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish true v child(w2n rec)D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)BsLog LogTx ltac:(lia)SrcD Rd Order Cap Rec Body Cut Room Span Protect ActiveD
ltac:(unfold Yj;rewrite MemD;exact Env)ltac:(unfold Yj;rewrite MemD;exact Empty)ltac:(unfold Yj;rewrite MemD;exact Zero)
(YII p depth msg ltac:(unfold Yj;now rewrite MemD)Place)BsKey KeyLog FeeD(proj1(proj1 FeeD))BagD LiveD FieldsD)as(_& (LiveF&_) & ((Links&Journal) &St) &_&_&FrameMsg&Band).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish h Hf LiveF)as LiveH.
assert(LinksH:Yax h)by exact(Ycc finish h Hf Links).
assert(NamesH:Ybt h log)by exact(Names _ _ Hh).
assert(NamesF:Ybt finish log).
{ destruct NamesH as(A&B);rewrite(f_equal(@globals _ _)Hf:globals h=globals finish)in A,B;exact(conj A B). }
assert(ActiveT:Yao finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(Yej finish bs tx msg fence first _ owns(proj1(proj1 LiveF))Sub).
destruct(YjKl finish bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ActiveT Src LogTx NamesF St Journal)as(address&Fresh).
pose proof Fresh as(prior& (rn&State) &Below).
assert(Rows:Yrx finish bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior)by(exists rn,[];exact State).
pose proof(f_equal(@globals _ _)Hf:globals h=globals finish)as Gh.
pose proof(f_equal(@memory _ _)Hf:memory h=memory finish)as MemH.
assert(Limit:YyO h dir(w2n tx)).
{ destruct ReadsP as(parts&records&zones&ix&Frozen&Pieces).
pose proof Frozen as(hf&DirF&_).
pose proof(proj1 DirF)as Pf.
pose proof(proj1(proj1 Live))as(hc&_&_&_&Phc&_&HcHi&_).
assert(HfHi:w2n hf<=w2n Yz)by(pose proof(eq_trans(eq_sym Pf)Phc)as Eh;injection Eh as ->;exact HcHi).
pose proof(proj1(proj1 LiveF))as(top&_&_&_&Ptop&_).
assert(Grow:w2n hf<=w2n top).
{ assert(A0:YaJ(w2n hf)(globals depth))by(rewrite GlD;exists hf;split;[exact Pf|change(w2n hf<=w2n Yz)in HfHi;lia]).
destruct depth_floor_checks as(X&Y&Z).
destruct(YjKr YaY depth finish _ _(proj1 Md)X Y Z A0 Body Logic.I)as(q&Pq&Lq&_).
pose proof(eq_trans(eq_sym Ptop)Pq)as Eq0;injection Eq0 as<-;exact Lq. }
assert(TopH:Yo h top)by(unfold Yo;rewrite Gh;exact Ptop).
apply(YhbU h dir(w2n tx)parts records zones ix).
refine(YMH p h dir _ _ _ _ _ hf top Frozen Mp Pf TopH Grow(YbD _ _ _ _ Hh) (reached_byte_order _ _ _ _ Hh)_ _ _).
- exact(YjKg Yay Yj6 p h(strlit "bal_accounts")ltac:(cbn;tauto)ltac:(cbn;tauto) (proj1 Mp)Hh).
- exact(YjKg Yay Yj6 p h(Yag false)ltac:(cbn;tauto)ltac:(cbn;tauto) (proj1 Mp)Hh).
- intros b len Pc a C;destruct(Pieces b len ltac:(exists hf;exact(conj Pf Pc)))as(Ow&Lo&Hi&_).
rewrite MemH,<-MemD;apply Band;split;[destruct C;lia|split;[destruct C;lia|exists b,len;exact(conj Ow C)]]. }
assert(Data:replay_data bo arr pl rows n bs msg tx log buf dir fence first h).
{ split;[exact LinksH|split;[exact Limit|split]].
- apply Yisz;exact(YA9 finish h tx log Hf Journal).
- exists address,prior;exact(conj(YI2 finish h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf Rows)Below). }
assert(Ev:YF h child).
{ unfold YF;rewrite Gh.
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body);exact ActiveD. }
destruct(YjLQ start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Protect Room Geo h done child bank ret
Mh Rec Ev MsgH Bank Data Handle LiveH)as(LiveE&LinksE).
destruct(YjkL bo arr pl rows n bs msg tx log buf address fence first h done child bank ret floor
Mh Rec Ev MsgH Bank LinksH Geo(YjkI _ _ _ _ _ _ _ _ _ _ _ _ _ finish h Hf Fresh)Handle)as(EmptyRows&LastCell).
split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns done last End LiveE)|].
split.
2:{ refine(YII p last msg _ Place).
change(Yj(Yl last)msg 32=Yj p msg 32);rewrite End.
change(Yj done msg 32=Yj p msg 32);rewrite LastCell.
unfold Yj;rewrite MemH,<-MemD;exact(FrameMsg 32 ltac:(lia)). }
refine(Yjm1 done last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo End _).
split;[split;[exact LinksE|exact(Yjm3 done _ _ _ _ _ _ _ _ _ _ _ _ _ BsKey EmptyRows(proj1(proj2 LiveE)))]|].
split;[exact(proj1 LiveE)|].
destruct FieldsD as(_&_&_&dst&Addr&Query).
exists dst,owns;split;[|exact(conj(proj1(proj1 LiveE))Query)].
rewrite LastCell;unfold Yj;rewrite MemH;exact(eq_trans(FrameMsg 32 ltac:(lia))Addr).
Qed.
End QdNu.
Module QdNv.
Import QciE QcUz Qxr QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciD.
Import Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde.
Import Qclg Qcli Qcl1 Qcl0 Qckw QcjR Qu6 Qlz Qid Qj3 Qjk Qie QcjB QK9 Qar QaA QbF Qdz Qaz QY Qb0 QbV Qclj Qpq.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbO bs tx log bo arr floor.
Lemma YkxU(s:S):mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->terminal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s(fun t=>Yj t msg 32=Yj s msg 32).
Proof.
intros M Low Base(Heads&_)Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq Ga E Cut Epi Root.
destruct(Key pre a b ep Prefix Hist On Tick Pre At Done0 Eq E Cut Epi Root)as(key&HeadWord&Now).
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaM pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(K:Yj ep msg 32=Yj a msg 32).
{ eapply Yiv3;[exact owns|exact Geo|exact Ma|exact(Ycc pre a Eq Caller)|exact(Yh5 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))|exact Epi]. }
unfold Yj in*;rewrite(YOc ep b Root),K,(f_equal(@memory _ _)Eq:memory a=memory pre),Now;exact(eq_sym HeadWord).
Qed.
Theorem YkxV(s t:S)rv:mapped s ->w2n bs<=w2n(YE bs) ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yj t msg 32=Yj s msg 32.
Proof.
intros M Low Base Live Sites Heads Key Run Cut.
exact(ordinary_terminal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room
s t rv(fun v=>Yj v msg 32=Yj s msg 32)M Live Sites ltac:(intros x y E W;unfold Yj;now rewrite(f_equal(@memory _ _)E:memory y=memory x)) (YkxU s M Low Base Heads Key)Run Cut).
Qed.
End Driver.
End QdNv.
Module QdNw.
Import QZ QciE QcUz Qxr QU QN.
Import QaJ FrameIterationWork QJ Qab.
Import Qf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgf Qag Qb5x QmY QbD QaF QQ QaK QaE Qcr Qac Qms QCY QoF Qb5t QcN QiL Qpq QN Qat Qae Qbo Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qb5S Qbx Qcg Qa1 Qba Qpy QbZ Qje QaC Qce Qaa Qaf Qac Qad Qap Qat QaE Qiu.
Import HostMemory.
Import QciC QuN Qse Qij QMI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QciD.
Import Qclf QciF QcA QcW QdY Qhr QwM QbpG Q5L Qde.
Import Qclg Qcl1 Qcl0 Qckw QcjR Qu6 Qlz Qid Qj3 Qjk Qie QcjB QK9 Qar QaA QbF Qdz Qaz QY Qb0 QbV Qclj Qcli Qap Qvd Qag Qpq.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation Data:=(YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Hypothesis Geo:YbO bs tx log bo arr floor.
Theorem YkxW(s t:S)rv:mapped s ->Data s ->YzW s \/YAy s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Yj t msg 32=Yj s msg 32.
Proof.
intros M Initial Early Run.
set(W:=fun u:S=>Yj u msg 32=Yj s msg 32).
assert(Same:forall x y,Yl y=Yl x ->W x ->W y).
{ intros x y Eq;unfold W,Yj;now rewrite(f_equal(@memory _ _)Eq:memory y=memory x). }
destruct(YaL YI driver s)as(k&Work).
destruct Early as[Stopped|Ready].
{ destruct(proj2(YexP s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E eq_refl).
- apply(Same fin t Back);unfold W,Yj;rewrite(YOc ep fin Root);exact(Same s ep E eq_refl). }
refine(proj2(Yexd s t rv k W M Ready Run Work Same _ _ eq_refl)).
- intros x y Mx Root;unfold W,Yj;now rewrite(YOc _ _ Root).
- intros en last err v Eq Arg Body Pre.
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybh en)by(change(Ybh(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(YtI en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
pose proof(proj1(proj1(proj2 Initial)))as(hp&os&fs&warm&Ptr&Al&Max&_&_&_&MF&FH&_);change(w2n hp<=scratchStart)in Max.
unfold W,Yj;rewrite Words by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);exact Pre.
Qed.
End Driver.
End QdNw.
Module QdNx.
Import Qcll QdNv QdNw QgK Qgf QcfS.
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
Import Qb3 QY QaF Qcg QdB QcPp Qj3 QkG QkN Qct QN Qaq Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qckf QciC QbF QaA QcgZ QkO QeZ Qvf Qr6 QuS QrS Qfo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qey QfL QiE Qdb Qar Qb5 Qhr QdY QU Qdz QhU Qan QaJ FrameIterationWork Qba QaF QoG Qa1 QQ QaK Qcg Qai Qcr Qej Qer QdF QJ Qah QtZ QuL Qrf Qov Qms Qqb Qjk Qiu Qsu Qlc Qq0 QuV Qu8 QtC Qj3 QkG QkN QcN Qcb Qct QaR QN QhQ QG Qa8 Qaz Qcu.
Import QtS QeX Qsy Qfr Qra Qdt Qie QrY Qln QuZ QrA Qad Qaj QjD QfP QgR Qbx Qab QT QaI Qrw QqN Qvs QuK Qvq QpM QuF QrT QaD Qsd Qvw QcM Qkq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qt1 QcjB Qse QkO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuI Quv Qup Qus QwJ QdX QciF QYw QmA QdW Qas QuN QfO QciD QcjR Qb5x Qb5t Qlz Qckj QrC QYl Qnp Qcgr Qckk Qclk Qclj Qcl1 Qfo.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64)
(floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Local Abbreviation G start:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation GW start wide:=(Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start).
Local Abbreviation Data:=(YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns).
Theorem YkxX input ctxt s0 k(s t:S)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start driver s ->Ygl start driver s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->w2n(YE bs)+64<=w2n arr+128 ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbO bs tx log bo arr floor ->
(forall x,reached driver s Yb7 x ->Ybt x log) ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->G start s ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(~YzW s ->~YAy s ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start s) ->
(forall wide:word 64->N->Prop,
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s) ->
(YzW s \/YAy s ->Data s) ->Data t/\Yj t msg 32=Yj s msg 32.
Proof.
intros D start M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before.
split.
- exact(reserved_root_data lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut Init Sites Before).
- pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(classic(YzW s \/YAy s))as[Early|Later].
{ exact(YkxW bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room s t rv Map(Before Early)Early Run). }
assert(A:~YzW s)by tauto.
assert(B:~YAy s)by tauto.
assert(BKey:w2n bs<=w2n(YE bs)).
{ pose proof(proj1(proj1 Live))as(hcap&_&_&_&_&_&Cap&Bl&Tr&Fm&Mf&End&_).
pose proof(YlR bs ltac:(lia));lia. }
destruct(reserved_active_heads lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns
input ctxt s0 k s t rv D M At Out U P Seeds Digit Bound Nib Sponge Low Bounds Journal Room Protect Live Run Cut(Init A B))as(wide&Incl&Base&W&Heads).
assert(Key:last_target start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide s).
{ intros pre a b ep Prefix Hist On Tick Pre AtA Done0 Eq E Cut0 Epi Root.
destruct(proj1 Heads pre Hist On Tick)as((_&_& (_&WordAt) &_) &_).
destruct(Init A B)as(_&_&_&_&_&Dest&_).
destruct Dest as[(key&_&_&Field)|(_&key&w&Field&_)];exists key;exact(conj Field(eq_trans WordAt Field)). }
exact(YkxV start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Base _ _(or_intror(conj eq_refl eq_refl)))Room Bounds s t rv Map BKey Base W(Sites wide Base Heads)Heads
Key Run Cut).
Qed.
End Driver.
End QdNx.
Module QdNy.
Import QdNx.
Import panLang.
Import Qchr QwJ QcjR QcjO QciF Qb5x Qb5t Qcjj Qbv Qcjf QiB QgK Qcq QaD Qao Qn3 QcjU Qcjk Qb3C QaU QJ Qah Qe9 Qcjl Qbq4 QcSP Qgf QST Q0z QM5 QHN QiI QaI Qcjm Qchs Qxq QM2 QBZ Qdj QaK Qcu Qse QaF Qar Qcjn QqS QhQ Qcke QckY QdX Qan Qaz QzP QEF Qcji QAX Qr7 QP9 QMG QP4 QCK Qdz Qdt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qe9 QdL Qe2 Qa4 QaK Qav6 Qic QiL QaR QiG Qys QaA QbF Qar QgF Qae Qvd Q75 QY Qab QZ Qbo QfJ Qad Qai Qcb Qaj QT QN QU QaQ Qas Qbq QaI Qbh Qky QcN.
Import HostMemory.
Import QbJl QMI Qod QuN Qchq Qag Qne Qax Qca QXF QeT QbP QciC Q6Q QcZW QccB QccC Qcin Qckk Qckl QUu QM4 Qcl2 QcjG Qcl5 Qckq QbG Qav Qcl8 QcJf QTV QQO QOm Qny QJq QhD QMn QqA Qbr QxN Qaus QaF2 QaX QDp Qgf Qdz QclC QcR QcH QclD QCR Qcu QiI Qb3s QaK QclE Qcle QCK QCY.
Import QcG6 QCE QaN QjF Qdm Qfo Qcl4 Qclo QclY Qcld Qcm0 Qt1 QmA Qcm2 QfO Qcm1 Qcm3 Qcm4 QclF Qcm6 Qls Qmm QcmC Qclr QnM QcmD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Theorem YkxY input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop(more:word 64->N->Prop) (after head finish:S)out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YbY start lower ->YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->YbO bs tx log bo arr floor ->
(forall p s,reached Yay after p s ->Ybt s log) ->Ygl start Yay after ->reached QG.entry_call start Yay after ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->more b len) ->reached Yay after driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more start head ->
(~YzW head ->~YAy head ->ordinary_reservation_inputs lower bo arr pl rows n bs msg tx log buf dir fence first start head) ->process_cache_exit start finish bs arr tx msg fence first packet/\
((YzW head \/YAy head ->Qcl1.YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more head) ->Qcl1.YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop more finish/\Yj finish msg 32=Yj head msg 32).
Proof.
intros D start M U P Seeds DigBefore NibOrder Sponge PlBs KeyLog Geo JournalAt AfterOrigin AtAfter Before Protect DriverAt DriveBody DriveCut LiveHead Drive.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ AtAfter DriverAt))as HeadMap.
destruct AfterOrigin as(output&InitOut&FromOut).
assert(Sites:forall wide:word 64->N->Prop,
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head).
{
clear Protect;intros wide Protect HeadInputs.
assert(Publish:forall en,reached driver head Qcv.finish_body en ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower YqJ).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YXW input ctxt s0 k lower Qcv.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)_(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(HeapPublish:forall en,reached driver head Qcv.finish_body en ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(history_setter_heap bs arr tx msg fence first)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(history_publication_heap input ctxt s0 k lower Qcv.finish_body e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)_(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY Rx Lx).
split;reflexivity. }
assert(LowPublish:forall en,reached driver head Qcv.finish_body en ->YjP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en lower(YisU start bs)).
{ intros e Here x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(Rx&Lx).
pose proof(Yn _ _ _ _ _ _ DriverAt Here)as Hit.
pose proof(Geo)as(BL&LB&BA&AT&AF).
refine(YisV input ctxt s0 k lower e bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
D U P NibOrder Sponge ltac:(lia)ltac:(lia)ltac:(lia)Protect ltac:(lia) (Geo)
(JournalAt _ _ Hit)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut Hit)))
(Yn _ _ _ _ _ _ AtAfter Hit)Before x y hashPtr len rv AtX Tgt Code Len Small Range PublishRun CutY(conj Rx Lx)). }
refine(ordinary_cache_from_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide(Protect _ _(or_intror(conj eq_refl eq_refl)))Before head input ctxt s0 k finish out D eq_refl U P NibOrder Sponge ltac:(lia)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))
(fun p st Hit=>JournalAt p st(Yn _ _ _ _ _ _ DriverAt Hit))M Seeds(Yn _ _ _ _ _ _ AtAfter DriverAt)DriveBody DriveCut HeadMap _ KeyLog ltac:(pose proof(Geo)as(_&LBound&_);lia) (Geo)
(ordinary_head_adapter start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide head HeadMap(Geo)
(Protect _ _(or_intror(conj eq_refl eq_refl)))Before Publish HeapPublish LowPublish(fun b len R=>Protect b len(or_introl R))ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)HeadInputs)).
exact Protect.
}
split.
refine(ordinary_reserved_return lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))Before Protect LiveHead DriveBody DriveCut
Drive Sites).
refine(YkxX lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop more input ctxt s0 k head finish out
D M(Yn _ _ _ _ _ _ AtAfter DriverAt)
(ex_intro _ output(conj InitOut(Yn _ _ _ _ _ _ FromOut DriverAt)))U P Seeds DigBefore ltac:(pose proof(Geo)as(_&LB&BA&AT&_);lia)NibOrder Sponge ltac:(lia) (Geo)
(fun st Hit=>JournalAt _ st(Yn _ _ _ _ _ _ DriverAt Hit))Before Protect LiveHead DriveBody DriveCut
Drive Sites).
Qed.
End QdNy.
Module QdNz.
Import QdAU QdNy QQO QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB Qu0 Q00 Qyd QY4 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import QgE QPE Q9B QTL QZg QMY Qad QaL Qiz Qak QaG QbG QaD Qse QHN QM5 Q0z QSy QZR QtA QgJ QbmU QxN QcyM QcyQ Q9A Qclp QXi QczS Qcm8 Qaf QkT QgI QRP QdT QczR QcG Qdx Qco Qmd Qcn QcyR QczT QczU QczQ Qcm7 QczV QnM Qnp Qls Qmm QfO QwC Qj7 QdW QcI QhH QlS Qb9 Qod QcF QaH Qas Qa3 Qiv Qcj Qa9 QaA QaW Qbd QaR QZ QbL Qax QfE Qfl QaS Qc4 QaI Qcyz Qcyx Qcyv QczW Qczk Qczl Qcyy Qcl1 Qclj Qckk QuN QxE Qk6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdF Qh6 Qej.
Import Qer Qey Qt1 QmA Qb5 Qan Qcg Qa8 Qb5t Qb5x Qcl0.
 
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Reads.
Context {reads:ReadPieces}.
Import Qcyx Qd2Z Qd2I Qd2d Qd2e Qd2h Qd2i Qd2j Qd2k Qd2l Qczm.
 
Import Qcl1 Qckw QiL Qb6 Qdz.
Theorem YkxZ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s last:S)child ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->setter_tables_from start(lower+1) ->Yh3 start lower ->Yif start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start Yay p ->YAR start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAQ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->Yby p msg ->Ybg p child msg ->YCM p dir arr tx owns ->evaluate(preparation,p)=(None,s) ->reached Yay p prepared s ->evaluate(prepared,s)=(Some(panSem.Return ret),last) ->lower+1<=clock last ->Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last/\Yy7 last msg.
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
destruct(YjOW input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child
D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs Call Hf CutY)as(Live&Fee&St&Words).
pose proof(Ynb start lower(lower+1)ltac:(lia)Auth)as Auth1.
destruct(YjOX input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child
D U P Seeds(Yix _ _ Setters)Auth1 Transfers Rp Orders Open Links Prep PX Store Same Snap Txs Call Hf CutY)as(Active&Height&Link112&HeadLinks).
destruct(YjOY input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child
D U P Seeds Rp Orders Open Prep PX Store Same Snap Txs Call Hf CutY Area)as(Limit&CacheLayout).
destruct(YjOa input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s z x y head child
D U P Seeds Setters Auth Transfers At Rp Orders Open Order Links Prep PX Store Same Snap Txs Call Hf CutY CutH Limit CacheLayout)as(_&Warm&Protected).
destruct Open as(Origin&Names&_&_& (_&_&_& (dst&NameP&QueryP)) & (_&_&Zero&Place) &_).
destruct Orders as(Nib&SpPl&PlBs&Protect&Geo&BsKey&KeyLog&Room&Span&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Lim).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;apply Protect;left;exact I).
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
assert(Only:forall ev,YF head ev ->ev=child).
{ intros ev Act;unfold YF in Act,Active;rewrite Active in Act;injection Act as E0;exact(eq_sym E0). }
pose proof(Qu0.wrapper_under_output input ctxt s0 k(lower+1)Yay p msg packet D Origin)as Under.
destruct(YkxY input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p head finish out
D M U P Seeds Digit Nib SpPl PlBs KeyLog Geo Names Under Rp Room Protect PH Drive CutF Live)as(Exit&Data).
{ intros _ _;unfold ordinary_reservation_inputs.
split;[exact Limit|split;[exact Warm|split;[exact(Ycc head(Yc0 head)eq_refl(proj1 Fee))|split;[exact CacheLayout|split;[|split;[|split;[exact Protected|exact(conj Roots Debits)]]]]]]].
- intros ev Act;rewrite(Only ev Act);split;[exact Link112|split;[exact HeadLinks|unfold Ybj;rewrite Height;reflexivity]].
- right;assert(NameH:Yj head msg 32=Word dst)by(rewrite Words by(unfold message_offsets;cbn;auto);exact NameP).
split.
+intros key At0;rewrite NameH in At0;injection At0 as<-;exact(Place dst NameP).
+exists dst,owns;exact(conj NameH(conj(proj1(proj1 Live))QueryP)). }
assert(Early:YzW head \/YAy head ->YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns head).
{ intros _;split.
- split;[exact(proj1 Fee)|].
refine(YjKm head bs pl rows n bo arr tx log buf msg fence first owns(proj1(proj1 Live))Sub Src BsKey ltac:(lia)_ St(proj2 Fee) (proj1(proj2 Live))).
exact(Names _ _ PH).
- split;[exact(proj1 Live)|].
exists dst,owns;split;[|exact(conj(proj1(proj1 Live))QueryP)].
rewrite Words by(unfold message_offsets;cbn;auto);exact NameP. }
destruct(Data Early)as(EndData&EndWord).
split;[|split;[exact(Yjm1 finish last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo Ef EndData)|]].
2:{ refine(YII p last msg _ Place).
change(Yj(Yl last)msg 32=Yj p msg 32);rewrite Ef.
change(Yj finish msg 32=Yj p msg 32);rewrite EndWord;apply Words;unfold message_offsets;cbn;auto. }
destruct EndData as(Pre&Reg&_).
refine(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns finish last Ef _).
exact(conj Reg(conj(install_cache bo arr pl rows n bs msg tx log buf fence first finish Pre)Exit)).
Qed.
End Reads.
End QdNz.
Module QdO0.
Import QdNu QdNz QQO.
 
 
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0 QxE Qk6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import QgE QPE Q9B QTL QZg QMY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qad QaL Qiz Qak QaG QbG.
Import QaD Qse QHN QM5 Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq.
Import Qaf QkT QgI QRP QdT.
Import Qcyu.
Import QcyM Qclw Qcyv Qcyw QcGV QgE Qej.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdF Qh6.
Import Qer QmZ Qb5 QbnR.
Import Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl.
Import QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI.
 
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qu0 Qd1y Qd2Z Qd2I QYY Qo9 QuT Qdm Qfn QcH Qbr QmT QcI Qby.
 
 
Import Qd2a QczT Qczs QcyS Qczb QfO QnM QmA QdW Qj7 Qas Qbg Qd2b QaN Qmi QCb Qt1 Qfe Qczi Qd9i Qd2e.
Local Opaque evaluate Yh guestAst.
 
Import Qd9j QdAT.
Import Qcl1 QdAU QdAV QdAe QdAW QdAL QdAf Q3s QcR Qd4T QuC QaM QbJn Qabu Qczq Qczm Qczn QlS QhH Qfo Qbd Qmd Qb5x Qax Qxq Qco Qc4 QbL Qdx QcG QaH QczU QcyR Qczk Qczp Qczl Qcm7 Qcz0 QczQ QczV QczS QczR Qcm8 Qa9 Qfl QfE Qb9 Qclj Qmm Qls QcSP QciI Qckk QwC Qchs Qcl0 QaS Qb5t Qcn Qiv QaI Qa3 QaW Qcj QcF.
Section Reads.
Context {reads:ReadPieces}.
Import Qd2Z Qd2I Qd2e Qd9g Qd9h.
 
Theorem Ykxa input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p last:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->setter_tables_from start(lower+1) ->Yh3 start lower ->Yif start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start Yay p ->YAR start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAQ start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->Yby p msg ->Ybg p child msg ->YCM p dir arr tx owns ->evaluate(Yay,p)=(Some(panSem.Return(ValWord child)),last) ->lower+1<=clock last ->Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns last/\Yy7 last msg.
Proof.
intros D start U P Seeds Setters Auth Transfers Roots Debits Rp Orders Open Order Links Area Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Site:reached Yay p(Seq preparation prepared)p).
{ eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as Prep.
pose proof Run as Whole.
change(evaluate(Seq Skip(Seq preparation prepared),p)=(Some(panSem.Return(ValWord child)),last))in Run.
rewrite Y6w,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(preparation,p))as[[r|]mid]eqn:E;[destruct r;try discriminate Run|].
2:{ pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ E))as Post.
exact(YkxZ input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p mid last child(ValWord child)D U P Seeds Setters Auth Transfers Roots Debits Rp Orders Open Order Links Area E Post Run Cut). }
injection Run as -> ->.
assert(Msg:Ya p(strlit "msg")msg)by(destruct Open as(_&_& (_&_&_&_&Named&_) &_);exact Named).
destruct(YfpB p last(ValWord child)msg Msg(proj1 Mp)E)as(caller&fin&At&Frame&Snap&Named& (bank&Name&Cell) &Catch&End).
destruct(YfpA caller fin(ValWord child) (YP _ _(proj1 Mp)_ _ At)Catch)as(depth&finish&exn&h&Entry&In&Throw&H&Loc&Handler&Back).
assert(Fr:Yl depth=Yl p)by congruence.
pose proof(Yn _ _ _ _ _ _ At In)as To.
pose proof(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ At Handler))as Hh.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Prep To))as Time.
rewrite Whole,Throw in Time;cbn[snd]in Time.
refine(YkxT input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth finish h fin last child exn(ValWord child)bank
D U P Rp Orders Open Area To(f_equal Yy Fr)Throw(N.le_trans _ _ _ Cut Time)Hh H _ _ Back End).
- unfold Ya in*;rewrite Loc by discriminate;exact Named.
- unfold Ya in*;rewrite Loc by discriminate;exact Name.
Qed.
End Reads.
Theorem Ykxb input ctxt s0 k lower(w last:S)lw rt child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YbY start(lower+1) ->YmZ start(lower+1) ->YfQ start(lower+1) ->Yhp start(lower+1) ->setter_tables_from start(lower+1) ->Yh3 start lower ->Yif start(lower+1) ->ordinary_range_roots start(lower+1+1) ->ordinary_range_debits start(lower+1+1) ->reached QG.entry_call start Ye5 w ->Ya w(strlit "msg")msg ->QJ.entry_call w(strlit "process_message")[Var Local(strlit "msg")]Ycj lw rt ->let en:=set_locals lw(dec_clock w)in
Ya en(strlit "msg")msg ->evaluate(Ycj,en)=(Some(panSem.Return(ValWord child)),last) ->lower+1<=clock last ->exists sc c bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,reached QG.entry_call start YcP sc/\
reached QG.entry_call start QcH.creation_body c/\
caller_path(Yn9(strlit "process_message"))Ye5 w QcH.creation_body c/\
YLN start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\
(forall b len,base b len ->wide b len) /\
Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start last/\YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last/\Yy7 last msg.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers Roots Debits Rw Mw Enter en Men Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YbN Ye5 w Ye5 w _ _ Ycj lw rt(reached_root _ _)ltac:(split;reflexivity)Enter)as WP.
change(reached Ye5 w Ycj en)in WP.
pose proof(Yn _ _ _ _ _ _ Rw WP)as Ren.
destruct(YjLL en last msg child(YP _ _(proj1 M)_ _ Ren)Men Run)as(o&ls&rt1&ch&t&fin&OpenAt&Mo&Mso&Ent&Open&EP&Tail&FrEnd& ->).
set(p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t))in*.
pose proof(Yn _ _ _ _ _ _ Ren OpenAt)as Ro.
pose proof(Yn _ _ _ _ _ _ Ren EP)as Rp.
pose proof(YaO _ _ _ _ EP)as Tr.
rewrite Run,Tail in Tr;cbn[snd]in Tr.
pose proof(Yjm0 start p fin child(proj1 M)Rp Tail ltac:(lia))as Tl.
destruct(created_message_opened input ctxt s0 k lower w o t p lw ls rt1 child msg D U P Systems Txs Rest ltac:(lia)Ro Ent Open eq_refl Mso Mw Men Mo WP EP Rw)as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&Rsc&_&_&Rc&Path&Entry&Inc&OpenS&_&_&_&Warm&Reads).
pose proof(YjOP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
pose proof OpenS as(_&_& (_&_&_&Links&_) &_).
destruct(Ykxa input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p fin child
D U P Seeds Setters Auth Transfers Roots Debits Rp Orders OpenS Warm Links Reads Tail ltac:(lia))as(Live&LinksE&PlaceE).
exists sc,c,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,base,wide.
refine(conj Rsc(conj Rc(conj Path(conj Entry(conj Inc(conj _ _)))))).
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide fin last FrEnd Live).
- destruct Orders as(_&_&_&_&Geo&_).
split;[|exact(YII fin last msg ltac:(unfold Yj;now rewrite(f_equal(@memory _ _)FrEnd:memory last=memory fin))PlaceE)].
exact(Yjm1 fin last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo FrEnd LinksE).
Qed.
Import QuC Qcb Qk6 Qd5p.
Theorem Ykxc input ctxt s0 k cut(w last:S)lw rt child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->cut+1<=clock start ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->reached QG.entry_call start Ye5 w ->Ya w(strlit "msg")msg ->QJ.entry_call w(strlit "process_message")[Var Local(strlit "msg")]Ycj lw rt ->let en:=set_locals lw(dec_clock w)in
Ya en(strlit "msg")msg ->evaluate(Ycj,en)=(Some(panSem.Return(ValWord child)),last) ->cut+1+1<=clock last ->exists sc c bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,reached QG.entry_call start YcP sc/\
reached QG.entry_call start QcH.creation_body c/\
caller_path(Yn9(strlit "process_message"))Ye5 w QcH.creation_body c/\
YLN start(cut+1+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\
(forall b len,base b len ->wide b len) /\
Qse.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide start last/\YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide last/\Yy7 last msg.
Proof.
intros D start Hist Bound U P.
destruct(Ycp _ _ _ U P)as(U2&P2).
destruct(proj2 Hist cut U P)as(((_&_&Later) &Inside) &_).
destruct(Inside ltac:(lia))as((_& (Sys&Tx&Rest&_) &_) &Setters&Auth&_).
destruct(proj2 Hist(cut+1)U2 P2)as((_&High) &_).
destruct(High Bound)as((Seeds&_) &_&NextAuth&_).
destruct(Later(cut+1+1+1)ltac:(lia))as(Roots&Debits).
exact(Ykxb input ctxt s0 k(cut+1)w last lw rt child msg D U2 P2 Seeds Sys Tx Rest(Yix _ _ Setters)NextAuth(proj1 Hist _ U2 P2)Roots Debits).
Qed.
End QdO0.
Module QdO1.
Import QdO0 QQO.
 
 
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB.
Import Q00 Qyd.
Import QY4 QaA Qar Qaz.
Import QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qu0.
Import Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu Qu0 QxE Qk6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QMI QMG QuN Qod.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import QgE QPE Q9B QTL QZg QMY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qad QaL Qiz Qak QaG QbG.
Import QaD Qse QHN QM5 Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq.
Import Qaf QkT QgI QRP QdT.
Import Qcyu.
Import QcyM Qclw Qcyv Qcyw QcGV QgE Qej.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QdF Qh6.
Import Qer QmZ Qb5 QbnR.
Import Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl.
Import QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI.
 
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qu0 Qd1y Qd2Z Qd2I QYY Qo9 QuT Qdm Qfn QcH Qbr QmT QcI Qby.
 
 
Import Qd2a QczT Qczs QcyS Qczb QfO QnM QmA QdW Qj7 Qas Qbg Qd2b QaN Qmi QCb Qt1 Qfe Qczi Qd9i Qd2e.
Local Opaque evaluate Yh guestAst.
 
Import Qd9j QdAT.
Import Qcl1 QdAU QdAV QdAe QdAW QdAL QdAf Q3s QcR Qd4T QuC QaM QbJn Qabu Qczq Qczm Qczn QlS QhH Qfo Qbd Qmd Qb5x Qax Qxq Qco Qc4 QbL Qdx QcG QaH QczU QcyR Qczk Qczp Qczl Qcm7 Qcz0 QczQ QczV QczS QczR Qcm8 Qa9 Qfl QfE Qb9 Qclj Qmm Qls QcSP QciI Qckk QwC Qchs Qcl0 QaS Qb5t Qcn Qiv QaI Qa3 QaW Qcj QcF.
Section Reads.
Context {reads:ReadPieces}.
Import Qd2Z Qd2I Qd2e Qd9g Qd9h.
 
End Reads.
Import QuC Qcb Qk6 Qd5p.
Definition Ykxd(s:S):=exists child msg bo arr pl rows n bs ws tx log buf dir floor fence first packet stop(wide:word 64->N->Prop),Ya s(strlit "child")child/\Ya s(strlit "msg")msg/\ YH child/\
YbO bs tx log bo arr floor/\Ybt s log/\wide packet(w2n stop-w2n packet) /\w2n msg+176<=w2n packet/\
YFb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide s/\Yy7 s msg.
Lemma Ykxe input ctxt s0 k cut(s:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->reached QG.entry_call start Yjr s ->cut+1+1<=clock s ->Ykxd s.
Proof.
intros D start Hist U P At Time.
pose proof(YaE _ _ _ _ At)as Bound.
destruct(Yjm6 input ctxt s0 k cut s D U P At ltac:(lia))as(w&lw&rt&msg&child&last&Rw&Mw&Entry&Men&Run&Fr& ->).
change(cut+1+1<=clock last)in Time.
change(clock last<=clock(set_clock k s0))in Bound.
destruct(Ykxc input ctxt s0 k cut w last lw rt child msg D Hist ltac:(lia)U P Rw Mw Entry Men Run Time)as(sc&c&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&Rsc&Rc&Path&EntryC&Inc&Live&Links&Place).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YjOP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide EntryC Inc)as Orders.
destruct Orders as(_&_&_&Protect&Geo&_&_&Room&_).
set(en:=set_var(strlit "child")(ValWord child)(set_locals(locals w)last))in*.
assert(Edge:child_run Ye5 w Yjr en).
{ assert(OneRet:rt=One).
{ destruct Entry as(vs&_&Look&_);unfold lookup_code in Look.
rewrite(YP _ _(proj1 M)_ _ Rw),process_decl in Look;destruct(_&&_)%bool in Look;[now injection Look|discriminate Look]. }
subst rt;exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run eq_refl eq_refl). }
pose proof EntryC as(_&_&_&_&_&_&_&_&_&_&_& (_&J&_) &_).
exists child,msg,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,wide.
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mw|].
refine(conj Fr(conj Geo(conj _(conj(Protect _ _(or_intror(conj eq_refl eq_refl))) (conj Room(conj _ _)))))).
- exact(YlU QcH.creation_body c Yjr en log(YP _ _(proj1 M)_ _ Rc)ltac:(split;reflexivity) (reached_child _ _ _ _ _ _(Qkg.cut_path_reaches _ _ _ _ _ Path)Edge)J).
- exact(Yjm1 last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Geo eq_refl Links).
- exact(YII last en msg eq_refl Place).
Qed.
End QdO1.
Module QdO2.
Import QuE Qdo.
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
Import QaA Qgf Qb3 QIx QbiV Qb6 Qqz Qbfe Qbin Qbff Qar QY QT QU Qsq QaD Qcd QQ Qab QJ QaV Qac Qny QCY QcYS QcV1 QcQN QhD QiI Qaa QaI QN Qaq QHM Qbo Qcu Qm1 Qla Qas Q7i QcI QfM.
Import words alignment.
Import QbLD Q5u QcA Qpj QbLF QbJ Qaf Qyk Qac Qbm QbLE QHM Qae Qait Qay QwA Qdo QcQO Qb6 Qwy Qhe Qm5 Qaz QcQW Qdz Qab QaA Qb3 QY QT QU Qcv Qan QZ Qap QaF QQ QJ QaV Q19 QcQY QcQN QeN Qaa QaI QN Qaq QG Qbo Qcu Qad QcYN QcYO QcYP QcYR QcYT QcV1 QhD QEP Qar Qb8 Qai QaD QgK Qa6.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qag Qcaz Q3s Qbi QJz QIW QaT Qax Qug Qbin Qa7 QRr QdC Qee QcR QjK QOj Qli QdND QNm QuE Qdo Qb6 QDN QbUs Qar QY QT QU QZ QbA8 QaD QQ Qxn QJ QCY QhD QvA QN Qbo Qcu Qad Qm1 Qla Qas Q7i QcI QfM.
Import QbiY Qbg3 QbiV QdT QaV Qkq QaU Qbn SiteTracker Qao Qcv QaF Qap QcV1.
Import QGq QMf QdNk QdNl QdNm QdNn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qql Qap QCF Qcd QQ Q6C Qaf QJ Qyk Qac Qbm QN QHM Qae Qay Qad.
Import lemmas.
Import extra.
Import QuE Qdo.
Import asm.
Import alignment.
Import alist.
Import QaA Qb3 Qjp QIx Qbil QbiU Qbzv QhH Qxl Qqz Qfo Qbff Qar QT QU Qjn Qsq QaD Qcd Qmj Qd6 QQ Qab QmQ QJ Qac Qwh QhD QbMM QqS QaI QN Qaq QHM Qae Qcu Qad Qm1 Qla Qas Q7i QcI QfM QdNo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition scratchStart:N:=2952790016.
 
Local Abbreviation setter:=(Yi guestFn_set_code).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma code_prefix {F}(s en:state 64 F):mapped s ->reached setter s YiJ en ->exists ab als art hv z u mb mls mrt mv mid,QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 32)]ab als art/\evaluate(ab,set_locals als(dec_clock s))=(Some(panSem.Return hv),z) /\
evaluate(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")],set_var(strlit "h")hv(set_locals(locals s)z))=(None,u) /\
QJ.entry_call u(strlit "memeq")[Var Local(strlit "h");Var Global(strlit "empty_code_hash");panLang.Const(n2w 32)]mb mls mrt/\
evaluate(mb,set_locals mls(dec_clock u))=(Some(panSem.Return mv),mid) /\
en=set_var(strlit "eq")mv(set_locals(locals u)mid) /\
reached setter s(after_alloc)(set_var(strlit "h")hv(set_locals(locals s)z)) /\reached setter s after_hash u.
Proof.
intros M R;pose proof(proj1 M)as C.
destruct(step_call _ _ _ _ _ s updates_mark _ en(proj1 updates_later)updates_marked R)as[(b&ls&rt&En&In)|(b&ls&rt&hv&z&En&Al&Sh&Sr&R1)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b _ _ _ _ _ updates_marked In);[exact C|].
refine(Yer _ _(proj1 updates_separate)s _ _ _ _ _ C En _);vm_compute;reflexivity. }
pose proof(reached_child _ _ _ _ _ _(reached_root setter s)(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Al Sh Sr))as T1.
pose proof(run_code _ _ _ _ Al C)as Cm.
destruct(down_seq updates_mark _(proj1 updates_separate)_ _ _ _ en R1 ltac:(exact Cm)(proj1(proj2 updates_later))updates_marked ltac:(vm_compute;reflexivity))as(u&Hashed&R2&_).
pose proof(reached_child _ _ _ _ _ _ T1(seq_right_run _ _ _ u Hashed))as T2.
assert(C2:code u=Yh)by(exact(run_code _ _ _ _ Hashed Cm)).
destruct(step_call _ _ _ _ _ u updates_mark _ en(proj2(proj2 updates_later))updates_marked R2)as[(b2&ls2&rt2&En2&In)|(b2&ls2&rt2&mv&mid&En2&Eq&_&_&R3)].
{ exfalso;refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)b2 _ _ _ _ _ updates_marked In);[exact C2|].
refine(Yer _ _(proj1 updates_separate)u _ _ _ _ _ C2 En2 _);vm_compute;reflexivity. }
assert(C3:code mid=Yh)by(exact(run_code _ _ _ _ Eq C2)).
exists b,ls,rt,hv,z,u,b2,ls2,rt2,mv,mid.
split;[exact En|split;[exact Al|split;[exact Hashed|split;[exact En2|split;[exact Eq|split;[|split;[exact T1|exact T2]]]]]]].
destruct(reached_step _ _ _ _ R3)as[[_ E]|(p1&s1&E&Later)];[exact E|exfalso].
change(child_run(Seq(If Y49 YH3 panLang.Skip)(writer_body code_rest))(set_var(strlit "eq")mv(set_locals(locals u)mid))p1 s1)in E.
inversion E;subst.
- refine(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ _(proj1 updates_inside)updates_marked Later);exact C3.
- match goal with H:evaluate(_,_)=(None,s1) |-_=>pose proof(run_code _ _ _ _ H C3)as C4 end.
exact(outside_run updates_mark(in_list code_reach)(proj1 updates_separate)_ _ _ _ C4(proj2 updates_inside)updates_marked Later).
Qed.
Theorem hash_at_updates {F}(s en:state 64 F)hp n st pad frontier:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->reached setter s YiJ en ->Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\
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
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en0)=_=>destruct(YdU en0 z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Hash with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Scr:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Yc5 c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cu.
destruct En2 as(vs2&_&L&_);rewrite Cu in L.
pose proof(YPF(strlit "memeq")eq_refl vs2 mb mls mrt L(set_locals mls(dec_clock u))mid _ Cu Eq)as Obs.
rewrite Same;lazymatch goal with|-Ya ?x _ _/\_=>set(e1:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya e1 k w).
{ intros k w Ne H;unfold e1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Gu:globals u=globals c)by(exact(YfQT c u _ _(YP _ _(proj1 M)_ _ At)Hash)).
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
eapply(Yfsw c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YP _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yz);lia.
Qed.
Local Abbreviation guard_step:=(If Y49 YH3 panLang.Skip).
Local Abbreviation account_step:=(writer_body code_rest).
Local Abbreviation root:=(Yi guestFn_set_code).
Section TrackCache.
Context(cacheTag:YgB).
Lemma hash_bundle_any(s en:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ws0 kb X ptr len key st pad frontier:let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:state 64 HostMemory.HostMemory=>Yao u bs pl rows n bo arr tx log builder msg fence first in
w2n frontier<=w2n ws0 ->w2n ws0<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ydu cacheTag s bs pl rows n bo arr tx log buf msg fence first ws0 kb X ->mapped s ->Tables s ->Yax s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n bs ->reached setter s YiJ en ->exists hp,account_snapshot s en bs tx/\
Ydu cacheTag en bs pl rows n bo arr tx log buf msg fence first ws0 kb X/\
mapped en/\Tables en/\Yax en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\
Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\
(forall a,Ycz hp 32 a ->YB hp 32 a) /\
YgrQ s en bs tx msg fence first hp/\Yfx s en tx msg/\YqX s en bs tx msg/\
Yka s en/\YEF s en bs tx msg fence first.
Proof.
intros builder Tables Low0 Ws BL LT Seed M R Links Code Len Addr Scratch Low Run.
pose proof R as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
pose proof Run as Visit.
destruct(hash_at_updates s en hp len st pad frontier M H Cap Len Scratch Run)as(Hash&Narg&Loc&Top&Span&Gl&D&B&W).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ylx _ _).
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
pose proof(YfwR s en bs pl rows n bo arr tx log builder msg fence first hp next
R H Top Align ltac:(lia)Bs Ts D B Above)as Re.
pose proof(YMZ s en bs tx msg fence first hp next(YS bs pl rows n bo arr tx log builder fence first)hp 0(w2n bs)R H Top ltac:(lia)ltac:(left;lia) (or_intror eq_refl)Bs Ts D B(N.le_refl _)
(or_intror(Yki bs pl rows n bo arr tx log builder fence first))
(fun a L U _=>Above a L U)Links)as Le.
destruct(YgrR s en bs pl rows n bo arr tx log builder msg fence first hp next
R Re H Top Align Span Gl D B Above)as(P&C&Ext).
exists hp;split.
{ refine(YiTf cacheTag bs pl rows n bo arr tx log buf msg fence first ws0 kb X s en hp Seed H D B _).
intros a A U;apply W;[lia|now left]. }
split.
{ destruct Seed as(Rx&item&address&L& (Placed&Prefix) &Gaps&Loc0&High&Rows&Saved).
split;[exact(Yej en bs tx msg fence first X _(P X Rx)(fun b k I=>or_introl I))|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc0(conj High(conj _ Saved))))).
- refine(Yiay s en ws0 item kb bs pl rows n bo arr tx log builder msg fence first hp next
Ws Placed Prefix H Top Align ltac:(lia)_ D B _).
+intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+intros a A U;apply W;[lia|now left].
- exact(YhNq s en bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)hp next L
BL LT H Align ltac:(lia)Gl D B Above Rows). }
refine(conj(path_mapped _ _ _ _ M Visit)(conj Re(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj Ext(conj _(Ygke s en bs tx msg fence first hp H Above))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YB.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
rewrite(YnA hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yc3 s hp p H Ptr)in Bound;lia].
Qed.
Theorem set_code_destroys_any input ctxt s0 k d lower(x:S)hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w 2701131776 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yeo d ->reached Yeo d root x ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->Ybt x log ->Ycb x bs tx msg fence first key ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yax x ->late_run lower root x ->Ydu cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall u,reached root x YiJ u ->amount_shaped u) ->cheap_destroys root x.
Proof.
intros D start Base U P Rd Rx0 Before After Work Jx Made Code Len Addr Links LateX Seed Shaped e At.
pose proof(Yn _ _ _ _ _ _ Rd Rx0)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mx.
pose proof Seed as(_&item&address&L& (Placed&Cache) &_&_&_& (_& (_&_&_&_&_&Rx&_) &_) &_).
destruct(Yla x ws bs item(proj1 Cache)Placed)as(Wbase&Span).
set(builder:=BuilderKeyBuffer buf).
pose proof Rx as(_&_&_&_&_&_&_&BL&_&_&_&_&Bs&Ts&_).
assert(Low:w2n YG<=w2n bs)by(pose proof(proj1 Work);lia).
pose proof(proj2(Yias input ctxt s0 k x root x bs tx log D Root(reached_root _ _)Bs Ts(proj1 Jx)BL))as Gap.
assert(KeyRoom:w2n(YE bs)+59<=w2n tx)by lia.
 
destruct code_cut_checked as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 Mx)Init Bad At)as(q&st&Q&There&From).
pose proof(Yc4 updates_mark _ _ _ _(proj1 Mx)There Q)as In;rewrite code_selected in In;assert(q=YiJ)as ->by(destruct In as[<-|[<-|[]]];reflexivity);clear In.
rename st into en;rename There into Visit.
destruct(hash_bundle_any x en bs pl rows n bo arr tx log buf msg fence first ws kb X hp len key _ _ _(proj1 Work)ltac:(lia)Before After Seed Mx Rx Links Code Len Addr(Yft1 start x M Base Root)Low Visit)as(hash&Snap&Held&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&Ext&High&Preserved).
assert(Initial:YiIY bs tx msg fence first x en hash).
{ split;[|exact Own].
refine(conj Le(conj(YLs x en High)(conj _(conj Preserved C)))).
intros owns T;exact(YdY en bs tx msg fence first _ owns(fun b len I=>or_introl I)(Own owns T)). }
assert(TsE:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(Ge)as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
pose(Hold:=fun u:S=>Ydu cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X).
pose(I:=fun u:S=>YiIY bs tx msg fence first x u hash/\Hold u).
assert(Current:forall u,I u ->Yao u bs pl rows n bo arr tx log builder msg fence first).
{ intros u(((_&_&Pu&_) &_) &_);exact(Pu(YS bs pl rows n bo arr tx log builder fence first)Rx). }
pose proof(late_reached _ _ _ _ _ LateX Visit)as LateE.
rewrite updates_shape in From.
destruct(step_seq _ _ _ YkX(Yi guestFn_destroy_storage)e(proj1 route_marks)(proj2 route_marks)From)as[Inside|(u&Test&Rest)].
{ exfalso;pose proof(YaU _ _(proj1 Ykht)_ _ _ _(proj1 Me)(proj2 Ykht)Inside)as Z;vm_compute in Z;discriminate Z. }
assert(Middle:reached YiJ en account_step u)by(exact(reached_child _ _ _ _ _ _(reached_root YiJ en)(seq_right_run guard_step account_step en u Test))).
assert(Iu:I u).
{ refine(setter_middle en I tx hp len hash Me _ _ _ _ u TsE Hash Ptr Narg Test(conj Initial Held)).
- intros a b My E(Px&Hx);split;[|exact(pinned_frame cacheTag a b bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E Hx)];pose proof Px as((L0&_) &_).
apply(YiIZ bs tx msg fence first x a b hash Px).
refine(conj(Ycc a b E L0)(conj(YLs a b(YmE a b E))
(conj(Ya4 a b _ _ _ _ _ E)(conj _(Ygw a b _ _ E))))).
intros owns Rt b0 size O Lb a0 W;exact(f_equal(fun z:S=>memory z a0)E).
- intros a Pa;destruct(Current a Pa)as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros a b p top Ma Frame Keys Keep Pa.
pose proof(Current a Pa)as Ra.
destruct Pa as(Px&Hx);split;[|exact(YiTh cacheTag a b bs pl rows n bo arr tx log buf msg fence first ws kb X p top Before After Frame Keys Hx)].
apply(YiIZ bs tx msg fence first x a b hash Px).
destruct(YgrS a b bs pl rows n bo arr tx log builder msg fence first p top Frame Ra)as(P0&Rec&Rep).
refine(conj(YtM a b bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)p top Ra Frame(proj1(proj1 Px)))(conj _(conj P0(conj _ Rec)))).
+apply YLs.
destruct Frame as[H T Al Span0 _ _ D0 _ _].
split;[exact Keep|split].
*intros k0 J;apply Keys;destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
*split;[exact D0|intros low(q&Q0&Bound)].
exists top;split;[exact T|rewrite(Yc3 a p q H Q0)in Bound;lia].
+apply(Ygke a b bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a0 _;exact(table_older_words _ _ _ _ Frame a0).
- intros a b v tab desc Hit T K V Slot(Px&Hx)Body.
pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof Px as((La&_) &HashA).
assert(Ja:Ybt a log)by exact(YlU root x _ a log(proj1 Mx)ltac:(split;reflexivity)Site Jx).
destruct(Yiav cacheTag start x a b bs pl rows n bo arr tx log buf msg fence first tab hash desc v ws kb X
M(Yn _ _ _ _ _ _ Root Site)Rx La HashA Words Before After Ja Slot T K V Body Hx)as(E&Hy&_).
exact(conj(YiIZ bs tx msg fence first x a b hash Px E)Hy). }
pose proof(Yn _ _ _ _ _ _ Visit Middle)as Site.
pose proof(Current u Iu)as Ru.
destruct Iu as(((Lu&_&Pu&_) &_) &Hu).
pose proof(path_mapped _ _ _ _ Mx Site)as Mu.
pose proof(Yvn u bs pl rows n bo arr tx log builder msg fence first Ru Lu KeyRoom)as Ix.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&BsU&TsU&_).
destruct(Lu bs tx BsU TsU)as(F&Fields&_).
assert(New:Ybv u bs pl rows n bo arr tx log builder msg fence first)by(exact(conj Ru(conj(proj2(proj2 Ix))(conj F Fields)))).
assert(Ku:Ycv bs tx msg fence first u key)by(right;exact(Yca x u bs tx msg fence first key Pu Made)).
assert(Ju:Ybt u log)by exact(YlU root x _ u log(proj1 Mx)ltac:(split;reflexivity)Site Jx).
assert(Loc:Ya u(strlit "addr")key).
{ unfold Ya;rewrite(YlD(strlit "addr")guard_step eq_refl _ _ _ Test Logic.I);exact Key. }
assert(Au:amount_shaped u).
{ destruct(Shaped en Visit)as(A1&A2&A3).
split;[|split];intros v V.
- rewrite(YlD(strlit "amount")guard_step eq_refl _ _ _ Test Logic.I)in V;exact(A1 v V).
- rewrite(YlD(strlit "h")guard_step eq_refl _ _ _ Test Logic.I)in V;exact(A2 v V).
- rewrite(Yar(strlit "empty_code_hash")(cut_before code_reach)(proj1 code_hash_checked)(guard_step,en)(proj1 Me)(proj2 code_hash_checked)_ _ Test)in V;exact(A3 v V). }
exact(attempt_writer_destroys cacheTag code_rest account_reach(fun _=>true)hash_tail(proj1 code_through)(proj1(proj2 code_through))(proj1(proj2(proj2 code_through)))(proj2(proj2(proj2 code_through)))X ws kb input ctxt s0 k d u key lower bs pl rows n bo arr tx log buf msg fence first
D Rd(Yn _ _ _ _ _ _ Rx0 Site)U P Mu Au New Loc Ku(proj1 Ju)Low(late_reached _ _ _ _ _ LateX Site)Hu e Rest).
Qed.
End TrackCache.
End QdO2.
Module QdO3.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qax Qug QjK QGq QOj Qli QMf QdT.
Import SiteTracker Qao QaU Qbn QQ QN Qcv.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
Import QdNk QdNl.
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation finish_code:=(Yi guestFn_finish_child).
Local Abbreviation setter:=(Yi guestFn_set_code).
 
Local Ltac settle B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:negb b=true)by exact B;rewrite E in H;clear E end.
Local Ltac settle_no B H:=match type of H with context[if negb ?b then _ else _]=>let E:=fresh in assert(E:b=true)by exact B;rewrite E in H;cbn[negb]in H;clear E end.
Lemma kind_route_any {F}(s1:state 64 F)kind message child c u:code s1=Yh ->Ya s1(strlit "kind")kind ->Ya s1(strlit "msg")message ->Ya s1(strlit "child")child ->code_call c=true ->reached first_part s1 c u ->exists d,reached first_part s1 create_body d/\reached create_body d c u/\Yl d=Yl s1/\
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
assert(C2:code s2=Yh)by exact C1.
assert(K2:h0=n2w 0/\w2=n2w 1).
{ destruct(bool_decide(h0=n2w 0))eqn:Z;[apply bool_decide_spec in Z;split;assumption|exfalso].
subst w2;settle_no B0 I2.
refine(outside_run code_call _ T _ s2 c u C2 _ Q I2);vm_compute;reflexivity. }
destruct K2 as(-> & ->).
settle B1 I2;settle B1 P14.
destruct(down_dec code_call _ _ _ _ _ c u eq_refl Q I2)as(v13&_&R13&Y4&P15).
match type of R13 with reached _ ?st _ _=>set(s3:=st)in*end.
assert(C3:code s3=Yh)by exact C1.
destruct(down_handled code_call _ T _ _ _ _ _ _ _ c u R13 C3 eq_refl Q ltac:(vm_compute;reflexivity))as(b&ls&rt&En&Hit&P16).
pose proof(Qci.entry_body _ _ _ _ _ _ C3 En)as Bd.
change(b=create_body)in Bd||(symmetry in Bd;change(b=create_body)in Bd);subst b.
assert(Ls:FLOOKUP ls(strlit "msg")=Some(ValWord message) /\FLOOKUP ls(strlit "child")=Some(ValWord child)).
{ destruct En as(vs&Args&Look&_).
assert(Hm:Ya s3(strlit "msg")message)by(unfold s3,s2;slot).
assert(Hc:Ya s3(strlit "child")child)by(unfold s3,s2;slot).
unfold Ya in Hm,Hc;cbn[extra.OPT_MMAP eval]in Args;rewrite Hm,Hc in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(create_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C3,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
split;reflexivity. }
exists(set_locals ls(dec_clock s3)).
split;[exact(Yn _ _ _ _ _ _ P12(Yn _ _ _ _ _ _ P13(Yn _ _ _ _ _ _ P14(Yn _ _ _ _ _ _ P15 P16))))|].
split;[exact Hit|split;[reflexivity|split;[exact(proj2 Ls)|split;[exact(proj1 Ls)|split;[reflexivity|exact Halt]]]]].
Qed.
End QdO3.
Module QdO4.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Qax Qug QjK QGq QOj Qli QMf QdT.
Import SiteTracker Qao QaU Qbn QQ QN Qcv.
Open Scope N_scope.
Import lemmas.
Import QY QaF QU Qac.
Open Scope N_scope.
Import QdNk QdNl QdO3.
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation finish_code:=(Yi guestFn_finish_child).
Local Abbreviation setter:=(Yi guestFn_set_code).
 
Definition on_path {F}(en:state 64 F)c u p s:Prop:=reached p s c u/\reached finish_code en p s.
Lemma path_dec {F}(en:state 64 F)c u v sh e b s:code_call(Dec v sh e b)=false ->code_call c=true ->on_path en c u(Dec v sh e b)s ->exists val,eval s e=Some val/\on_path en c u b(set_var v val s).
Proof.
intros N Q(R&P);destruct(down_dec code_call _ _ _ _ s c u N Q R)as(val&E&R1&_&P1).
exists val;split;[exact E|split;[exact R1|exact(Yn _ _ _ _ _ _ P P1)]].
Qed.
Theorem finish_route_any {F}(en:state 64 F)rec child c u:code en=Yh ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->code_call c=true ->reached finish_code en c u ->exists d message,reached finish_code en create_body d/\reached create_body d c u/\Yl d=Yl en/\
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
assert(C1:code s1=Yh)by exact C.
pose proof(down_left code_call _ T _ _ _ c u R11 C1 eq_refl Q ltac:(vm_compute;reflexivity))as L1.
pose proof(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ s1))as Path1.
destruct(kind_route_any s1 kind message child c u C1 ltac:(unfold s1;slot)ltac:(unfold s1;slot)ltac:(unfold s1;slot)Q L1)as(d&V&W&Eq&Hc&Hm& -> &Halt).
exists d,message;split;[exact(Yn _ _ _ _ _ _ Path1 V)|].
split;[exact W|split;[exact Eq|split;[exact Hc|split;[exact Hm|split;[exact Kind|split;[exact Msg|exact Halt]]]]]].
Qed.
End QdO4.
Module QdO5.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8Q QAo QY QT QU QwH QbQP Qap Qbg QaF Qpj QQ Qab QOx QJ Qyk Qah QN Qay.
Import extra.
Import words.
Import QcX QY QT Qpm QU QdI QZ Qap QQ QOx Qkr Qaf QJ Qyk Qac Qbm QN Qae Qbo Qay Qad.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import QAo Qbg3 QT Qbg Qab QJ Qah Qaa Qae Qbo Qad QbiW QbiX Qax Qug QjK QGq QOj Qli QMf QdT.
Import SiteTracker Qao QaU Qbn QQ QN Qcv QY QaF QU Qac.
Import QdNk QdNl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation setter:=(Yi guestFn_set_code).
 
Lemma guard_passed {F}e p(s m:state 64 F):(forall n,evaluate(p,s)=(None,n) ->n=s) ->evaluate(If e p panLang.Skip,s)=(None,m) ->m=s/\exists w,eval s e=Some(ValWord w) /\(w<>n2w 0 ->evaluate(p,s)=(None,s)).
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
Lemma down_bound {F} mark allowed(closed:forallb(YaG mark allowed)(functions guestAst)=true)key sh f args b(s:state 64 F)q u:reached(DecCall key sh f args b)s q u ->code s=Yh ->mark(DecCall key sh f args b)=false ->mark q=true ->allowed f=true ->exists body ls rt val m,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),m) /\
reached b(set_var key val(set_locals(locals s)m))q u/\reached(DecCall key sh f args b)s b(set_var key val(set_locals(locals s)m)).
Proof.
intros R C N Q A;destruct(step_call _ _ _ _ _ _ mark _ _ N Q R)as[(body&ls&rt&En&In)|(body&ls&rt&val&m&En&Run&S1&S2&In)].
- destruct(outside_run mark allowed closed body(set_locals ls(dec_clock s))_ _ C(Yer mark allowed closed s f args body ls rt C En A)Q In).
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
Lemma down_seq_at {F} mark allowed(closed:forallb(YaG mark allowed)(functions guestAst)=true)a b(s:state 64 F)q u:reached(Seq a b)s q u ->code s=Yh ->mark(Seq a b)=false ->mark q=true ->excludes_site mark allowed a=true ->exists m,evaluate(a,s)=(None,m) /\reached b m q u/\reached(Seq a b)s b m.
Proof.
intros R C N Q X;destruct(down_seq mark allowed closed _ _ _ _ _ R C N Q X)as(m&E&In&_).
exists m;split;[exact E|split;[exact In|exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run a b s m E))]].
Qed.
Theorem create_tail_reached {F}(s u:state 64 F)c args child message:mapped s ->YF s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->reached create_body s c u ->YN c(strlit "set_code")args ->exists n cc,reached create_body s YDR cc/\reached YDR cc c u/\
Ya cc(strlit "n")n/\w2n n<=65536/\Yj s child 128=panSem.Word n/\
Ya cc(strlit "msg")message/\YF cc child/\YR3 s cc child.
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
assert(Cx:code x=Yh)by exact C.
destruct(down_seq_at code_call _ T _ _ _ c u R3 Cx eq_refl Q ltac:(vm_compute;reflexivity))as(m4&E4&R4&P4).
assert(Nx:Ya x(strlit "n")n)by(unfold x;apply slot_here).
assert(Hx:Ya x(strlit "msg")message)by(unfold x;apply slot_next;[discriminate|apply slot_next;[discriminate|exact Msg]]).
apply guard_passed in E4;[|intros;exfalso;eapply raise_ends;eassumption].
destruct E4 as(-> &w&W&No).
pose proof(limit_checked x n w Nx W(fun N=>raise_ends _ _ _ _(No N)))as Size.
pose proof(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2(Yn _ _ _ _ _ _ P3 P4)))as Site.
clear P1 P2 P3 P4 R1 R2 R3 V2 No W.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YR3 s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.QAo.Move s child s x M eq_refl eq_refl eq_refl Ps)as Px.
destruct(down_bound code_call _ T _ _ _ _ _ _ c u R4 Cx eq_refl Q ltac:(vm_compute;reflexivity))as(p&ls&rt&val&z&En&Words&R5&P5).
destruct En as(vs&Args&Look&_).
rewrite Cx in Look.
pose proof(YbSr(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _ Cx Words)as Read.
match type of R5 with reached _ ?st _ _=>set(a:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx P5)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YR3 s a child)by(exact(ProofBatch0100.QAo.Move s child x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a;apply slot_next;[discriminate|exact Nx]).
destruct(down_seq_at code_call _ T _ _ _ c u R5(proj1 Ma)eq_refl Q ltac:(vm_compute;reflexivity))as(b&Reg&R6&P56).
pose proof(Yn _ _ _ _ _ _ P5 P56)as P6.
pose proof(YQ _ _ _ _ Reg Ma)as Mb.
destruct(down_seq_at code_call _ T _ _ _ c u R6(proj1 Mb)eq_refl Q ltac:(vm_compute;reflexivity))as(cc&Bank&R7&P67).
pose proof(Yn _ _ _ _ _ _ P6 P67)as P7.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QAo.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg Logic.I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QAo.fee_fields s child q eq_refl b None cc Mb Pb Bank Logic.I)as Pc end.
exists n,cc;split;[exact(Yn _ _ _ _ _ _ Site P7)|split;[exact R7|]].
split;[|split;[exact Size|split;[exact Length|split;[|split;[exact(proj2 Pc)|exact(proj1 Pc)]]]]].
- unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(YlD(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(YlD(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na.
- unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(YlD(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(YlD(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
change(Ya a(strlit "msg")message);unfold a;apply slot_next;[discriminate|exact Hx].
Qed.
End QdO5.
Module QdO6.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8Q QAo QY QT QU QwH QbQP Qap Qbg QaF Qpj QQ Qab QOx QJ Qyk Qah QN Qay.
Import extra.
Import words.
Import QcX QY QT Qpm QU QdI QZ Qap QQ QOx Qkr Qaf QJ Qyk Qac Qbm QN Qae Qbo Qay Qad.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import QAo Qbg3 QT Qbg Qab QJ Qah Qaa Qae Qbo Qad QbiW QbiX Qax Qug QjK QGq QOj Qli QMf QdT.
Import SiteTracker Qao QaU Qbn QQ QN Qcv QY QaF QU Qac.
Import QdNk QdNl QdO5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation code_call:=(invokes(strlit "set_code")).
Local Abbreviation setter:=(Yi guestFn_set_code).
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
 
Theorem install_target_any {F}(s v:state 64 F)c args bd env sh hp n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")n ->w2n n<=65536 ->reached YDR s c v ->YN c(strlit "set_code")args ->QJ.entry_call v(strlit "set_code")args bd env sh ->let en:=set_locals env(dec_clock v)in
bd=setter/\Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\
w2n hp+w2n n<=w2n Yz/\
table_heap_frame s en hp(Yab hp(n+n2w 8)%w) /\
globals en=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w)) /\
YgrV s en/\
(forall addr,w2n Yz<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run Here Ent en.
pose proof(call_marked _ _ _ Here)as Q.
pose proof create_family_checked as T.
destruct(down_bound code_call _ T _ _ _ _ _ _ c v Run(proj1 M)eq_refl Q ltac:(vm_compute;reflexivity))as(body&ls&rt&val&z&En&Al&R1&At).
destruct En as(vs&Args&Look&_).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");panLang.Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(YdU st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yz).
{ specialize(Grow Fit);rewrite Yq in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
match type of R1 with reached _ ?st _ _=>set(c0:=st)in*end.
assert(CodeAt:code c0=Yh)by exact(YP _ _(proj1 M)_ _ At).
change(reached(Seq(panLang.Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(panLang.Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(panLang.Const(n2w 0)))))c0 c v)in R1.
destruct(down_seq_at code_call _ T _ _ _ c v R1 CodeAt eq_refl Q ltac:(vm_compute;reflexivity))as(u&Copy&R2&_).
assert(Cu:code u=Yh)by exact(run_code _ _ _ _ Copy CodeAt).
 
assert(Same:v=u/\args=deposit_setcode_args).
{ destruct(step_seq _ _ _ code_call c v eq_refl Q R2)as[In|(m&_&In)].
- destruct(reached_step _ _ _ _ In)as[[E1 E2]|(p1&s1&E&Later)].
+split;[exact E2|]. rewrite E1 in Here;exact(eq_sym(proj2 Here)).
+exfalso;inversion E;subst.
match goal with H:QJ.entry_call u _ _ _ _ _|-_=>pose proof(Yer code_call _ T u _ _ _ _ _ Cu H setter_allowed)as X9 end.
refine(outside_run code_call _ T _ _ _ _ _ X9 Q Later);exact Cu.
- exfalso;destruct(reached_step _ _ _ _ In)as[[E _]|(p1&s1&E&_)];[rewrite E in Q;discriminate Q|inversion E]. }
destruct Same as(-> & ->).
destruct(Yc5 c0 u None _ _ Copy)as(bd0&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(Dst:Ya c0(strlit "stored_code")hp)by(unfold c0;apply slot_here).
assert(Nc:Ya c0(strlit "n")n)by(unfold c0;apply slot_next;[discriminate|exact Narg]).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c0)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YXF st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yz);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c0)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");panLang.Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(Yg4 u _ _ Read)as(key& ->).
destruct(YIK u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yh(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yi guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YNT st copied _ CodeAt Eval)end;exact G. }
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
- eapply(Yd4w s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c0 in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End QdO6.
Module QdO7.
Import QuE Qdo.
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
Import QaA Qgf Qb3 QIx QbiV Qb6 Qqz Qbfe Qbin Qbff Qar QY QT QU Qsq QaD Qcd QQ Qab QJ QaV Qac Qny QCY QcYS QcV1 QcQN QhD QiI Qaa QaI QN Qaq QHM Qbo Qcu Qm1 Qla Qas Q7i QcI QfM.
Import words alignment.
Import QbLD Q5u QcA Qpj QbLF QbJ Qaf Qyk Qac Qbm QbLE QHM Qae Qait Qay QwA Qdo QcQO Qb6 Qwy Qhe Qm5 Qaz QcQW Qdz Qab QaA Qb3 QY QT QU Qcv Qan QZ Qap QaF QQ QJ QaV Q19 QcQY QcQN QeN Qaa QaI QN Qaq QG Qbo Qcu Qad QcYN QcYO QcYP QcYR QcYT QcV1 QhD QEP Qar Qb8 Qai QaD QgK Qa6.
Import SourceAllocation.
Import SourceSemantics.
Import Qaj Qag Qcaz Q3s Qbi QJz QIW QaT Qax Qug Qbin Qa7 QRr QdC Qee QcR QAo QjK QOj QdND QNm QuE Qdo Qb6 QDN QbUs Qar QY QT QU QZ QbA8 QaD QQ Qxn QJ QCY QhD QvA QN Qbo Qcu Qad Qm1 Qla Qas Q7i QcI QfM.
Import QbiY Qbg3 QbiV QdT QaV Qkq QaU Qbn SiteTracker Qao Qcv QaF Qap QcV1.
Import QGq QMf QdNk QdNl QdNm QdNn QdNo QdNp QdO2 QdO3 QdO4 QdO5 QdO6 QbiX Qli.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(Yi guestFn_finish_child).
Local Abbreviation create_body:=(Yi guestFn_create_finish).
Local Abbreviation setter:=(Yi guestFn_set_code).
Import QdNt QjK QcPo Qcl0 QQO.
Example direct_finish_closed:excludes_site YkX YkxS create_body=true.
Proof. vm_compute;reflexivity. Qed.
Section TrackCache.
Context(cacheTag:YgB).
Theorem root_finish_destroys input ctxt s0 k dd lower(en:S)child bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w 2701131776 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yeo dd ->reached Yeo dd create_body en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yba start ws ->Ybt en log ->Ya en(strlit "child")child/\ Ya en(strlit "msg")msg ->YF en child ->YH child ->Yax en ->install_key bs msg tx fence first en ->Yy7 en msg ->late_run lower create_body en ->Ydu cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->cheap_destroys create_body en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn(Hc&Hm)A Fr Links Saved Placement Late Seed.
pose proof(Yn _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(cheap_through finish_names YkxS create_body en(proj1 finish_closed)direct_finish_closed(proj1 Me)_).
intros f c x args b ls rt N Ac Here En.
unfold finish_names,named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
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
pose proof(YZr en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(YgrT en cc x0 child _ Fee Gl High)as(Safe&Wd).
assert(Pass:Yb8 en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(Y6k en x0 bs tx msg fence first _ _ Q0 Q0(fun _ _ I=>or_introl I)Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct Saved as(key0&wide&Slot&Tables&Query).
destruct(Placement key0 Slot)as(Ak&Lk).
pose proof(Y54 en bs tx msg fence first wide key0 Tables Ak Lk Query)as Held.
assert(MsgSame:Yj x0 msg 32=Yj en msg 32).
{ destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
unfold Yj;apply W0;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiTh cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(YtM en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:Ybt x0 log)by exact(YlU create_body en _ x0 log(proj1 Me)ltac:(split;reflexivity)At Jn).
refine(set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X
D Base U P Rd(Yn _ _ _ _ _ _ Rf At)BL LT Work Jx(Yca en x0 bs tx msg fence first key Pass Held)Code Len Addr Lx(late_reached _ _ _ _ _ Late At)Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yh(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(Yn _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End QdO7.
Module QdO8.
 
Import QcI QfM.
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
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 QclD Qu0.
Import QdNj Qli QdND QjK QdNp SiteTracker.
Import QdNq QdNS QdNh QdNg Qd2I Qek Qel Qe4 Qim QyV Qc8 QuC Qch Qai Qcb Qav QaX Qbz Qa7 Qao.
Import QdNt QdO1 QdO7 QdAc Qckz Qcl1 QdAU Qla QQO QcP Qac Qag Qb8 QlU QdD QcU Qjg Qj1 ProtectedGlobal QY Qap QcR QaF Qij QdFD.
Local Abbreviation finish:=(Yi guestFn_create_finish).
Lemma bind_child_finish(s:S)ls rt child msg:code s=Yh ->Ya s(strlit "child")child ->Ya s(strlit "msg")msg ->QJ.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]finish ls rt ->Ya(set_locals ls(dec_clock s))(strlit "child")child.
Proof.
intros C Ch Ms(vs&V&L&_).
cbn[extra.OPT_MMAP eval]in V;rewrite Ch,Ms in V;injection V as<-.
assert(Fn:FLOOKUP Yh(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <-;reflexivity|discriminate L].
Qed.
Theorem priced_root_deposit input ctxt s0 k d(s x:S)q args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yeo d ->reached Yeo d Yjr s ->lreach Yjr s q x ->YN q(strlit "create_finish")args ->QJ.entry_call x(strlit "create_finish")args b ls rt ->Ykxd(Yf0 2 s) ->cheap_destroys b(set_locals ls(dec_clock x)).
Proof.
intros D start U P Init Path L H E(child&msg&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&wide&Ch&Ms&Fr&Geo&J&Owned&Room&Data&Place).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Init Path))as Map.
pose proof(Yac _ _ _ _ L)as Visit.
destruct(QdAc.finish_tail s child msg Map Ch Ms q x args Visit H)as(-> &Cu&Mu&Ex).
pose proof(path_mapped _ _ _ _ Map Visit)as Mx.
pose proof(QdFD.Y1P x _ _ b ls rt finish Mx E ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Path(QcR.YbN _ _ _ _ _ _ _ _ _ Visit H E))as Route.
assert(Act:YF en child).
{ change(YF(Yl x)child);rewrite Ex;unfold YF.
change(FLOOKUP(globals(set_global(strlit "ev")(ValWord child)s))(strlit "ev")=Some(ValWord child)).
cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Je:Ybt en log).
{ pose proof(YlU Yjr s finish en log(proj1 Map)ltac:(vm_compute;split;reflexivity) (QcR.YbN _ _ _ _ _ _ _ _ _ Visit H E)J)as Je;exact Je. }
destruct(YiuE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(Yf0 2 s)en child Map Geo Owned Room Ex Data)as((Links&world&kb&X&Old) &_&Key).
destruct(YWZ bs pl rows n bo arr tx log buf msg fence first world kb X en Old)as(stamp&Pin).
pose proof Old as(_&item&address&L0& (_& (hp&_&_&_&_& (Ws&_)) &_) &_).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ d _ en C(proj2 ws_pointer_after_init)Route))in Ws.
destruct(Y5G input ctxt s0 k d D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Geo as(BL&Lb&Ba&Atx&_).
refine(root_finish_destroys stamp input ctxt s0 k d 0 en child bs pl rows n bo arr tx log buf msg fence first world kb X
D(Yae _ _ _ D)U P Init Route BL ltac:(lia)Work Je(conj(bind_child_finish x _ _ _ _(proj1 Mx)Cu Mu E)(YjmH x _ _ _ _ _(proj1 Mx)Cu Mu E))Act Fr Links Key _(fun _ _ _=>N.le_0_l _)Pin).
exact(YII(Yf0 2 s)en msg ltac:(unfold Yj;now rewrite(f_equal(@memory _ _)Ex:memory en=memory s))Place).
Qed.
End QdO8.
Module QdO9.
 
Import QcI QfM.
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
Import QcQL QbI Qhe Qbev Qar QY QT QU QIo Qdz QOm QcG6 Qb3D Qjn Qan Qaj QaD QaN QQ QcH Qdm Qbr Qab Qai QbQT Qj0 QJ QcV3 QcVF Qny QRr QcPo QagX QhD QvA QCR Qic Qaa QN QdC QG Qaz Qcu QTV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YtH(strlit "increment_nonce")[Var Local(strlit "target")])Ye5).
Import Qm1 Qla QclD Qu0.
Import QdNj Qli QdND QjK QdNp SiteTracker.
Import QdNq QdNS QdNh QdNg Qd2I Qek Qel Qe4 Qim QyV Qc8 QuC Qch Qai Qcb Qav QaX Qbz Qa7 Qao QdO8 QdO1 QdNt QdNs QdNN.
Theorem covered_creation_finish:YkxP creation_body(strlit "create_finish").
Proof.
unfold YkxP.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ) (Yav _ _(Yov 2 _ YcZ)(Yov 2 _ Yfy)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)c Root q x args b ll rt L H E e R.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+2)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(Ycp _ _ _ U1 P1)as(U2&P2).
destruct(YgD(set_clock k s0)M0 B(YgE _(proj1 M0)Sites0))as(U0&P0).
destruct(YkxL _ _ M0 Root)as(m&site&sc0&els&en&u&ls&sh&val&mid&_&_&Rsc&_&_&_&CE&_&Steps&Pick&_&_&_&_&_&DC&_).
destruct(Y9b _ _(proj1 M0)(Yn _ _ _ _ _ _ Rsc CE))as(st&Init&From).
pose proof(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Steps)(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Pick)DC)))as Route.
destruct(YkxR c x q args L H)as(post&FromC&InTail).
pose proof(Yn _ _ _ _ _ _ Root FromC)as Visit.
pose proof(Ykxe input ctxt s0(k+2)0(Yf0 2 post)D Meter U1 P1(YlO 2 _ _ _ _ Visit)ltac:(change(2<=clock post+2);lia))as Data.
right;exact(priced_root_deposit input ctxt s0 k st post x q args b ll rt D U0 P0 Init(Yn _ _ _ _ _ _ Route FromC)InTail H E Data e R).
Qed.
Local Abbreviation tx:=(Yi guestFn_process_transaction).
Theorem Ykxf:YkxP(Yi guestFn_frame_prologue)(strlit "move_ether") ->YkxP tx(strlit "clear_account_preserving_balance") ->YkxP tx(strlit "increment_nonce") ->YkxP tx(strlit "create_ether") ->YkxP tx(strlit "set_account_balance") ->covered_starts(fun _ _ s0 k=>Ykwo(set_clock k s0)).
Proof.
intros V C N E B;exact(YkxQ V covered_creation_finish C N E B).
Qed.
End QdO9.
Module QdOA.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Import finite_map.
Import QbEA Qci QdNP QWn QU QdNS QdNT QaK Qdj QtK Qd5z QcUF QdNU QdNc QdNb QdNd QdNf QdNs QdO9 QaN.
Lemma Ykxg {F} mark target(e:state 64 F)p s:caller_path mark target e p s ->caller_path mark target(Yf0 1 e)p(Yf0 1 s).
Proof.
intro Way;induction Way.
- now apply at_mark.
- eapply after_dec;[exact H|unfold Yf0;rewrite eval_set_clock;exact H0|exact H1|exact IHWay].
- eapply after_seq;[exact H|exact(YkOG 1 _ _ _ _ H0 ltac:(discriminate))|exact IHWay].
- eapply after_bind with(mid:=Yf0 1 mid);[exact H|exact(more_entry 1 _ _ _ _ _ _ H0)| |exact H2|exact H3|exact IHWay].
rewrite YkOH by(destruct H0 as(? &_&_&T);exact T);exact(YkOG 1 _ _ _ _ H1 ltac:(discriminate)).
Qed.
Theorem Ykxh flag:YkxP Yai(edit_f flag).
Proof.
refine(YbT _ _ _(Yav _ _(Yav _ _ YgS YcZ) (Yav _ _(Yov 1 _ YcZ)(Yov 1 _ Yfy)))).
intros input ctxt s0 k((D&M0&Sites0&_) &Facts&Meter&_)en Root q e args b ls rt L H E t R.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+1)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter 0 U1 P1)as(((Res&_) &_) &_).
destruct(YkxJ input ctxt s0(k+1)0(Yf0 1 en)D U1 P1 Res(YlO 1 _ _ _ _ Root)ltac:(change(1<=clock en+1);lia))as(first&bo&arr&pl&rows&n&bs&ws&Init&Body&Input&Mf&Output&Low&Sponge&Bo&Arr&Code&_).
destruct(Yi8Q flag en e q args L H)as(mid&tail&Fresh& -> &Way).
pose proof(QcR.YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)H E)as Call.
right;refine(Ykx2 _ _ M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Call R))_).
pose proof(YlO 1 _ _ _ _ R)as Raised.
assert(Ne:clock e<>0)by(destruct E as(? &_&_&T);exact T).
assert(Above:reached b(set_locals ls(dec_clock(Yf0 1 e)))clear_storage(Yf0 1 t))by(rewrite YkOH by exact Ne;exact Raised).
exact(YkxG flag tail b ls rt(Yf0 1 t)input ctxt s0(k+1)first(Yf0 1 en) (Yf0 1 mid) (Yf0 1 e)1 bs pl rows n bo arr ws
D U1 P1 Init(fun u v r Ru Run Tv G=>Body u v r Ru Run ltac:(lia)G)Input(YlO 1 _ _ _ _ Root) (YkOG 1 _ _ _ _ Fresh ltac:(discriminate))
(Ykxg _ _ _ _ _ Way)ltac:(change(1<=clock e+1);lia)Mf Output Low Sponge Bo Arr Code(more_entry 1 _ _ _ _ _ _ E)Above ltac:(change(1<=clock t+1);lia)).
Qed.
Theorem Ykxi:YkxP(Yi guestFn_frame_prologue)(strlit "move_ether") ->YkxP Yai(strlit "clear_account_preserving_balance") ->YkxP Yai(strlit "create_ether") ->covered_starts(fun _ _ s0 k=>Ykwo(set_clock k s0)).
Proof.
intros V C E;exact(Ykxf V C(Ykxh false)E(Ykxh true)).
Qed.
End QdOA.
Module QdOB.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation driver:=(Yi guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgw QdNP QdNQ QdNR QdNS QdOA QdNs Qb4.
Local Abbreviation prologue:=(Yi guestFn_frame_prologue).
Import finite_map.
Import Qs1 QiN Qt6 QY QU QsT Qu4 QaI Qa3 Qas Qad QuM Qcqq.
Lemma Ykxj {F}(s:state 64 F)hp r:Ybd s hp r ->exists c,Yj s(Yx r)24=panSem.Word c/\w2n c<=inner_limit.
Proof.
intros(Base&_&_&_&_&_&_&_&pos&next&live&slots&Layout&_&_&Balance& (_&Next) &_).
destruct Layout as((A1&A2&A3) &_&_&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|unfold inner_limit].
change(w2n Yz)with 2952790016 in A3;change(2701131776<=w2n(Yx r))in Base.
set(c:=YcX(table_arrays_at r))in*.
assert(Half:2*w2n pos<=c).
{ unfold YtN in Balance;destruct(w2n pos=?0)eqn:Z;[apply N.eqb_eq in Z;rewrite Z;clear;lia|clear -Balance Next;lia]. }
clear -Base A1 A2 A3 Half;lia.
Qed.
Definition Ykxk {F}(s:state 64 F)src:=forall r,List.In r src ->Yau r=32 ->Ykhn s inner_limit(Yx r).
Lemma Ykxl {F}(s:state 64 F)tx outer src addr:mapped s ->Y1a tx outer src s ->Ykxk s src ->Ya s(strlit "addr")addr ->QcT.YbM s YLM Ykl5.
Proof.
intros M(hp&_&_&_&Ts&Slot&Row&Owned)Rows Addr.
refine(Ykhv s inner_limit M _ eq_refl).
exists tx,(Yx outer),addr;split;[exact Ts|split;[exact(proj2 Slot)|split;[exact Addr|]]].
refine(YeJi s hp outer _ _ eq_refl Row _).
refine(YeJj _ _ _ _ _ _ Owned);intros v(r&In& <- &Width);exact(Rows r In Width).
Qed.
Lemma Ykxm {F}(s:state 64 F)hp src X:YhN s hp src X ->Ykxk s src.
Proof. intros Rows r In Width;exact(Ykxj s hp r(proj1(Rows r In Width))). Qed.
Lemma Ykxn {F}(s t:state 64 F)src:Ykxk s src ->
(forall r,List.In r src ->Yau r=32 ->Yj t(Yx r)24=Yj s(Yx r)24) ->Ykxk t src.
Proof.
intros B Keep r In Width;unfold Ykhn;rewrite(Keep r In Width);exact(B r In Width).
Qed.
Import Qd6 Qae.
End QdOB.
Module QdOC.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation driver:=(Yi guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgw QdNP QdNQ QdNR QdNS QdOA QdNs Qb4.
Local Abbreviation prologue:=(Yi guestFn_frame_prologue).
Import finite_map.
Import Qs1 QiN Qt6 QY QU QsT Qu4 QaI Qa3 Qas Qad QuM Qcqq QdOB Q1w QaR Qc4w QaA Qar QZ Qaq Qd6 Qae.
Definition Ykxo {F}(s:state 64 F)low bs tx msg fence first src:=Ykxk s src/\exists X,Y7 s bs tx msg fence first X/\
forall r,List.In r src ->Yau r=32 ->low<=w2n(Yx r) /\X(Yx r)88.
Lemma Ykxp {F}(s:state 64 F)low bs pl rows n bo arr tx log buf msg fence first:Ys9 low s s bs pl rows n bo arr tx log buf msg fence first ->exists outer src,Y1a tx outer src s/\Ykxo s low bs tx msg fence first src.
Proof.
intros(h0&outer&src&hp&old&fresh&warm&Ptr&Dir&Rows&Cache&Floor&Pair&Layout&Sep).
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(R:Y7 s bs tx msg fence first base)by(exists hp,old,fresh,warm;exact Layout).
pose proof(YhVz s s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm src h0
_ base R Layout eq_refl eq_refl eq_refl(fun r I W=>proj2(Sep r I W))Rows Ptr)as Ext.
exists outer,src;split.
- destruct Layout as(H&_&Limit&_&Tx&Fence&Msg&First&_).
assert(Eq:h0=hp)by(unfold Yo in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
exists h0;split;[exact Ptr|split;[exact Limit|split;[lia|exact Dir]]].
- split;[exact(Ykxm _ _ _ _ Rows)|].
eexists;split;[exact Ext|]. intros r I W;split;[exact(proj1(Sep r I W))|].
right;exists r;split;[exact I|split;[exact W|left;auto]].
Qed.
Lemma Ykxq {F}(s t:state 64 F)low bs tx msg fence first src:YjCw low s t bs tx msg fence first ->Ykxo s low bs tx msg fence first src ->Ykxo t low bs tx msg fence first src.
Proof.
intros Move(B&X&Own&High);destruct(Move X Own)as(Next&Keep).
split;[|exists X;auto].
apply(Ykxn s t src B);intros r I W.
destruct(High r I W)as(Lo&Cell).
pose proof Own as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds _ _ Cell)as(_&_&End).
pose proof(w2n_lt hp);unfold Yj;apply(Keep _ _ Cell Lo);unfold YB;rewrite Yq by lia;lia.
Qed.
End QdOC.
Module QdOD.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation driver:=(Yi guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgw QdNP QdNQ QdNR QdNS QdOA QdNs Qb4.
Local Abbreviation prologue:=(Yi guestFn_frame_prologue).
Import finite_map.
Import Qs1 QiN Qt6 QY QU QsT Qu4 QaI Qa3 Qas Qad QuM Qcqq QdOB Q1w QaR Qc4w QaA Qar QZ Qaq Qd6 Qae.
Import QdOC QmR Qcqk Qcqn Qcqp Q8E ReceiptHistoryRelocationStep Qaz QaD.
Local Abbreviation lookup:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Section Steps.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Theorem Ykxr input ctxt s0 k(s t:S)body ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start body s ->mapped s ->Pk s ->
(body=clear_storage \/body=lookup \/body=commit) ->
(body<>clear_storage ->exists addr,Ya s(strlit "addr")addr/\Key s addr) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->YZI s t tx.
Proof.
intros D start U P Root M((RM&Reads&Fields&Links) &_& (J&Cap&Buf) &_)Kind Addr Run.
destruct Layout as(Order&_&BL&LT&_&Sponge&_).
set(builder:=BuilderKeyBuffer buf).
destruct Kind as[-> | [-> | ->]].
- exact(YjDN s t bs pl rows n bo arr tx log builder msg fence first ret M RM Reads Fields Links Order Buf BL LT J Cap Run).
- destruct(Addr ltac:(discriminate))as(key&A&Query).
refine(YjDJ input ctxt s0 k s t ret 0 bs pl rows n bo arr tx log builder msg fence first
D Root U P Run(N.le_0_l _)Sponge key _ A(conj RM Reads)).
destruct Query as[L|R];[now left|right;exact(YguE s bs tx msg fence first key R Reads)].
- destruct(Addr ltac:(discriminate))as(key&A&Query).
exact(YjDR s t bs pl rows n bo arr tx log builder msg fence first ret M RM Reads Fields Links Order Buf BL LT J Cap key A Query Run).
Qed.
Definition Y4o low outer src(s:S):=Y1a tx outer src s/\Ykxo s low bs tx msg fence first src.
Lemma Ykxs(s t:S)low outer src:Pk t ->YZI s t tx ->YjCw low s t bs tx msg fence first ->Y4o low outer src s ->Y4o low outer src t.
Proof.
intros(_& (top& ? & ? & ? &T&_&Hi&_&Tx&Fence&Msg&First&_) &_)Step Move((hp&H&_&_&Dir) &Inner).
split;[|exact(Ykxq s t low bs tx msg fence first src Move Inner)].
exists top;split;[exact T|split;[exact Hi|split;[lia|exact(Step hp top outer src H T Dir)]]].
Qed.
Theorem Ykxt input ctxt s0 k(s t:S)body ret low outer src:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start body s ->mapped s ->Pk s ->
(body=clear_storage \/body=lookup \/body=commit) ->
(body<>clear_storage ->exists addr,Ya s(strlit "addr")addr/\Key s addr) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Pk t ->w2n tx<=low ->w2n(YE bs)+64<=low ->history_relocation_step log s t bs tx msg fence first ->Y4o low outer src s ->Y4o low outer src t.
Proof.
intros D start U P R M A B C Run T Low Hi Move.
refine(Ykxs s t low outer src T(Ykxr input ctxt s0 k s t body ret D U P R M A B C Run)_).
destruct Layout as(_&_&_&LT&_).
exact(YjD0 s t low bs tx msg fence first log ltac:(lia)Hi Move).
Qed.
End Steps.
End QdOD.
Module QdOE.
Import QbkL QcXE QcXG Qdo.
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
Import QFQ Q5V QcXF Qdo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe Q0x Qjp QbYg Qhe QJj Qbec Qee QDN QbNG QKp QY QT QFt QbLi QU Qr8 QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QJ1 QN Qas QG Qaz Qbv QaQ Qae Qea QlH QaW QCI QD4 Qm5 QmR QbkF.
Open Scope N_scope.
Import QcR QaU Qao Qam Q3s Qd4R Qd4S Qug QbkL Q9l Qar Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst arithmetic_reader.
 
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdOD QdOB QdOC Qcqo Q1w Qcqn Qcqq ReceiptHistoryRelocationStep Q8E Qcpe QcpZ QFQ QFt QjK.
Section Steps.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y4o bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Lemma settlement_relocate(s t:S):history_relocation_step log s t bs tx msg fence first ->YjCw low s t bs tx msg fence first.
Proof.
intros R;destruct Layout as(_&_&_&LT&_).
exact(YjD0 s t low bs tx msg fence first log ltac:(lia)High R).
Qed.
Lemma settlement_data(s t:S):Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->L s ->L t.
Proof.
intros A B C(Live&Inner);split;[exact(YjDS s t _ _ _ A B C Live)|].
exact(Ykxq s t low bs tx msg fence first src(settlement_relocate s t(history_relocation_data log s t bs tx msg fence first A B C))Inner).
Qed.
Theorem commit_live(en:S)ca:mapped en ->Ya en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->forall e,reached commit en clear_storage e ->L e.
Proof.
intros Map Addr CK Initial Live.
pose proof(proj1 Map)as Code.
pose proof Layout as(Order&_&Before&After&_).
set(builder:=BuilderKeyBuffer buf).
set(P:=fun x:S=>Pk x/\Key x ca/\L x).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v D B C(Q&K&I).
exact(conj(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first u v D B C Q)
(conj(YSC bs tx log msg fence first u v ca(history_relocation_data log u v bs tx msg fence first D B C)K)
(settlement_data u v D B C I))). }
assert(Leaves:forall a f xs x b ls rt o v,YjVR f=true ->reached commit en a x ->YN a f xs ->QJ.entry_call x f xs b ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(b,call)=(o,v) ->Yaf o ->0<=clock v ->P call ->P v).
{ intros a f xs x body ls rt o v Check Ax Here Enter u Eval0 Flow _ Inv.
pose proof(YbN _ en a x _ xs body ls rt Ax Here Enter)as Visit.
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
destruct Inv as(Q&Read&I).
pose proof Q as((Tables&Indexes&Ordered&Linked) &_& (J&C&K) &_).
assert(End:Pk v/\history_relocation_step log u v bs tx msg fence first/\YZI u v tx).
{ unfold YjVR in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=jset)in Id;subst body;destruct(YjVI(jset)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyK en u tx Code Visit Ts)as(tab&key&val&_&Link&T&E&V).
pose proof(Yx8 en u ca Code Addr Visit)as Eq.
change(Ya u(strlit "key")ca)in Eq;unfold Ya in E,Eq;rewrite Eq in E;injection E as<-.
destruct(packet_jset O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v ca val value(path_mapped _ _ _ _ Map Visit)Q Read(ex_intro _ tab(conj Link T))Eq V Eval)as(N&Move).
exact(conj N(conj Move(YjDQ en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Eval))).
- apply bool_decide_spec in Destroy;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(body=clear_storage)in Id;subst body;destruct(YjVI(clear_storage)u v o ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ Map Visit)Eval0 Flow)as(value& ->);rename Eval0 into Eval.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Yj6v O ws item bs pl rows n bo arr tx log buf msg fence first Layout u v value Mu Q Eval)as(N&Move).
exact(conj N(conj Move(YjDN u v bs pl rows n bo arr tx log builder msg fence first value Mu Tables Indexes Ordered Linked Order K Before After J C Eval))). }
destruct End as(N&Move&Dir).
exact(conj N(conj(YSC bs tx log msg fence first u v ca Move Read)
(Ykxs O ws item bs pl rows n bo arr tx log buf msg fence first u v low outer src N Dir(settlement_relocate _ _ Move)I))). }
intros e To.
assert(Pe:P en)by exact(conj Initial(conj CK Live)).
destruct(YjUb Yyz YjUi YjUj commit en P 0(fun _=>false)YjVR Map(fun u v _=>Same u v)
(fun a x r z Bad=>ltac:(discriminate))Leaves 4 clear_storage e ltac:(vm_compute;reflexivity)commit_tree_checked Pe To ltac:(apply N.le_0_l)ltac:(vm_compute;reflexivity))as[Done|[(a&x&Bad&_)|(a&x&f&xs&b&ls&rt&Leaf&Ax&Here&Enter&_&Px&In)]];[exact(proj2(proj2 Done)) |discriminate Bad|].
pose proof(proj1(path_mapped _ _ _ _ Map Ax))as Cx.
unfold YjVR in Leaf;apply orb_true_iff in Leaf as[Leaf|Leaf];apply bool_decide_spec in Leaf;subst f.
- pose proof(Qci.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=jset)in Id;subst b.
destruct(YjVG(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(proj2(proj2 Px)).
- pose proof(Qci.entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=clear_storage)in Id;subst b.
destruct(YjVH(set_locals ls(dec_clock x))clear_storage e Cx In ltac:(vm_compute;reflexivity))as(_& ->).
exact(proj2(proj2 Px)).
Qed.
Theorem commit_live_price(en:S)ca:mapped en ->Ya en(strlit "addr")ca ->Key en ca ->Pk en ->L en ->cheap_destroys commit en.
Proof.
intros M A K Q Live e R.
destruct(YklD en e(proj1 M)R)as(addr&Arg).
destruct(commit_live en ca M A K Q Live e R)as(Dir&Bound&_).
exact(Ykxl e tx outer src addr(path_mapped _ _ _ _ M R)Dir Bound Arg).
Qed.
End Steps.
End QdOE.
Module QdOF.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation driver:=(Yi guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgw QdNP QdNQ QdNR QdNS QdOA QdNs Qb4.
Local Abbreviation prologue:=(Yi guestFn_frame_prologue).
Import finite_map.
Import Qs1 QiN Qt6 QY QU QsT Qu4 QaI Qa3 Qas Qad QuM Qcqq QdOB Q1w QaR Qc4w QaA Qar QZ Qaq Qd6 Qae.
Import QdOC QmR Qcqk Qcqn Qcqp Q8E ReceiptHistoryRelocationStep Qaz QaD.
Local Abbreviation lookup:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Import QdOD QdOE QSa QcpY Qcpk QcpZ Qcpm Qcqr Qbo Qa4 Qkj Qb8 Qac Qah.
Section Steps.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y4o bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Definition paid(key:word 64)(s:S):=Pk s/\Key s key/\L s.
Lemma paid_frame(s t:S)key:Yl t=Yl s ->paid key s ->paid key t.
Proof.
intros E(Q&K&I).
pose proof(f_equal(@Yy _)E:Yy t=Yy s)as A.
pose proof(f_equal(@memaddrs 64 _)E:memaddrs t=memaddrs s)as B.
pose proof(f_equal(@be 64 _)E:be t=be s)as C.
exact(conj(Yj6H O ws item bs pl rows n bo arr tx log buf msg fence first s t A B C Q)
(conj(YSC bs tx log msg fence first s t key(history_relocation_data log s t bs tx msg fence first A B C)K)
(settlement_data O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s t A B C I))).
Qed.
Lemma paid_copy(s t:S)hp top key:paid key s ->fresh_output s t hp top ->table_heap_frame s t hp top ->paid key t.
Proof.
intros(Q&K&I&R)F H.
destruct(Yj82 O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top Q H
ltac:(intros k In;apply(fresh_globals _ _ _ _ F);cbn[YTW]in In;destruct In as[<-|[<-|[<-|[<-|[]]]]];discriminate))as(N&Move).
split;[exact N|split;[exact(YSC bs tx log msg fence first s t key Move K)|]].
split;[|exact(Ykxq s t low bs tx msg fence first src(settlement_relocate O ws item bs pl rows n bo arr tx log buf msg fence first Layout low Low High s t Move)R)].
destruct H as[A B _ Span _ Tx Dom Byte Older].
exact(YjDU s t tx outer src hp top I A B Span Tx Dom Byte Older).
Qed.
Theorem Ykxu input ctxt s0 k caller(s t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yeu caller ->Yba start ws ->reached Yb4 caller lookup s ->reached QG.entry_call start lookup s ->mapped s ->Ya s(strlit "addr")key ->paid key s ->evaluate(lookup,s)=(Some(panSem.Return ret),t) ->paid key t.
Proof.
intros D start U P Rc Work A R M Addr(Q&K&I)Run.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(Yj8N O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0(Yae _ _ _ D)
(fun u a rv v At Qu Au Ku Ev=>Yj6w O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller u v a rv 0 D Rc At U P Ev(N.le_0_l _)Work Qu Au Ku)s key(conj A R)Q K Addr ret t Run)as(_&N&Move).
exact(conj N(conj(YSC bs tx log msg fence first s t key Move K)
(Ykxt O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k s t lookup ret low outer src
D U P R M Q(or_intror(or_introl eq_refl)) (fun _=>ex_intro _ key(conj Addr K))Run N Low High Move I))).
Qed.
End Steps.
End QdOF.
Module QdOG.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import Qli QdOF QdOD QdOE Q8E Qcpm Qa4 Qb8 Qkj.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setter.
Variables(T:prog 64)(reach:list funname).
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Hypothesis through_table:forallb(Yws[strlit "modify_state_commit"]YkX(no_destroy reach))(functions guestAst)=true.
Hypothesis through_root:Qax.excludes_site YkX(no_destroy reach)body=true.
Hypothesis YjUi:forallb(Qax.YaG other_commit(in_list reach))(functions guestAst)=true.
Hypothesis site_root:Qax.excludes_site other_commit(in_list reach)body=true.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y4o bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Local Example writer_callees:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem paid_writer input ctxt s0 k caller(s:S)ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yeu caller ->Yba start ws ->Yzx start caller body s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys body s.
Proof.
intros D start U P Rc Work Base M Addr Amount Init.
assert(Read:forall g z val,reached body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(getter,g)=(Some(panSem.Return val),z) ->Pay ca z).
{ intros g z val V E Arg Get.
destruct(Yj8K start caller body s getter g Base V)as(A&Site).
exact(Ykxu O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller g z ca val
D U P Rc Work A Site(path_mapped _ _ _ _ M V)Arg(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s g ca E Init)Get). }
refine(cheap_through[strlit "modify_state_commit"](no_destroy reach)body s through_table through_root(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qci.entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit)in Id;subst b0.
pose proof(YbN _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaU _ _ YjUi body s x0 x(proj1 M)site_root Ac)as Not;unfold other_commit in Not.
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
destruct(paid_copy O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High z u hp top ca(Read g z val Visit E Arg Get)Fresh Frame)as(Q&K&Live).
exact(commit_live_price O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High u ca(path_mapped _ _ _ _ M At)A K Q Live).
Qed.
End Setter.
End QdOG.
Module QdOH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbE9 Qbp QaT Qeq QJ Qah QQP Q3J Qa4 QN SiteTracker QAm Qkj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import List.
Import ListNotations.
Import Q3R Qcpg Qcps QY QU Qao.
Fixpoint bound_pair(p:prog 64):option(prog 64*prog 64):=match p with|Dec k _ _ q=>if free_name YXv k then bound_pair q else None|DecCall k _ f _ q=>if Yiks f&&free_name YXv k then bound_pair q else None|Seq a(Seq b rest)=>match collect_sites Yikp rest with nil=>Some(a,b)|_=>None end|_=>None end.
Local Example receipt_pair:bound_pair Yeu=Some(sender_credit,YjEg).
Proof. vm_compute;reflexivity. Qed.
Local Example no_reader:Yiks(strlit "create_ether")=false.
Proof. vm_compute;reflexivity. Qed.
Section Pair.
Context {F}(s:state 64 F)(L:state 64 F->Prop).
Hypothesis same:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
(forall k,List.In k YXv ->FLOOKUP(locals y)k=FLOOKUP(locals x)k) ->L x ->L y.
Hypothesis first:forall x y,reached Yb4 s sender_credit x ->lreach Yeu s sender_credit x ->L x ->evaluate(sender_credit,x)=(None,y) ->L y.
Theorem credit_sites q u args:code s=Yh ->L s ->lreach Yeu s q u ->YN q(strlit "create_ether")args ->reached Yb4 s q u/\ L u/\(q=sender_credit \/q=YjEg).
Proof.
intros C Seed Visit Here.
assert(Mark:Yikp q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
assert(Walk:forall p v,bound_pair p=Some(sender_credit,YjEg) ->reached Yb4 s(before_mark YJd p)v ->lreach Yeu s p v ->code v=Yh ->L v ->lreach p v q u ->reached Yb4 s q u/\ L u/\(q=sender_credit \/q=YjEg)).
{ induction p;intros st Test At Lex Code Live Trail;cbn[bound_pair]in Test;try discriminate Test.
- match type of Test with context[if ?b then _ else _]=>destruct b eqn:Free;[|discriminate Test]end.
destruct(lreach_first _ _ _ _ Trail)as[(Eq&_)|(q1&w&Edge&R)];[subst q;contradiction|].
inversion Edge;subst.
refine(IHp _ Test _(lrs _ _ _ _ _ _ Lex Edge)Code(Yj7Q YXv L same _ _ _ Free Live)R).
eapply reached_child;[exact At|cbn[before_mark YJd];eapply dec_run;[eassumption|reflexivity]].
- destruct p2;try discriminate Test.
destruct(collect_sites Yikp p2_2)eqn:NoneLeft;[|discriminate Test].
injection Test as -> ->.
destruct(lreach_seq _ _ _ _ _ Trail)as[(Eq&_)|[Left|(mid&Run&Rest)]];[subst q;contradiction| |].
+destruct(YFC _ _ _ _ _ _ Left)as[-> ->].
split;[eapply reached_child;[exact At|apply seq_left_run]|auto].
+destruct(lreach_seq _ _ _ _ _ Rest)as[(Eq&_)|[Right|(last&Done&Last)]];[subst q;contradiction| |].
*destruct(YFC _ _ _ _ _ _ Right)as[-> ->].
assert(A:reached Yb4 s sender_credit st)by(eapply reached_child;[exact At|apply seq_left_run]).
split;[eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Run]|apply seq_left_run]|].
split;[exact(first _ _ A(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))Live Run)|auto].
*pose proof(QbE9.selected_lexical_site _ _ _ _ _ Last Mark)as InSite.
rewrite NoneLeft in InSite;contradiction.
- match type of Test with context[if ?b then _ else _]=>destruct b eqn:Read;[|discriminate Test]end.
apply Bool.andb_true_iff in Read as[Read Free].
destruct(lreach_first _ _ _ _ Trail)as[(Eq&_)|(q1&w&Edge&R)].
+subst q;destruct Here as[->_];rewrite no_reader in Read;discriminate Read.
+inversion Edge;subst.
match goal with Run:evaluate _=_,Enter:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yikt _ _ _ _ _ _ _ _ Read Code Enter Run)as MG;pose proof(evaluate_code_invariant _ _ _ _ Run)as K;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_)end.
refine(IHp _ Test _(lrs _ _ _ _ _ _ Lex Edge)(eq_trans K Code)_ R).
*eapply reached_child;[exact At|cbn[before_mark YJd];eapply Yvh;eapply l_cont;first[eassumption|reflexivity]].
*eapply(Yj7Q YXv L same _ _ _ Free);eapply same;[exact MG|exact D|exact B|reflexivity|exact Live]. }
exact(Walk _ _ receipt_pair(reached_root _ _) (lr0 _ _)C Seed Visit).
Qed.
End Pair.
End QdOH.
Module QdOI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbQT QcG5 QCE QaN QjF QcH Qdm QCb Qe9 QaWS Qdq QOv QdN Qbu Qah Qac Qbe QQ QG Qab Qaa QJ Qaf Qao Qbn QDU QaU Qap QbG Qae Qad Qbo QN QT QU Qam QaV QbB Qpc Qtl Qbr Qaw QaK QWn Qtn Qj0 Qkr Qjn Qb3D QbI QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QcG6 SiteTracker QdDj.
Import QdNV QdNb Q6u QnD Qd0 Qa4.
Definition YSZ(clear:bool):=if clear then strlit "clear_account_preserving_balance" else strlit "create_ether".
Section Settlement.
Variable clear:bool.
Local Abbreviation f:=(YSZ clear).
Fixpoint settlement_cut(p:prog 64):option(prog 64):=match p with|Seq a b=>if mentions f a then None else settlement_cut b|Dec _ _ _ b=>settlement_cut b|DecCall x _ g _ b=>if bool_decide(g=f)then None else if bool_decide(x=strlit "out")then Some p else settlement_cut b|_=>None end.
Lemma Ykxv {F}(en e:state 64 F)p q args:settlement_cut p=Some YcP ->lreach p en q e ->YN q f args ->exists site,reached p en YcP site/\lreach YcP site q e.
Proof.
revert en;induction p;intros en Check At Here;cbn[settlement_cut]in Check;try discriminate Check.
all:lazymatch type of At with|lreach(Seq ?a ?b)_ _ _=>destruct(mentions f a)eqn:No in Check;[discriminate|];destruct(YK2 _ _ _ _ _ _ _ At Here No)as(z&Run&Rest);destruct(IHp2 z Check Rest Here)as(site&Path&Tail);exists site;split;[|exact Tail];eapply Yn;[eapply reached_child;[apply reached_root|eapply seq_right_run;exact Run]|exact Path]
|lreach(Dec _ _ _ _)_ _ _=>destruct(lreach_dec _ _ _ _ _ _ _ _ _ At Here)as(v&Read&Sh&Rest);destruct(IHp _ Check Rest Here)as(site&Path&Tail);exists site;split;[|exact Tail];eapply Yn;[eapply reached_child;[apply reached_root|eapply dec_run;[exact Read|exact Sh]]|exact Path]
|lreach(DecCall ?x _ ?g _ _)_ _ _=>destruct(bool_decide(g=f))eqn:No in Check;[discriminate|];destruct(bool_decide(x=strlit "out"))in Check;
[apply(f_equal(fun v=>match v with Some p=>p|_=>Skip end))in Check;cbn beta iota in Check;exists en;rewrite<-Check;exact(conj(reached_root _ _)At)|];destruct(YgU _ _ _ _ _ _ _ _ At)as[(-> &_)|(pc&ls&rt&val&mid&Call&Run&Sh&Rt&Rest)];
[destruct Here as(-> &_);assert(X:bool_decide(f=f)=true)by(apply bool_decide_spec;reflexivity);congruence|destruct(IHp _ Check Rest Here)as(site&Path&Tail);exists site;split;[|exact Tail];eapply Yn;[eapply reached_child;[apply reached_root|econstructor;eassumption]|exact Path]]end.
Qed.
End Settlement.
Theorem Ykxw clear {F}(en e:state 64 F)q args:lreach Yai en q e ->YN q(YSZ clear)args ->exists site body ls rt val u,reached Yai en YcP site/\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]body ls rt/\
evaluate(body,set_locals ls(dec_clock site))=(Some(panSem.Return val),u) /\shape_of val=One/\shape_of val=rt/\
lreach Yeu(set_var(strlit "out")val(set_locals(locals site)u))q e.
Proof.
intros Path Here.
destruct(Ykxv clear en e Yai q args ltac:(destruct clear;vm_compute;reflexivity)Path Here)as(site&Reach&Tail).
destruct(YgU _ _ _ _ _ _ _ _ Tail)as[(-> &_)|(pc&ls&rt&val&mid&Call&Run&Sh&Rt&Rest)].
- destruct Here as(Bad&_);destruct clear;discriminate Bad.
- exists site,pc,ls,rt,val,mid;auto 8.
Qed.
End QdOI.
Module QdOJ.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import Qli QdOF QdOD QdOE Q8E Qcpm Qa4 Qb8 Qkj.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdOG QdND QdOC QdOB QdNp QcpZ.
Local Abbreviation credit:=(Yi guestFn_create_ether).
Local Abbreviation erase:=(Yi guestFn_clear_account_preserving_balance).
Import QdOI.
Local Example YfZs:FLOOKUP Yh(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example Yj9U:FLOOKUP Yh(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(erase,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ykxx input ctxt s0 k clear(x:S)args b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->code x=Yh ->QJ.entry_call x(YSZ clear)args b ls rt ->reached QG.entry_call(set_clock k s0)b(set_locals ls(dec_clock x)) ->b=(if clear then erase else credit) /\amount_shaped(set_locals ls(dec_clock x)).
Proof.
intros D C(vs&_&Look&_)Site.
pose proof(code_hash_word input ctxt s0 k _ _ D Site)as H.
unfold lookup_code in Look;rewrite C in Look.
destruct clear;cbn[YSZ]in Look.
- rewrite Yj9U in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst.
split;[reflexivity|split;[|split;[|exact H]]];intros v V;discriminate V.
- rewrite YfZs in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&R);apply bool_decide_spec in R;inversion R;subst.
match goal with W:list.LIST_REL _[_]_|- _=>inversion W;subst end.
split;[reflexivity|split;[|split;[|exact H]]];intros v V;[|discriminate V].
match goal with A:snd(_,Comb _)=shape_of ?w|- _=>change(Some w=Some v)in V;injection V as<-;exact(eq_sym A)end.
Qed.
End QdOJ.
Module QdOK.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import Qli QdOF QdOD QdOE Q8E Qcpm Qa4 Qb8 Qkj.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcpZ Qaai QagQ QagR Qfc Qbm QN QagS Qcqr QdND.
Section PayReturn.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y4o bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Local Example writer_callees:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ykxy input ctxt s0 k caller(s:S)ca mid post rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yeu caller ->Yba start ws ->Yzx start caller body s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->reached body s YwT mid ->evaluate(YwT,mid)=(Some(panSem.Return rv),post) ->Pay ca post.
Proof.
intros D start U P Rc Work Base M Addr Amount Init At0 After.
assert(Read:forall g z val,reached body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(getter,g)=(Some(panSem.Return val),z) ->Pay ca z).
{ intros g z val V E Arg Get.
destruct(Yj8K start caller body s getter g Base V)as(A&Site).
exact(Ykxu O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller g z ca val
D U P Rc Work A Site(path_mapped _ _ _ _ M V)Arg(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s g ca E Init)Get). }
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaD(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(y&Invoke&Ret).
destruct(Yc5 mid y None(strlit "modify_state_commit")args Invoke)as(b&ls0&rt0&v&last&En&CallRun&End&_).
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
destruct(paid_copy O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High z u hp top ca(Read g z val Visit E Arg Get)Fresh Frame)as(Q&K&Live).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(Yj6u O ws item bs pl rows n bo arr tx log buf msg fence first Layout u last ca v Mu Q A K CallRun)as(N&Move).
pose proof(Ykxt O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k u last commit v low outer src
D U P(Yn _ _ _ _ _ _(proj2 Base)At)Mu Q(or_intror(or_intror eq_refl)) (fun _=>ex_intro _ ca(conj A K))CallRun N Low High Move Live)as Lt.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
exact(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High last(empty_locals y)ca End(conj N(conj(YSC bs tx log msg fence first u last ca Move K)Lt))).
Qed.
End PayReturn.
End QdOK.
Module QdOL.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import Qli QdOF QdOD QdOE Q8E Qcpm Qa4 Qb8 Qkj.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdOG QdND QdOC QdOB QdNp QcpZ.
Local Abbreviation credit:=(Yi guestFn_create_ether).
Local Abbreviation erase:=(Yi guestFn_clear_account_preserving_balance).
Definition wipe:prog 64:=panLang.Call(Some(None,None))(strlit "destroy_storage")[Var Local(strlit "addr")].
Lemma erase_eq:erase=Seq wipe(writer_body cleared_rest).
Proof. reflexivity. Qed.
Section Charges.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y4o bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Theorem paid_credit input ctxt s0 k caller(s:S)ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yeu caller ->Yba start ws ->Yzx start caller credit s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys credit s.
Proof.
destruct create_through as(A&B&C&E).
exact(paid_writer create_rest account_reach create_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller s ca).
Qed.
Lemma paid_wipe s ca:mapped s ->Pay ca s ->cheap_destroys wipe s.
Proof.
intros M Pay0 e R.
destruct(reached_step _ _ _ _ R)as[[E _]|(p&t&E&Next)];[discriminate E|].
unfold wipe in E;inversion E;subst.
destruct(YklB s _ p ls rt(proj1 M)H5)as(-> &addr&A).
set(u:=set_locals ls(dec_clock s))in*.
destruct(YjVH u(Yi guestFn_destroy_storage)e(proj1 M)Next ltac:(vm_compute;reflexivity))as(_& ->).
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as(_&_&L0&B&_).
exact(Ykxl u tx outer src addr M L0 B A).
Qed.
Theorem paid_erase input ctxt s0 k caller(s:S)ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yeu caller ->Yba start ws ->Yzx start caller erase s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->cheap_destroys erase s.
Proof.
intros D start U P Rc Work Base M Addr Amount Pay0 e R.
rewrite erase_eq in Base,R.
destruct(step_seq wipe(writer_body cleared_rest)s YkX(Yi guestFn_destroy_storage)e eq_refl eq_refl R)as[Inside|(m&Run&Later)].
{ exact(paid_wipe s ca M Pay0 e Inside). }
destruct(Yj8F _ _ s None m Run ltac:(intro H;contradiction))as(_&b&ls&rt&v&t&En&Ev& ->).
destruct(YklB s _ b ls rt(proj1 M)En)as(-> &_).
set(u:=set_locals ls(dec_clock s))in*.
assert(V:reached(Seq wipe(writer_body cleared_rest))s(Yi guestFn_destroy_storage)u).
{ eapply reached_child;[eapply reached_child;[constructor|apply seq_left_run]|apply called_run with(rt:=rt);exact En]. }
pose proof(Yn _ _ _ _ _ _(proj2 Base)V)as Site.
destruct(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High s u ca eq_refl Pay0)as(Q&K&Live).
destruct(Yj6v O ws item bs pl rows n bo arr tx log buf msg fence first Layout u t v M Q Ev)as(N&Move).
pose proof(Ykxt O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k u t _ v low outer src
D U P Site M Q(or_introl eq_refl)ltac:(intros H;contradiction H;reflexivity)Ev N Low High Move Live)as Lt.
set(z:=set_locals(locals s)t)in*.
pose proof(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High t z ca eq_refl(conj N(conj(YSC bs tx log msg fence first u t ca Move K)Lt)))as PayZ.
assert(Z:reached(Seq wipe(writer_body cleared_rest))s(writer_body cleared_rest)z).
{ eapply reached_child;[constructor|apply seq_right_run;exact Run]. }
pose proof(Yj8K start caller _ _ _ _ Base Z)as Bz.
destruct cleared_through as(A&B&C&E).
refine(paid_writer cleared_rest account_reach cleared_tail A B C E O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller z ca D U P Rc Work Bz(path_mapped _ _ _ _ M Z)Addr _ PayZ e Later).
exact(conj(proj1 Amount)(conj(proj1(proj2 Amount))(code_hash_word input ctxt s0 k _ z D(proj2 Bz)))).
Qed.
End Charges.
End QdOL.
Module QdOM.
Import QVL QcXH QuE Qdo QJj.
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
Import Qjh Qhe QXT QbkL Qyf QD4 Qbf3 QbeT Qxl QHV Qee QCu Qb6 Q0f QEP QeH Qar QT QCZ QU QcLK Qan QaJ Qaj Qvc QQ QbS Qs4 Qn5 Qab Qai QJ Qb8 Qac Qah QcRE QWO Qny QhD QqA QnS Qaa QN Qaq QdC QG Qaz QcV2 Qij Qag Qa7 QlU QdD Qcz Qjg Qii Qmp Qbi QaT Qaf.
Open Scope N_scope.
Import Qm1 Qla Qas QJ QIW QJz QdT QcR Q3s Qug QNg QjK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QaN QaWS QQ Qaw Qab QeY Qac Qaf QJ Qbm Qaa Qae Qbo Qam Qay QbX Qad QN.
Import QSa QaO QU QZ QdH QOj QGq Qais Qait.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Import Qli QdOF QdOD QdOE Q8E Qcpm Qa4 Qb8 Qkj.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcpZ Qaai QagQ QagR Qfc Qbm QN QagS Qcqr QdND QdOK QdOL.
Definition Ykxz(body:prog 64):=forall(s t:S)rv,evaluate(body,s)=(Some(panSem.Return rv),t) ->exists mid post,reached body s YwT mid/\
evaluate(YwT,mid)=(Some(panSem.Return rv),post) /\Yl t=Yl post.
Lemma Yky0:Ykxz(writer_body create_rest).
Proof.
intros s t rv Run.
assert(Site:reached(writer_body create_rest)s(writer_body create_rest)s)by constructor.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&Lk&Enter&Look&Next&Rest&End&Cfin).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD YY1 YV6 b fin rv eq_refl Rest)as(u&Copy&Add).
assert(AtU:reached(writer_body create_rest)s YV6 u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YeS _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk2&SumAt&Plus&St&Rem&Finish&Cpost).
lazymatch type of Rem with evaluate(_,?x)=_=>set(st:=x)in*end.
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YwT st post rv eq_refl Rem)as(mid&StoreRun&After).
exists mid,post;split;[eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]|exact(conj After(eq_trans End Finish))].
Qed.
Lemma Yky1:Ykxz(writer_body cleared_rest).
Proof.
intros s t rv Run.
assert(Site:reached(writer_body cleared_rest)s(writer_body cleared_rest)s)by constructor.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&Lk&Enter&Look&Next&Rest&End&Cfin).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaD YY1 YdW1 b fin rv eq_refl Rest)as(c&Copy&Writes).
assert(AtC:reached(writer_body cleared_rest)s YdW1 c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 0)])(Const(n2w 0)))YdW2 c fin rv eq_refl Writes)as(d&Zero&More).
assert(AtD:reached(writer_body cleared_rest)s YdW2 d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaD(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 48)])(Var Global(strlit "empty_code_hash")))YwT d fin rv eq_refl More)as(mid&Hash&After).
exists mid,fin;split;[eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]|exact(conj After End)].
Qed.
Section PayReturn.
Variable T:prog 64.
Hypothesis tail:writer_tail T.
Local Abbreviation body:=(writer_body T).
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Hypothesis Layout:Yrm O ws item bs pl rows n bo arr tx log buf fence first.
Local Abbreviation Pk:=(You O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(YuQ bs tx msg fence first).
Variables(low:N)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(Y4o bs tx msg fence first low outer src).
Hypothesis Low:w2n tx<=low.
Hypothesis High:w2n(YE bs)+64<=low.
Local Abbreviation Pay:=(paid O ws item bs pl rows n bo arr tx log buf msg fence first low outer src).
Hypothesis Ends:Ykxz body.
Theorem Yky2 input ctxt s0 k caller(s:S)ca t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start Yeu caller ->Yba start ws ->Yzx start caller body s ->mapped s ->Ya s(strlit "addr")ca ->amount_shaped s ->Pay ca s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Pay ca t.
Proof.
intros D start U P Rc Work Base M Addr Amount Init Run.
destruct(Ends s t rv Run)as(mid&post&At&Ev&E).
exact(paid_frame O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High post t ca E(Ykxy T tail O ws item bs pl rows n bo arr tx log buf msg fence first Layout low outer src Low High input ctxt s0 k caller s ca mid post rv D U P Rc Work Base M Addr Amount Init At Ev)).
Qed.
End PayReturn.
End QdOM.
Module QdON.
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
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT Qdg QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qav Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz QaM Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP QaC Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QbN QgO QbE QgM QfZ Qck Qfk QL5 Qc8 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QED QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qao Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 QAm Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 Qaa QNq QaI QNe QN Qaq QG Qae QxJ QdD Qcz QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q82 Q7k Qd3U Qd3V.
Import QgF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qnv QuC Qd5p QRD QQn Qcrh Qod QTf QHh Qzw QLK QRI QST QIz Qur QpT QFE Qc0 Qdz QRx QrH Qic Qcb Qchn Qcu8 QPE Qv1 QCN Qu3 QGm QSE QZO QLH Qcrk Qd6o Qd6r Qd6v Qd6w.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6x.
 
Import Qd72 Qd79 QdDP Qd6z QdJ QxE Qk6 Qad.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QdDP QdDQ QcvM QcvJ Qd6x QdAg QdC2 QyI QdF Qh6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qd6x.
Local Opaque evaluate Yh guestAst.
Definition Yky3(start:S)lower:=forall site ls ret out,reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached QG.entry_call start Yeu caller ->lower+13<=clock ret ->exists en bo arr pl rows n bs msg tx,YjaT en ret bo arr pl rows n bs msg out tx.
Theorem Yky4 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YjaD start(lower+1+1+1+1+1) ->Yky3 start lower.
Proof.
intros D start(Transfers&Bank)U P Vectors Clears Results sc els ret packet Rc Enter Body caller Cont Tfin.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(YaE _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(YMI input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YKW input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjaF _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YLB start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjaE _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Hit)as Ten.
destruct(YQD input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjDv start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Qcrh.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(YDr input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
 
destruct(YjGv input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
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
destruct(YjGw input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs
D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
pose proof Facts as((MsgW&Region&Cell&PtrLow&_) &_&_& (Tabs&_) &_).
assert(Ts:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))by(destruct Tabs as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T&_);exact T).
assert(Seeds1:YbY start(lower+1+1))by(intros high H;exact(Seeds high ltac:(lia))).
pose proof(Ynb start lower(lower+1)ltac:(lia)Auth)as Auth1.
pose proof(Y4B start(lower+1)(lower+1+1)ltac:(lia)Sites)as Sites1.
pose proof State as(((_&CacheEn&_) &_) &_).
assert(Hen:Yo en tx).
{ pose proof CacheEn as(h&_&_&Hh&_).
pose proof(YjaM input ctxt s0 k(lower+1)b en sc bo arr pl rows n bs c h D U1 P1 Seeds1(Yjaj start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs)Rest Places Rb Cat At State Hh Hit ltac:(lia))as T.
rewrite Ts in T;injection T as<-;exact Hh. }
assert(Wrapper:reached QG.entry_call start Ybf(set_locals els(dec_clock sc)))by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
destruct(YAW _ _ _(YP _ _(proj1 M)_ _ Wrapper)Body)as(out&Out&Top&_).
injection Out as<-.
exists en,bo,arr,pl,rows,n,bs,msg,tx.
destruct PtrLow as[->|Low].
- exact(Yk0V input ctxt s0 k(lower+1)b en bo arr pl rows n bs c tx sc ret els msg packet D U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)Auth1 Sites1 Roots Debits
Places Rb Cat At State Hen Hit Enter MsgW Cell Top Body ltac:(lia)).
- exact(YjaU input ctxt s0 k(lower+1)b en sc ret els msg ptr packet bo arr pl rows n bs c rcs tx D U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)Auth1 Sites1 Roots Debits
Places Rb Cat Seed Rcs At State Hen Hit Enter MsgW Region Cell Low Top Body ltac:(lia)).
Qed.
Theorem Yky5 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YLn start ->forall lower,lower<=clock start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yky3 start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbY start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(Yy1 input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjme input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Yjaj start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjaD start(lower+1+1+1+1+1))by exact(Yjmd input ctxt s0 k(lower+1)D(YjZf start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(YjKQ input ctxt s0 k(lower+1)D U P Seeds(Yjt9 start _(YjtA input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjK4 input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk0Y input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
exact(Yky4 input ctxt s0 k lower D Meter U P Vectors Clears Results).
Qed.
End QdON.
Module QdOO.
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
Import QEU QaE Qat Qgo Qau Qcw QcG Qb62 QWI QWS Qa1 QJP QVE QaX QbC Qb1L Q8h QcA Qdp QbW Qq9 QvV QD3 Qon QeC Qmw QGR QTk QGG QP8 Qb1 Qez Qbm QZA Qc5 QHT Qdg QVy QV3 Qgg Qc6 Qdn Qjm Qda QAl Qvg QmJ QaK QcH QyE Qfw Qap QXk Qo9 QC0 Qrn QiV QdL Qe9 QCb QXd Qud Qca QuR Qmr Qq2 Qc2 QvP QdQ QjR QtJ QNy Qlo Qa9 QaH Qa3 QW4 Qi9 QeD QjF Qw1 QiB QTl QvE QAV QaB QtI Q6t QxT Qfc QqZ Qml Q6y Qj6 Qu2 QbP Q0K QFZ QQb QnM Qqw Qls Qmm Qpf Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD QgT QgK Qav Qvm Qu6 Qnp QpE Q34 QRJ QQm QbT Qxt Qlg QBL Qbz QaM Q5H Qb2 QfJ QBT QB0 QuA QyY Qr4 QRt Q6u QLG QoO QR5 QNU QNX Qd3S Qas5 QarS Qas7 Qas9 Qwa QqF Qas4 QarP QaC Qaw QcD QaP QbI QaG Qg1 Qfs QdR Qdd Qbc QaL Qbf Qc1 Qlj QbN QgO QbE QgM QfZ Qck Qfk QL5 Qc8 QaeM QaO Qmn Qkr QjL QfY Qcf Qbp Qbe QA0 QdN Qbn Qbt QbX Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ QL6 QtX Qc2I QcGw QSt QmO Qah7 Qqt QCm QbAq QQS Qah6 Qf7 Qak QPw Qagf QED QbWq Qagj QagV QagX Qew Qvu QbG ProtectedGlobal QcGx QAt Qao Qbu QER Qas6 QarO QsX Q4i QFC Q6b QlI Qjw QlG QWd Qas2 QagJ QcqY Qn0 QAm Qb9 Qcj Qd6 QbMW QcI Qjp QhH QbTj Qxl Qbbd Qcy QY QT Qag QRL Qan QaJ Qaj QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 Qaa QNq QaI QNe QN Qaq QG Qae QxJ QdD Qcz QSr Q3z QeT Qa4 Qb7 Qa7 Qbi QaT Qcl QiA Qkj Qm2 Q4u Qii Qjg QlU QeL Qay QcmM QcmK QcF Qn7 QeI QaQ QmR Qaz QaD Qa6 Qbv Qar Qb6 QEG Qas QaA QaW QlH QgH Qad QnS Qcbs Qah Qij QEP Qac QZ4 QbA Qax Qbw Qbj QNI Q8E QcpS Qwq QM6 QMM Q8P QME QM7 QcpU Qbo QZ QCu ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q0f Qbmb QCZ Qcn QaS QcpX Qcbv QU QcpY QcpZ Qcpa Qcpb Qcpc Qcpe Qcpf Qcpg Qcph Qcpi Qcpj Qcpk Qcpl Qcpm Qcpn Qcpo Qcpp Qcpq Qcpr Qcps Q9T Q8B Qcd QaV QcmS QaN Qkg QcqU Qfo QiI Q1w QaR Qkm QsT Qu4 QfM Ql7 Qc4w Qfm QdC Qea QlS Q1V Qd3T QcqZ Q82 Q7k Qd3U Qd3V.
Import QgF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qnv QuC Qd5p QRD QQn Qcrh Qod QTf QHh Qzw QLK QRI QST QIz Qur QpT QFE Qc0 Qdz QRx QrH Qic Qcb Qchn Qcu8 QPE Qv1 QCN Qu3 QGm QSE QZO QLH Qcrk Qd6o Qd6r Qd6v Qd6w.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6x.
 
Import Qd72 Qd79 QdDP Qd6z QdJ QxE Qk6 Qad.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qud QcI Qn7 QY QT Qag QU Qca Qan QuR Qmr Qq2 QQ Qai Qaf Qc2 QJ QvP QeT QN Qas QG QdQ QjR Qae Qay.
Import HostMemory.
Import QtJ QNy Qml QpE Qlo Qa9 QaH Qas Qa3 Qaq QY QaP QW4 Qi9 QeD QaN Qbp QjF QaV Qck Qaa QJ Qac Qa4 QbN Qkj QQ Qab Qam Qad Qdq QaB Qw1 QiB QTl QvE QAV Qaf.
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
Import QaB QmO QY QtI QaN QQ QbS Qbr Qab Q6t QJ QxT Qwq Qfc Qa4 QN QG QqZ Qml Qam QAm Q6y Qj6 Qu2 QbP Qaz Q0K QFZ QR5 QQb QnM Qqw Qls Qmm Qr4 Qpf QcI Qtt QBE Qtz QeE QdX Qcq QLL Qib QnD Qb8 QgT QgK Qav Qaj Qvm Qu6 Qnp QpE Qdq QNU Q34 QRJ QQm QcF QbT QoO Qxt Qqt Qlg QBL Qbz Q5H Qbi QaT Qb7 Qa7 Qm2 Qbv Qag Qb2 Qij QfJ QcpQ QNX QZS QcpO QEv QBT QB0 QuA Qcp3 Qgo QdJ QZ QpT QAt QRt QRS Qcqv Qcqw Qcqj QQn Qur Qdw QTZ Qcra QcrU Qu3 QKD QGp Qcb QaM Qaa Qcrh QlA.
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
Import QG QN Qai QQ QY QaN Qb2 Qca QpT Qdt Qam Qa4 Qbr QJ Qac Qkj QbN QeT QpE QAV QHh Qzw QST QIz Qcrj QGm QZO Qcrl Qtt Qur Qav Qaj Qab Qcu5 Qcu6 QG0 QNX QQn QXz Qj6 Qu2 QfJ QZS QAt QEv QcuJ QRS Q1w QuM Qcuy Qcux QcuW QcuX QcuI Q7G QcuT Qcuz Qcv0 Qcv1 QLH QCN Qu3 Qv1 Qzs QzA QcuV QsS Qc2 Qcs QJM Qlo QgF Qwq Qyb QKD QoY QlA QLI QcvV QcvU Qczf QcuK QcuH Qnv Qd77 Qd78 QxE Qk6 QdJ Qd79 Qd7A QUN QW9 Q7k Qd3T Qd3V Qd75 QyY QiT Qd7B QdAi QdAj QdBC QdBV QdBW Q66 QuC QdDP QdDQ QcvM QcvJ Qd6x QdAg QdC2 QyI QdF Qh6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qd6x.
Local Opaque evaluate Yh guestAst.
Definition Yky6(start:S)lower:=forall site ls ret out,reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->evaluate(Ybf,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached QG.entry_call start Yeu caller ->lower+13<=clock ret ->exists bs pl rows n bo arr tx log buf msg fence first,payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\w2n tx<=w2n out/\
Y7 caller bs tx msg fence first(fun p k=>p=out/\k=96) /\
(exists en,YjaT en ret bo arr pl rows n bs msg out tx).
Theorem Yky7 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->vectors_at_entries start(lower+1+1) ->cache_clear_returns start(lower+1+1) ->YjaD start(lower+1+1+1+1+1) ->Yky6 start lower.
Proof.
intros D start(Transfers&Bank)U P Vectors Clears Results sc els ret packet Rc Enter Body caller Cont Tfin.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tsc;change(clock ret<=clock sc-1)in Tsc.
pose proof(YaE _ _ _ _ Rc)as Tst.
destruct(Bank lower U P)as(((_&_&Later) &Cuts) &_).
destruct(Cuts ltac:(lia))as((Seeds& (Systems&Txs&Rest&_) &_) & (Setters&Auth&_)).
destruct(Later(lower+1+1)ltac:(lia))as(Roots&Debits).
pose proof(Transfers(lower+1)U P)as Sites.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(YMI input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(en&b&bo&arr&pl&rows&n&bs&c&At&Hit&Rb&Pl&Cat&Places&Sponge&CodeBo&State& (e&Indexed) &Cache&Admit&Fee&_).
destruct(YKW input ctxt s0 k sc(lower+1)D U1 P1 Systems Txs Rest Rc ltac:(lia))as(Reserve&_&Links).
pose proof(YjaF _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Indexed)as Indexed2.
pose proof(Links(ex_intro _ e Indexed2))as FeeLinks.
assert(Admit2:YLB start sc(lower+1+1)bs).
{ destruct Admit as(e1&a1&a2&a3&a4&a5&a6&a7&a8&Route1&Rest1);exists e1,a1,a2,a3,a4,a5,a6,a7,a8;exact(conj(YjaE _ _ _(lower+1+1) (lower+1+1+1)ltac:(lia)Route1)Rest1). }
pose proof Places as(_&_&_&_&_&CLow&CBs&_&KeyLo&BsBo).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(YaE _ _ _ _ Hit)as Ten.
destruct(YQD input ctxt s0 k b bo arr pl rows n bs c(lower+1)en D U P Rb Cat At ltac:(lia))as(Seed&Vec&Ntx).
pose proof Seed as(pub&count&txs&rcs&Pub&Count&Fields&S1&S2&S3).
assert(Rcs:Yj b bo 32=Word rcs)by(destruct Fields as(_&_&_&Fd);exact(proj2(proj2(Fd 32 rcs ltac:(cbn;tauto))))).
destruct(YjDv start b bs pl rows n bo arr c rcs Vec Ntx Rcs)as(raw&stb&Praw&Pstb&RawEnd&ArrStb).
pose proof(Vectors bo arr pl rows n bs c raw stb rcs b en Places Rb Cat Praw Pstb Rcs At ltac:(lia))as Entry.
destruct(Qcrh.payment_history input ctxt s0 k(lower+1)sc b en bo arr pl rows n bs c D U1 P1 Rest Rc ltac:(lia)Rb Cat At ltac:(lia)State)as(Hist&Guard).
destruct(YDr input ctxt s0 k(lower+1)en bo arr pl rows n bs c D U P Places At ltac:(lia)State)as((LowPl&_) &_).
pose proof State as(((CatEn&_&Linked&_) &_) &_).
pose proof CatEn as((_&PlLo&PlHi&RowLo&RowHi&_) &_).
 
destruct(YjGv input ctxt s0 k(lower+1)en D U P At ltac:(lia)Hist)as(env&fee&FeeCell&Names&Credit).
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
destruct(YjGw input ctxt s0 k(lower+1)b en sc els ret packet env fee bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs
D U P LowPl CodeBo BsBo CBs Mb Seed Rcs ltac:(lia)ArrStb At Guard Rc3 Sc3 Ready Hit(ex_intro _ e(proj1 Indexed2))Reserve Fee FeeLinks Enter Body ltac:(lia)Be Cf)as(key&tx&log&buf&dir&floor&msg&ptr&fence&first&Facts).
destruct(YjZs input ctxt s0 k(lower+1)(lower+1+1+1)b en sc e bo arr pl rows n bs c raw stb rcs
D U P Sponge CodeBo BsBo CBs Mb Seed Rcs RawEnd ArrStb At Guard Entry Linked Hit Indexed ltac:(lia)Fee FeeLinks)as(tx1&msg1&rd1&rn1&rc1&sd1&sn1&cap1&j1&Ts1&_&_&_&Bound&_&Away&_& ((_&Vr1&_) & (_&Vs1&_) &_)).
destruct(YjZr start en sc pub count M At Hit Pub Count)as(j&Index&Lt).
pose proof Facts as((Msg&_&_&_&_&Sk&Jl&_) &_&_& (Tabs&_&_&_&Warm&_) &_& (_&_&_& (Vr&_) & (Vs&_) &_) & (MsgP& (_&LogBo&BoArr&ArrTx&_) &_&SKO&_)).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in Sk;change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jl.
rewrite Sk in Sk1;injection Sk1 as<-;rewrite Jl in J1;injection J1 as<-.
assert(Ts:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx))by(destruct Tabs as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T&_);exact T).
rewrite Ts in Ts1;injection Ts1 as<-.
assert(Left:YjaT en ret bo arr pl rows n bs msg packet tx).
{ pose proof Facts as((MsgW&Region&Cell&PtrLow&_) &_&_& (TabsLeft&_) &_).
assert(Seeds1:YbY start(lower+1+1))by(intros high H;exact(Seeds high ltac:(lia))).
pose proof(Ynb start lower(lower+1)ltac:(lia)Auth)as Auth1.
pose proof(Y4B start(lower+1)(lower+1+1)ltac:(lia)Sites)as Sites1.
pose proof State as(((_&CacheEn&_) &_) &_).
assert(Hen:Yo en tx).
{ pose proof CacheEn as(h&_&_&Hh&_).
pose proof(YjaM input ctxt s0 k(lower+1)b en sc bo arr pl rows n bs c h D U1 P1 Seeds1(Yjaj start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs)Rest Places Rb Cat At State Hh Hit ltac:(lia))as T.
rewrite Ts in T;injection T as<-;exact Hh. }
assert(Wrapper:reached QG.entry_call start Ybf(set_locals els(dec_clock sc)))by(eapply reached_child;[exact Rc|eapply bound_run;exact Enter]).
destruct(YAW _ _ _(YP _ _(proj1 M)_ _ Wrapper)Body)as(out&Out&Top&_).
injection Out as<-.
destruct PtrLow as[->|Low].
- exact(Yk0V input ctxt s0 k(lower+1)b en bo arr pl rows n bs c tx sc ret els msg packet D U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)Auth1 Sites1 Roots Debits
Places Rb Cat At State Hen Hit Enter MsgW Cell Top Body ltac:(lia)).
- exact(YjaU input ctxt s0 k(lower+1)b en sc ret els msg ptr packet bo arr pl rows n bs c rcs tx D U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)Auth1 Sites1 Roots Debits
Places Rb Cat Seed Rcs At State Hen Hit Enter MsgW Region Cell Low Top Body ltac:(lia)).
}
set(V:=YiH raw rd rc stb sd scap)in*.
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
destruct(YiLv start sc e2 _ bs pl rows n bo arr tx log buf msg fence first _ pl2 rows2 n2 bo2 arr2 buf2 M Route2 Sponge Tabs(proj1(proj1(proj2(proj2 Facts))))Warm Ac)as(world&item&Gaps&_&Live&JGap&_).
pose proof Cache as(hp&world0&item0&Hpc&_&Wc&_&Split).
assert(One:forall w q,YaC sc w q ->w=world0/\Yx q=Yx item0/\forall p i,YZ q p i ->YZ item0 p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Wc as(N1& (_&A1) &_&_&R1).
assert(h2=hp)by(unfold Yo in Hpc,Hh2;rewrite Hpc in Hh2;now injection Hh2);subst h2.
assert(w=world0)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yx q=Yx item0)by(rewrite A1 in A2;now injection A2).
split;[reflexivity|split;[exact Addr|]].
rewrite(Ya8 sc hp hp q item0(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
assert(Low:forall w q,YaC sc w q ->forall p i,YZ q p i ->w2n p+i<=w2n bs \/w2n arr+128<=w2n p)by(intros w q L p i Sg;destruct(Split p i(proj2(proj2(One w q L))p i Sg))as[B|(B&_)];auto).
assert(VClear:forall w q,YaC sc w q ->forall b0 len,V b0 len ->forall p i,YZ q p i ->YV b0 len p i).
{ intros w q L b0 len I p i Sg;destruct(Low w q L p i Sg)as[B|B].
- pose proof(VB b0 len I);unfold YV;lia.
- destruct L as(h&Hh&_&_&_&Wq);refine(Away h w q Hh Wq b0 len p i _ Sg B);right;right;exact I. }
assert(AtItem:forall w q,YaC sc w q ->forall p i,YZ q p i ->YZ item p i).
{ intros w q(h2&Hh2&_&_&_&N2& (_&A2) &_&_&R2);destruct Live as(h&Hh&_&_&_&N1& (_&A1) &_&_&R1).
assert(h2=h)by(unfold Yo in Hh,Hh2;rewrite Hh in Hh2;now injection Hh2);subst h2.
assert(w=world)by(rewrite N1 in N2;now injection N2);subst w.
assert(Addr:Yx q=Yx item)by(rewrite A1 in A2;now injection A2).
rewrite(Ya8 sc h h q item(YaQ _ _ _ R2)(YaQ _ _ _ R1)Addr);auto. }
set(A:=fun(b0:word 64)(len:N)=>V b0 len \/(b0=log/\len=YJ) \/(b0=tx/\len=72)).
assert(Jb:16<=YJ)by(vm_compute;discriminate).
assert(Sp:88<=w2n YG)by(vm_compute;discriminate).
destruct(Clears bo arr pl rows n bs c en sc els ret packet tx msg A Places State At Hit Enter Body ltac:(lia)Ts Msg)as(fence2&first2&Exit&After).
{ intros b0 len[I|[(-> & ->)|(-> & ->)]];[pose proof(VB b0 len I);lia|lia|lia]. }
{ intros w q L b0 len[I|[(-> & ->)|(-> & ->)]]p i Sg;[exact(VClear w q L b0 len I p i Sg)|exact(JGap p i(AtItem w q L p i Sg))|exact(proj1(proj2(Gaps p i(AtItem w q L p i Sg))))]. }
assert(RcsArr:w2n rcs+16*j+24<=w2n arr)by lia.
assert(RcsRaw:w2n rcs+16*j+24<=w2n raw)by lia.
assert(VTx:forall b0 len,V b0 len ->w2n b0+len<=w2n tx)by(intros b0 len I;exact(proj1(proj2(proj2(VB b0 len I))))).
destruct(YjaA input ctxt s0 k lower sc ret els packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j world item fence2 first2
D U P Seeds Systems Txs Rest Setters Auth Sites Roots Debits Rc Enter Body ltac:(lia)Cont Facts Places Admit2 FeeLinks
Bo Be Index Cf FeeKey EnvBo EnvLog EnvTx PlHi RowLo RowHi KeyLo KeyLog1 ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx Live)as(fence1&first1&Packet& (Top&Own) &_).
- intros b0 len[(-> & ->)|[I|(-> & ->)]]p i Sg.
+destruct(Low _ _ Live p i Sg);unfold YV,Yc6;lia.
+exact(VClear _ _ Live b0 len I p i Sg).
+destruct(Low _ _ Live p i Sg);unfold YV;lia.
- exact Exit.
- exact After.
- exact(Results en sc els ret packet key bo arr pl rows n bs c raw rd rn rc stb sd sn scap rcs tx log buf dir floor msg ptr fence first env fee j
Places State At Hit Enter Body ltac:(lia)Facts Index ltac:(lia)RcsArr RcsRaw ArrStb Rc3 Sc3 VTx(fun w q L b0 len I=>proj2(After w q L)b0 len(or_introl I))).
- exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence1,first1;exact(conj Packet(conj Top(conj Own(ex_intro _ en Left)))).
Qed.
Theorem Yky8 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yo6 start ->YLn start ->forall lower,lower<=clock start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yky6 start lower.
Proof.
intros D start Meter Runs lower Bound U P.
destruct(Ycp _ _ _ U P)as(U1&P1).
destruct(proj2 Meter lower U P)as(((_&_&Work) &Facts) &_).
destruct(Facts Bound)as((Seeds& (_&_&Rest&_) &_) &Setters&Auth&_).
destruct(Runs lower Bound U P)as(Txs&Count).
pose proof(Work(lower+1+1+1)ltac:(lia))as(Roots1&Debits1).
assert(Seeds1:YbY start(lower+1+1))by(intros h G;exact(Seeds h ltac:(lia))).
pose proof(Yy1 input ctxt s0 k(lower+1)D U P Seeds)as Systems.
assert(Clears:cache_clear_returns start(lower+1+1)).
{ refine(Yjme input ctxt s0 k(lower+1)D U1 P1 Seeds1 Rest(Yjaj start(lower+1+1)(lower+1+1+1)ltac:(lia)Txs) (Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)_).
intros h G;exact(Work h ltac:(lia)). }
assert(Results:YjaD start(lower+1+1+1+1+1))by exact(Yjmd input ctxt s0 k(lower+1)D(YjZf start(lower+1)Meter)U1 P1 Seeds1 Systems Txs Rest(Yix _ _ Setters)
(Ynb start lower(lower+1)ltac:(lia)Auth)(proj1 Meter _ U1 P1)Roots1 Debits1).
pose proof(YjKQ input ctxt s0 k(lower+1)D U P Seeds(Yjt9 start _(YjtA input ctxt s0 k(lower+1)D U P Seeds)))as Leave.
assert(Vectors:vectors_at_entries start(lower+1+1)).
{ intros bo arr pl rows n bs c raw stable rcs first en Places Rb Cat Raw Stb Rcs At Time.
exact(proj1(proj2(YjK4 input ctxt s0 k(lower+1)first en bo arr pl rows n bs c raw stable rcs D U P Seeds Rest Txs Leave(Yk0Y input ctxt s0 k(lower+1)D U P Count)(writes_from_count input ctxt s0 k(lower+1)D U P Count)Places Rb Cat Raw Stb Rcs At Time))). }
exact(Yky7 input ctxt s0 k lower D Meter U P Vectors Clears Results).
Qed.
End QdOO.
Module QdOP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QcL QG QQ QJ Qaa Qaj Qav Qc8 Qch Qai Qi9 Qam Qpu Qo4 QlE Qis Qit QaM Qcb QuC QyI Qtc QlZ QgV QhT Qek Qel Qke Qoa Qni QDR QCk QEw QyV QAq QEO QCa QCf Q1n Q8f Q3S.
Open Scope N_scope.
Import Qdt Qj6 Qai Qcb Qck QbN QdKB.
Local Opaque inner_limit Ygm evaluate Yh guestAst panSem.evaluate evaluate_decls.
Local Opaque YFp Ytg YhS.
Import QdN2 QdN3 QdN1 QdN4 QdJj QdJX QdMy QaT Qax QcP Qcl Qbi QE2 Q7I Qasc Qaf Qck QbN.
Local Abbreviation wb:=(Yi guestFn_process_withdrawals).
Import QdN5 QdN9 QB8 QdKy Qac QMm Qb1 QcT QQ.
Import QdNJ QdNK QdNL QdNM QdGO QdGC QdFD QVV Qca QgT Qab SiteTracker Qq9 QbOI Qa7 Qao.
Import QjK Qax QcR Qe4 Qim.
Import FrameIterationWork Qba Q3l QX6 QdNN QdNO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yi guestFn_destroy_storage).
Local Abbreviation driver:=(Yi guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgw QdNP QdNQ QdNR QdNS QdOA QdNs Qb4.
Local Abbreviation prologue:=(Yi guestFn_frame_prologue).
Import finite_map.
Import Q82 QaR QdKQ QdKe Qa4 QU QdON Qd74 Qd1h QuM QY Qac.
Import words.
Import QK9 QdOO QdOC QdOD Qd6y.
Definition joint_return(start caller:S):=exists out bs pl rows n bo arr tx log buf msg fence first outer src,Ya caller(strlit "out")out/\
payment_packet start(Yf0 13 caller)bs pl rows n bo arr tx log buf msg fence first/\
w2n tx<=w2n out/\
Y7 caller bs tx msg fence first(fun p k=>p=out/\k=96) /\
Y4o bs tx msg fence first(w2n out+96)outer src caller.
Theorem Yky9:covered_starts(fun _ _ s0 k=>forall caller,reached QG.entry_call(set_clock k s0)Yeu caller ->joint_return(set_clock(k+13)s0)caller).
Proof.
refine(YbT _ _ _(Yov 13 _(Yav _ _ YgS(Yav _ _ YcZ Yfy)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)caller Rc.
unfold start_setup in D;unfold YfC in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yae _ _ _ D)as B.
destruct(YgD(set_clock(k+13)s0)M B(YgE _(proj1 M)Sites))as(U&P).
destruct(Ycp _ _ _ U P)as(U1&P1).
pose proof(YlO 13 _ _ _ _ Rc)as At.
destruct(YkiF(set_clock(k+13)s0)(Yf0 13 caller)M At)as(site&ls&ret&out&Site&E&Run&Eq).
assert(T:0+13<=clock ret)by(pose proof(f_equal(@clock 64 _)Eq)as K;change(clock caller+13=clock ret)in K;lia).
rewrite Eq in At.
destruct(Yky8 input ctxt s0(k+13)D Meter Runs 0(N.le_0_l _)U1 P1 site ls ret out Site E Run At T)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&Packet&Top&Own&en&last&log2&buf2&dir&fence2&first2&stop&_&Low&High&_&_&View&_).
rewrite<-Eq in Packet,Own.
apply(YuU(Yf0 13 caller)caller _ _ _ _ _ _ eq_refl)in Own.
pose proof(YjaW _ _ _ _ _ _ _ _ _ _ _ _ _ _ en ret caller(f_equal(@Yl _)Eq)View)as(_&_&_&Iter&_).
destruct(Ykxp caller _ _ _ _ _ _ _ _ _ _ _ _ _ Iter)as(outer&src&Count&Bounded&X&Owned&Bounds).
exists out,bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,outer,src.
refine(conj _(conj Packet(conj Top(conj Own(conj Count(conj Bounded _)))))).
- change(Ya(Yf0 13 caller)(strlit "out")out);rewrite Eq.
unfold Ya,set_var;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
- exists X;exact(conj(YjaI caller bs tx msg fence2 first2 fence first X(fun p k=>p=out/\k=96)Owned Own)Bounds).
Qed.
End QdOP.
Module QdOQ.
Import QLF Qt4 QzP QLi QR3 QEF QDD QS4 Qgg QdB Qu0 Q00 Qyd QY4 QaA Qar Qaz QOH QT1 Qyp Qe2 Qi0 Qav Qcb QZ QcR QRC QrE QqG QyM Qcc Qam Qag Qao QAX Qn1 QeJ QfG Qn3 QJ Qbu QbY Qjz QvW Qga QP4 QqS QCK Qse QMY Qdz Qb4 Qdt QSR QbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgf QY QT QbY Qa2 Qky QU QtA Qav QbF Qbg QiG QaF Qaj QfG QQ QaK Qdj Qe2 Qwu Qab Qai Qbl Qjz QBZ Qg2 QFP QQM Qeg QJ QaV Qac Qah QR4 QAp Qwh QJh QcN QiL QIG Qn1 QeJ Qic Qcb Qe9 Qaa QaR QM2 QN QG QdL Qae Qbo Qbf Qcu QMI QMG QuN Qod.
Import HostMemory.
Import QUv QWl QaU QdG QUq Qaq Qap.
Import alignment.
Import Q9B QZg QMY Qad QaL Qiz Qak QaG QbG QaD Qse QHN Q0z QSy QZR QtA QgJ QbmU QxN QcyQ Q9A Qclp QXi Qcyt Qclq Qaf QkT QgI QRP QdT Qcyu QcyM Qclw Qcyw QcGV QgE Qej QdF.
Import Qer QmZ Qb5 QbnR Q5F Qcyx Qcyy Q6R QkG Qj3 QcPp QkN Qie QcVG QJq Q5j Qcr QmA Qey QMn QM5 Qct Qcg Qb3 Qa8 Qlz Qm4 QeH Qan.
Import Qn4 QoH.
Import QYw QdW Qas QYl QcyS Qczg Qcyz QczW QcTE Qczb Qcu8 QPE Qcyv Qfn Qdm Qdg QaX Qa4 QXW QaV QTL QYY Q6S QT9 Qnp QfO Qj6 QlA Qbz QaM QRI.
Import ffi.
Import List.
Import QcHQ QcID Qcu Qar Qxy QcHa QaX QdE Qfn Qdm QdG Qac Qb4 Qa4 Qq5 QcHY QcHe QcHf QcHg QcHh QcHj Qey Qj4 QOF QdV Qaq Qas QcHk QcHl QcHm QcHo QcHp QcI4 QbkB QcI5 QcI7 Qbf Qbg QQB QaU Q9h QgI Qbe QcD Qdj QdN Qbu QQ7 Qap Qd5 QaG QaL Qak QY QU Qcc Qag Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam QaqV QaF Qacn QdH QaA5 Qbl Qaj Qaa QaM Qai Qau QbS QaK Qga Q0c QNz Qk1 QmL QbAM QX5 Qak7 Qe2 QdF QZp Qi0 QqG QKd QtK QaEr QaF3 QbY QPW QJ Qao Qn3 QZ Qav Qacm Qbn Qah Qej QoH Qn4 QazO Qfe QCb QcI6 Qe9 QgE Qce QaE Qat QcZ QcI8 QcI9 QZK Quk QcIA QcIB QcIC QcHi QHr QaW Qea QlH QgT Qae.
Import Parameters SourceSemantics.
Import Qcdg Qey Qi8 QcI9 QcI5 Qzu QcHZ QcHf QcHa QcID QcIA QcIB QcE3 QcHh QcI8 QcHT Q0u QcHU Qej Qer QdF QN QZK Qwm QcG3 QG Qcda Qcdb Qcdd Qcdi QlA QbRX QcIE QFg QcHG QQ Qaj QcHF Qav Qai QMs Qdj QT9 Q6S QcoJ Qd4z QPE QYY Qj6 QQO QcPo QRr QCK Qdz Qfo QaNb Qg2 QjM Qj4 Qd5C Qd58 Qd5D Qd5B Qd2d Q9B Qczg Qd2e Qd2I Qd2Z QcIC QcHp QcHQ.
Import Qm5 QRr Qfo QaA QmR Qaz QaL QRh Qcu Qdz Qah QgE Qb4 Qcu8 QPE Qczj QRI QaNb Qbz Qaj QMn.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Import QdC QJq Qcyy Qan Qdz.
Definition YkyA(s:S)msg:=exists bs pl rows n bo arr tx log buf fence first src dst,YpJ s bs pl rows n bo arr tx log buf msg fence first/\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
Ybv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Yj s msg 16=panSem.Word src/\Yj s msg 32=panSem.Word dst/\
(YcL bs src \/YiO s bs tx msg fence first src) /\
(YcL bs dst \/YiO s bs tx msg fence first dst).
Lemma prepared_address_rows(s:S)bs pl rows n bo arr tx log buf msg fence first src dst(owns:word 64->N->Prop):YpJ s bs pl rows n bo arr tx log buf msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Y7 s bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->Yax s ->w2n(YE bs)+59<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yj s msg 16=panSem.Word src ->Yj s msg 32=panSem.Word dst ->
(YcL bs src \/YiO s bs tx msg fence first src) ->
(YcL bs dst \/YiO s bs tx msg fence first dst) ->YkyA s msg.
Proof.
intros Bag Lo Hi R Sub Links KeyTx J From To Src Dst.
pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(Links bs tx Bs Ts)as(Fields&Rows&_).
pose proof(Yvn s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yej s bs tx msg fence first _ owns R Sub)Links KeyTx)as Ix.
exists bs,pl,rows,n,bo,arr,tx,log,buf,fence,first,src,dst;split;[exact Bag|split;[exact Lo|split;[exact Hi|]]].
exact(conj(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Rows)))(conj J(conj From(conj To(conj Src Dst))))).
Qed.
 
Lemma launch_journal(s z x:S)log:Ybt x log ->evaluate(Yq0,z)=(None,x) ->Yy z=Yy s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(J&_)Store Same;destruct(Ybl _ _ _ _ Store)as(_&G).
rewrite<-(f_equal snd Same:globals z=globals s),<-G;exact J.
Qed.
 
Theorem YkyB input ctxt s0 k lower(x p:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YmZ start(lower+1) ->YfQ start(lower+1) ->Yhp start(lower+1) ->lower+1+1<=clock x ->QYY.Y9C start x p msg ->forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->YkyA s msg.
Proof.
intros D start U P Systems Txs Res TimeX Launch s Prep Ts.
destruct(created_launch_links input ctxt s0 k lower x p msg D U P Systems Txs Res TimeX Launch)as(sc&c&child&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&wide&Rsc&TimeP&ToP&Entry&Inc&Open&_&Msgs&_&_&Words&Mc).
pose proof(YjOP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wide Entry Inc)as Orders.
destruct Launch as(s1&z&o&ls&rt&ch&t&w&lw&Rp&Prep1&_&Store&Same&_&_&_&_&_&_&_&_&_&_&_&PX&_).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
destruct Orders as(O1&O2&O3&O4&O5&O6&O7&O8&O9&_).
destruct(YjOO input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s child
D U P O1 O2 O3 O4 O5 O6 O7 O8 O9 Rp Open Prep ltac:(lia))as(((R&_) &_& ((Links&_) &_) &Bag&_) &_&Cells&_).
destruct R as(R&_).
destruct Entry as(_&_&_&_& (_&_&_&ArrTx&_) &_&_&_&Room&_&_&_&_&_&_&_&_&_&_&_&_&KeyArr&_).
pose proof Open as(_&Names&_&_& (_&_& (src&FromCell&SrcQ) &dst&ToCell&DstQ) & (_&_&_&Place) &_).
pose proof(launch_journal s z x log(Names Yce x PX)Store Same)as Jn.
pose proof(YaE _ _ _ _ ToP)as Tsc.
pose proof(Yhsc input ctxt s0 k lower D U P Res)as Sender.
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
- right;exact(YhtW s bs tx msg fence first src wide SrcAl SrcQ R).
- right;exact(YhtW s bs tx msg fence first dst wide DstAl DstQ R).
Qed.
 
Theorem YkyC input ctxt s0 k lower(x p:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->YmZ start(lower+1) ->YfQ start(lower+1) ->Yhp start(lower+1) ->lower+1+1<=clock x ->QYY.Yaou start x p msg ->forall s,evaluate(preparation,p)=(None,s) ->clock x<=clock s ->YkyA s msg.
Proof.
intros D start U P Systems Txs Rest TimeX Launch s Prep Ts.
destruct Launch as(s1&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep1&_&Store&Same&_&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
assert(s1=s)by(pose proof(eq_trans(eq_sym Prep1)Prep)as E;now injection E);subst s1.
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YjXD sc els _ m(YP _ _(proj1 M)_ _ Rc)Mc Enter)as Me.
assert(CE:reached YcP sc Yho e).
{ assert(Shape:exists key sh q,YcP=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
destruct Shape as(key0&sh0&q0&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
assert(m=msg).
{ pose proof(YcSQ _ _ _ _(strlit "msg")_ w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Rc CE))Route)as L.
pose proof(eq_trans(eq_sym(Mw:FLOOKUP(locals w)(strlit "msg")=_))(eq_trans L Me))as E;injection E as E;exact(eq_sym E). }
subst m.
assert(ToP:reached YcP sc Yay p)by exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Route)(Yn _ _ _ _ _ _ WP EP))).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
pose proof(YaE _ _ _ _ ToP)as Tsc.
pose proof(YMI input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as Facts.
destruct(YKW input ctxt s0 k sc lower D U P Systems Txs Rest Rc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YDv start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
pose proof(YRd input ctxt s0 k lower D U P Rest)as Warm.
destruct(YjLM input ctxt s0 k lower sc els w lw o ls rt child t msg D U P Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rc Enter Route Mw WP Men Ro Gen Mo Ent Open
ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP) (fun m0 Hm=>Warm sc m0 Rc ltac:(lia)Hm))as(bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&HeapSc&OpenS&_&_&_&_&Later).
rewrite<-Ep in OpenS,Later.
destruct(ordinary_preparation input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp OpenS Prep ltac:(lia))as(((R&_) &Cache&_) &_&_).
destruct(@Qd5m.ordinary_preparation_journal(fun i c=>c=Yj p msg i)input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child
D U P Rp OpenS(fun i _=>eq_refl)Prep ltac:(lia))as((LinksS&Owner) &Cold&Kept).
pose proof OpenS as((_&_&Sponge&PlBs&_&KeyArr&ArrBuf&BufTx&Geo&BsKey&_&Room&Stop&StopHi) &_&Names&_& ((Rq&_) &_) & (_&_& (src&FromCell&SrcQ) &_) &_& ((ptr&_&PtrBs&_&ToCell) &_) &_).
pose proof(launch_journal s z x log(Names Yce x PX)Store Same)as Jn.
pose proof Rq as(hq&_&_&_&_&_&_&BsTx&TxF&FMsg&_).
pose proof(Yhsc input ctxt s0 k lower D U P Rest)as Sender.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(FromSc:Yj sc msg 16=panSem.Word src).
{ destruct Later as((hp&top&Hp&_&_&_&Low) &_).
pose proof(YlQ _ _ _ Hp HeapSc)as E;subst hp.
unfold Yj in FromCell|-*;rewrite<-Low;[exact FromCell| |];rewrite Yq by lia;lia. }
pose proof(proj1(Sender sc Rc ltac:(lia))msg src Mc FromSc)as SrcAl.
pose proof Geo as(BL&LB&BA&AT&_).
assert(Js:Ybt s log).
{ destruct(Ybl _ _ _ _ Store)as(_&G).
unfold Ybt;rewrite<-(f_equal snd Same:globals z=globals s),<-G;exact(Names Yce x PX). }
assert(Base:sourceBase<=w2n bs)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
pose proof(YjKm s bs pl rows n bo arr tx log buf msg fence first _ R ltac:(intros b len O;left;left;left;exact O)Base BsKey ltac:(lia)Js Cold Owner Cache)as Bag.
refine(prepared_address_rows s bs pl rows n bo arr tx log buf msg fence first src ptr _ Bag BL ltac:(lia)R _ LinksS ltac:(lia)_ _ _ _ _).
- intros b len O;left;left;left;exact O.
- exact Jn.
- rewrite(Kept 16 ltac:(cbn;auto));exact FromCell.
- rewrite(Kept 32 ltac:(cbn;auto));exact ToCell.
- right;exact(YhtW s bs tx msg fence first src _ SrcAl SrcQ R).
- left;left;lia.
Qed.
End QdOQ.
