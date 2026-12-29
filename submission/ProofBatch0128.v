From Candidate Require Import ProofBatch0040 ProofBatch0127 ProofBatch0126 ProofBatch0054 ProofBatch0067 ProofBatch0094 ProofBatch0086 ProofBatch0000 ProofBatch0080 ProofBatch0007 ProofBatch0035 ProofBatch0057 ProofBatch0025 ProofBatch0059 ProofBatch0085 ProofBatch0090 ProofBatch0093 ProofBatch0100 ProofBatch0089 ProofBatch0055 ProofBatch0002 ProofBatch0047 ProofBatch0011 ProofBatch0077 ProofBatch0095 ProofBatch0073 ProofBatch0072 ProofBatch0120 ProofBatch0005 ProofBatch0045 ProofBatch0024 ProofBatch0006 ProofBatch0071 ProofBatch0078 ProofBatch0056 ProofBatch0021 ProofBatch0125 ProofBatch0023 ProofBatch0014 ProofBatch0004 ProofBatch0046 ProofBatch0096 ProofBatch0010 ProofBatch0121 ProofBatch0081 ProofBatch0003 ProofBatch0051 ProofBatch0068 ProofBatch0012 ProofBatch0037 ProofBatch0038 ProofBatch0064 ProofBatch0058 ProofBatch0083 ProofBatch0065 ProofBatch0034 ProofBatch0001 ProofBatch0032 ProofBatch0039 ProofBatch0052 ProofBatch0013 ProofBatch0063 ProofBatch0102 ProofBatch0019 ProofBatch0060 ProofBatch0082 ProofBatch0124 ProofBatch0076 ProofBatch0066 ProofBatch0091 ProofBatch0122 ProofBatch0098 ProofBatch0084 ProofBatch0101 ProofBatch0062 ProofBatch0092 ProofBatch0049 ProofBatch0114 ProofBatch0026 ProofBatch0097 ProofBatch0044 ProofBatch0111 ProofBatch0104 ProofBatch0029 ProofBatch0036 ProofBatch0053 ProofBatch0028 ProofBatch0018 ProofBatch0041 ProofBatch0009 ProofBatch0070 ProofBatch0069 ProofBatch0020 ProofBatch0022 ProofBatch0088 ProofBatch0074 ProofBatch0099 ProofBatch0087 ProofBatch0103 ProofBatch0119 ProofBatch0108 ProofBatch0123 ProofBatch0075 ProofBatch0109.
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
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module QcW0.
Import QaQ QcUy Qdr QQ2 QaA QcTe QEo.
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
Import Q1S QDI QT QrP Qap QaC QaU QQ Qcg Qao QJ QcVz QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiWJ {F}(h t x z:state 64 F)ev rec site args body ls rt r v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address low inner:
let Rows:=fun st=>Ybw st bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner in
let Place:=fun st=>Yoh st ws next kb bs pl rows n bo arr tx log builder msg fence first in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped h ->YH ev ->Ya3 z ev rec ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Rows z ->Place z ->Rows t/\Place t/\Qdr.account_snapshot z t bs tx.
Proof.
intros Rows Place B L M Fr St Run Good At Here En Body R P.
refine(YiWI(fun st=>Rows st/\Place st/\Qdr.account_snapshot z st bs tx)h t x z ev rec site args body ls rt r v
_ _ M Fr St Run Good At Here En Body(conj R(conj P(Yjj z bs tx)))).
- intros a b Eq(A&C&Snap);split.
+exact(YcN a b bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Eq A).
+split;[|exact(YdZ z a b bs tx Eq Snap)].
exact(Yrd a b ws next kb bs pl rows n bo arr tx log builder msg fence first Eq C).
- intros stmt a b o Check Map Frame Stack E Flow(A&C&Snap);split.
+exact(Yfg9 stmt a b ev rec 5 o bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner Check Map Frame Stack E Flow B L A).
+split.
2:{ pose proof A as(_& (_&_&_&_&_&RM&_) &_).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
refine(Yci z a b bs tx Snap
(Y5o a b bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D Byte _)).
intros p _ End _ _;exact(proj2(proj2(Ys5 stmt a b ev rec 5 o Check Map Frame Stack E Flow))p End). }
exact(YgM6 ws next kb bs pl rows n bo arr tx log builder msg fence first stmt a b ev rec 5 o Check Map Frame Stack E Flow C).
Qed.
End QcW0.

Module QcW1.
Import QaQ QcUy Qdr QQ2 QaA QcTe QEo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qjg QhF Qw3 QbgZ Qbgc QDI QbMu Qtz QbN3 QbN1 QhE Qb8 QT QrP Qap QaC QQ Qa8 Qac QN Qaq Qaz Qby Qad Qb6 QiD QbgP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma YiWK {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb prior kbuf address lo items:
mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeT c fl ev a b ->Ybg c ev msg ->Yaj bs tx ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n ws ->Ycd c ws bs ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Qdr.account_snapshot c t bs tx/\Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\
YbF t ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ycd t ws bs/\(Yga c tx ->Yga t tx) /\
Yb6 c t bs tx msg fence first/\
(forall addr,Ygw c bs addr ->Ygw t bs addr) /\
forall h,Yo c h ->exists top,Yo t top/\w2n h<=w2n top.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run.
destruct(YgnV c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb
M Fr Ev Sk Car Links Order Prefix Run)
as((e&u&hp&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&E) &Records&_&_&Read&Post).
pose proof(YEa c e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
(proj1 Order)Gap After G D B W Rows)as Re.
split.
{ pose proof Re as(_& (_&_&_&_&_&Te&_) &_).
pose proof Rows as(_& (_&_&_&_&_&Tc&_) &_).
refine(YdZ c u t bs tx E _).
refine(Yci c e u bs tx _ _).
- refine(Y5o c e bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)Tc(fun _ _ R=>R)D B _).
intros p _ _ _ Safe;apply W;specialize(Safe(proj1 Order)Gap);lia.
- refine(YiTg e u bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 160 52 56 4)_ rv Te(or_intror(or_introl eq_refl))Slot Me T _).
left;exists(YE bs),(n2w 1);auto. }
split.
{ exact(YcN u t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E
(YfyN e u bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp(YE bs) (n2w 1)rv
Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
pose proof Re as(_& (_&_&_&_&_&Tables&_) &_).
destruct(YfyJ e u bs tx msg fence first b hp _ _ rv
(YS bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Me Tables
(or_intror Slot)Tr H(or_intror Q)T K V Body)as(_&Keep&_&top&Ptr&Grow).
refine(conj Post(conj _(conj(proj2 Records)(conj _(conj Read _))))).
- refine(Yhb c t ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place _).
intros x L U;change(memory(Yl t)x=memory c x);rewrite E;change(memory u x=memory c x).
rewrite(Keep(n2w 88)(w2n bs+80-88)x ltac:(left;left;do 5 right;auto)
ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia)).
apply W;left;destruct Order;lia.
- pose proof Rows as(_& (_&_&_&_&_&Base&_) &_).
refine(YeL c e t bs tx msg fence first
(YKs c e kb bs pl rows n bo arr tx log builder msg fence first Base K88 Fit Order G D B(fun ptr _ _ Safe=>W ptr Safe))_).
refine(YeL e u t bs tx msg fence first _(Ya1 u t bs tx msg fence first E)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid e bs tx msg fence first base X Tables RX)as Joined.
apply(Yd0 u bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(YfyJ e u bs tx msg fence first b hp _ _ rv Ow
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)Me Joined
(or_intror Slot)Tr H(or_intror Q)T K V Body)).
- intros h Hp;unfold Yo in H,Hp;rewrite G,Hp in H;injection H as<-.
exists top;split;[change(Yo(Yl t)top);now rewrite E|exact Grow].
Qed.
End QcW1.

Module QcW2.
Import QaQ QcUy Qdr QQ2 QaA QcTe QEo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QGb QIF QbMy Qw3 Q1S QbgZ Qbgc QbHi QbHj QDI QbMu QbHk Qtz QT Qun Qvz QrP Qap Qh3 QaC QaU Qoo Qkb QcJt QdH QQ Qa8 Qbc Qe8 Qab QdW Qao QJ QcW1 QN Qa2 Qaz Qby Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Definition YiWL {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr(base:word 64):=
Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\
Yoh x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Yga x tx/\Ygw x bs addr/\exists hp,Yo x hp/\w2n base<=w2n hp.

Theorem YiWM {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base:
let P:=fun u=>YiWL u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->
YhzH f=true ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
qbb h ev rec x ->P x ->
f<>strlit "get_storage" ->P z/\Qdr.account_snapshot x z bs tx.
Proof.
intros P Floor Low Before Gap After M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank(Rows& (Place&Prefix) &Marks&Read&top&Ptr0&Le)Get.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Yac _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x ->
(YdH x z(w2n kb)32 \/YdH x z(w2n(YE bs))52) ->P z/\Qdr.account_snapshot x z bs tx).
{ intros G W.
destruct(YgnY x z bs pl rows n bo arr tx log builder msg fence first ws cache kb
K88 KB Order Prefix G D B(or_intror W))as(Keep&_&_&Key&Post).
split.
2:{ refine(Y5o x z bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ R=>R)D B _).
intros p Min _ _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe Lo Gap);lia. }
refine(conj _(conj(conj _ Post)(conj(proj2 Keep Marks)(conj(Key addr Read)_)))).
- destruct W as[Early|Block].
+exact(YfyD x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb
K88 ltac:(lia)Before After G D B Early Rows).
+exact(YEa x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Lo Gap After G D B Block Rows).
- apply(Yhb x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];lia.
- exists top;split;[unfold Yo;now rewrite G|exact Le]. }
unfold YhzH in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(YwS guestFn_op_sload h x z site args body ls rt r kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeH f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C Sx
ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YwC)as ->.
pose proof(YZp h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiI h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
destruct(YiWK c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb prior kbuf address lo items
Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yit x c fl ev a' b' eq_refl Car)L Order
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)
Low(proj1(Yrd x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl(conj Place Prefix)))
K88 KB Before Gap After
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)Body)
as(Snap&Rz&Post&Pl&LinksZ&_&Key&Grow).
split.
2:{ exact(Yci x c z bs tx
(YdZ x x c bs tx eq_refl(Yjj x bs tx))Snap). }
destruct(Grow top Ptr0)as(stop&PtrZ&Ge).
refine(conj Rz(conj(conj Pl Post)(conj(LinksZ(proj2(Ygy x c tx msg eq_refl)Marks))(conj(Key addr(YhQ x c bs addr eq_refl Read))_)))).
exists stop;exact(conj PtrZ(N.le_trans _ _ _ Le Ge)).
+contradiction Get;reflexivity.
Qed.
End QcW2.

Module QcW3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QZ6 QIF Qw3 QDI QY QrP QZ QaC QcW2 QiH Qb4z QN Qaq QdB Qad QeP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma YiWN {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base:
let P:=fun u=>YiWL u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall k,List.In k YlS ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
memaddrs z=memaddrs x ->be z=be x ->
(forall a,w2n a+8<=scratchStart ->memory z a=memory x a) ->P x ->P z.
Proof.
intros P Before After Keys Ws Counters Dom Byte LowW(Rx& (Place&Cx) &Marks&Read&start&Init&Le).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Hp&A&Lim&BT&TF&FM&MF&FH&_).
assert(Ptr:forall hp,Yo x hp ->Yo z hp)by(intros p H;unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(Rz:Ybw z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items).
{ refine(Yww x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ Counters Before After).
constructor;[exact Hp|exact(Ptr _ Hp)|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros q End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
change(w2n top<=scratchStart)in Lim.
refine(conj Rz(conj(conj _(YxQ ws cache kb bs pl rows n bo arr tx log builder msg fence first x z Keys Ws Dom Byte LowW Cx))
(conj _(conj _(ex_intro _ start(conj(Ptr start Init)Le)))))).
- apply(Yhb x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Cx Place).
intros;apply LowW;lia.
- refine(proj2(YgOU x z bs pl rows n bo arr tx log builder msg fence first top RM RMz Hp Dom Byte _)Marks).
intros;apply LowW;lia.
- destruct Read as(hp&q&H&Slot&Row&Size&Pos).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists top,q;refine(conj(Ptr top Hp)(conj _(conj _(conj Size Pos)))).
+split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite LowW;[exact(proj2 Slot)|]].
rewrite Yq by(pose proof(w2n_lt top);lia);lia.
+apply(Yep x z top q Row Dom Byte).
intros b len a Seg Point;apply LowW;pose proof(YiI x top q b len Row Seg).
unfold YB in Point;lia.
Qed.
End QcW3.

Module QcW4.
Import QaQ QcUy Qdr QQ2 QaA QcTe QEo.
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
Import QiV Q1S QbHo QT Qa3 QrP Qap QbNG QaC QaU Qkb Qsu QcJt QdH QQ Qa8 Qe8 Qab QdW Qao QJ Qfy QcW0 QcW2 QcW3 QpL Qb4z QN Qa2 QEo Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y2M=true.
Proof. vm_compute;reflexivity. Qed.

Definition YiWO {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:=
Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\
exists next,Yoh x ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg next/\YpA base cache next.

Theorem YiWP {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base:
let P:=fun x=>YiWL x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>YiWO x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ytb bs tx msg cache ->P h ->
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
(forall x z site args body ls rt v,
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
qbb h ev rec x ->P x ->Post z/\Qdr.account_snapshot x z bs tx) ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->Post t/\Qdr.account_snapshot h t bs tx.
Proof.
intros P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
set(Snap:=fun x=>Qdr.account_snapshot h x bs tx).
assert(Advance:forall x y:state 64 F,P x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(Rows&_)Prior Dom Byte W.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
refine(Yci h x y bs tx Prior
(Y5o x y bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
set(I:=fun x=>P x/\Snap x \/Post t/\Snap t).
assert(End:I t).
2:{ destruct End as[((R&Pl&_) &Finish)|Result];[|exact Result].
split;[|exact Finish].
split;[exact R|exists cache;split;[exact Pl|split;[exact Loc|]]].
intros ptr len _ _ _ Sep;exact Sep. }
refine(proj2(YhzM I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(conj Init(Yjj h bs tx)))Q Run Good)).
- intros x z E D B[(Prior&Path)|Result];[left|now right].
split.
2:{ refine(Advance x z Prior Path D B _);intros;now rewrite(f_equal fst E:memory z=memory x). }
refine(YiWN x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YVm _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[(Prior&Path)|Result];[left|now right].
destruct(YDi _ h x ev rec M Fr site f args Stack Here x body ls rt r z At
(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[|exact(Advance x z Prior Path Dom Byte LowW)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YiWN x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base
Before After _ _ _ Dom Byte LowW Prior).
+intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_ws f(YA3 f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YA3 f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[(Prior&Path)|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YBZ h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
destruct(Get x z site args body ls rt v At Here En Body Bank Prior)as((Rz&next&Pl&LocZ&Step) &ReadSnap).
destruct(YiWJ h t x z ev rec site args body ls rt o v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address lo items
Before After M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body Rz Pl)as(Rt&Pt&ExitSnap).
split;[|exact(Yci h x t bs tx Path(Yci x z t bs tx ReadSnap ExitSnap))].
split;[exact Rt|exists next;exact(conj Pt(conj LocZ Step))]. }
left;destruct(YiWM h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r
ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data&Step).
exact(conj Data(Yci h x z bs tx Path Step)).
Qed.
End QcW4.

Module QcW5.
Import QaQ QcUy Qdr QQ2 QaA QcTe QEo.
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
Import Qir QZ6 Qjg Qw3 Q1S QbMS QT Qah QrP QaJ Qap QaC QaU QQ Qbm Qcg QJ Qac Qfy QcW4 QpL QN QdB.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem YiWQ(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:
let Post:=fun x=>YiWO x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
eval s Yaq=Some(ValWord(n2w 84)) ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YbF s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall h y r,reached YA s(Yh guestFn_op_sload)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sload,h)=(r,y) ->Yaf r ->
(Post y/\Qdr.account_snapshot h y bs tx) /\Ya3 y ev rec) ->
evaluate(YA,s)=(None,t) ->Post t/\Qdr.account_snapshot s t bs tx.
Proof.
intros Post Fetch Ms Fr Gap Low Before After Prefix Handler Run.
set(End:=exists next,Yoh t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg next/\YpA base cache next).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name YlS ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->End/\Qdr.account_snapshot s t bs tx).
assert(KeepQ:forall x y,YSY x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H.
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\Q t/\Ya3 t ev rec).
2:{ destruct Result as(Rt&Qt&_);destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(En&Snap);exact(conj(conj Rt En)Snap). }
refine(Y7P Q KeepQ YA s s t ev rec 84 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9) (reached_root _ _)Fetch Ms Fr Gap Low Before After _ Run).
intros h y r Body Eq Eval Good.
destruct(Handler h y r Body Eq Eval Good)as(((Ry&next& (Py&Cy) &Gaps&Step) &Snap) &Sy).
split;[exact Ry|split;[|exact Sy]].
intros Dm Byte Keys Words.
split.
2:{ pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(Yci s h t bs tx(YdZ s s h bs tx Eq(Yjj s bs tx))_).
refine(Yci h y t bs tx Snap
(Y5o y t bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dm Byte _)).
intros p _ Last _ _;exact(Words p Last). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yap _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
exists next;split;[split|exact(conj Gaps Step)].
- apply(Yhb y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
- exact(YxQ ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QcW5.

Module QcW6.
Import QaQ QcUz Qdr QQ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgG QbN6 QGb Qjg QhF QbZ3 Qw3 QbgZ QbMu QbEi Qtz QbEg QT QBn QU Qbf QdI FirstDirectRows Qvz QrP Qh3 QaC QQ Qa8 Qbc Qac QcKl QcKm QN Qaq Qa2 Qaz Qby QFg Qb9g Qad Qay.
Import Qb6 QiD QbgP.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.

Theorem storage_read_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb prior kbuf address floor items:
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw c bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items ->88<=w2n ws ->Ycd c ws bs ->
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
Yga c tx ->
YbF c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygw c bs addr ->evaluate(Yfv,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfv c YBh mid/\
evaluate(YBh,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ya mid(strlit "addr")addr/\Ygw mid bs addr/\
YbF mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
Ycd mid ws bs/\
Ybw mid bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items/\
Qdr.account_snapshot c mid bs tx/\Yb6 c mid bs tx msg fence first/\
forall hp,Yo c hp ->exists top,Yo mid top/\w2n hp<=w2n top.
Proof.
intros Low Room Gap After Rows WS Place M Addr Sk Order Links Cache Key Run.
pose proof Rows as(_& (_&_&_&_&_&Rc0&_) &_).
pose proof(proj1 M)as C.
cbn[Yfv Yh guestFn_get_storage body]in Run.
destruct(Ywr Yfv c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YDP)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YEU c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjp c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbC _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(YhH c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHm c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YhH z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YgnP c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhQ c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
split;[exact(YgnR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
Rx(YhQ z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgV7 c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)
G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y2t c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(Yi2N x1 mid bs tx msg fence first
(YS bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx
(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaS _ _ _)Mark)
as(_&Hold&Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder
(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:YdH c x1(w2n(YE bs))52)by exact U1.
split.
+refine(Yhb c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
*apply Buf;left;destruct Order;lia.
+split.
*exact(Yi2O x1 mid bs pl rows n bo arr tx log builder msg fence first prior kbuf address floor items
Mx After Order(proj1 Lx)
(YEa c x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items
(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaS _ _ _)Mark).
*split.
1:{ refine(Yci c x1 mid bs tx _
(YiTi x1 mid bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 24 52 56 32) "k" (YE bs)
Rx ltac:(cbn;auto 8)Mx(YaS _ _ _)Mark)).
refine(Y5o c x1 bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)Rc0(fun _ _ W=>W)D1 B1 _).
intros p _ _ _ Safe;apply Buf;specialize(Safe(proj1 Order)Gap);lia. }
split.
2:{ intros hp Hp.
destruct(proj1 Cache)as(h&H&A&Lim&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Hx:Yo x1 hp)by(unfold Yo;change(globals x1)with(globals z1);rewrite G1;exact Hp).
destruct(Yf8L(YdX 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mx Hx A Lim Mark Logic.I)as(top&Ptr&_&Grow&_).
exists top;exact(conj Ptr Grow). }
refine(YeL c x1 mid bs tx msg fence first
(YKs c x1 kb bs pl rows n bo arr tx log builder msg fence first Rc0 Low Room Order G1 D1 B1
(fun a _ _ W=>U1 a W))_).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid x1 bs tx msg fence first base X Rx RX)as Joined.
apply(Yd0 mid bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Yi2N x1 mid bs tx msg fence first Ow
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity)Mx Joined
(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) (proj1 Lx)Order(YaS _ _ _)Mark)).
Qed.
End QcW6.

Module QcW7.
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
Import QcL Qas QbA QdA Qaq Qb2 Qah Qarm Qad Qae QU QZ QaH QY QQ QN QT QeT Qgb Qa5 Qfj QhZ Qg0 Qdz QJC Qcj Qb9.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Theorem YiWR {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:
YYq s hp tab size stride a ->YcTe owns tab stride a ->
(forall b n,owns b n ->w2n b+n<=w2n hp) ->
(forall cell,Ycy key size cell ->exists b n,owns b n/\YB b n cell) ->
w2n key+size<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->sourceBase<=w2n tab ->
Yky size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YYq t stop tab size stride new/\YcTe owns tab stride new.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay&Head&Empty)|(p&q&Ready&Range&Twice)].
- pose proof(YbWh s t tab(n2w 1)size stride(array_keys a) (array_nodes a) (array_order a) (n2w 0) (YcZ a) (Word value)ret M T V
Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G&Ready).
exists hp,a;split;[unfold Yo;rewrite G;exact H|].
split;[exact A|split;[lia|split;[|exact Sep]]].
refine(conj Min(conj Ak(conj An(conj Ao(conj End _))))).
right;exists(n2w 1),(n2w 2);split.
+apply YbcU;[unfold YcZ;lia|exact Ready].
+change(0<2<=2*array_half a/\2=2*1);lia.
- assert(L:YGN s hp tab size stride(YvH owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
assert(Post:exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YGN t stop tab size stride(YvH owns tab stride)).
{ eapply Yblb;[exact L| |exact H|exact A|exact High|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+intros ks ns os cap ns' os' Gap Nodes Order b len Hb.
destruct(Gap b len Hb)as(Header&_);pose proof(Bounds b len Hb)as Bound.
split;[exact Header|split;[left;exact Bound|split;left;lia]].
+intros ks ns os cap pos next Fresh Gap.
pose proof Fresh as(((_&_&_&_&Small&_) &_) &_).
apply Yblh;[unfold Yky in Width;lia|exact Small|exact Fit| |].
*intros cell Kind;destruct(Query cell Kind)as(b&len&Hb& [_ Last]);specialize(Bounds b len Hb);lia.
*intros cell Kind;destruct(Query cell Kind)as(b&len&Hb&Own).
destruct(Gap b len Hb)as(A1&B&C&D);unfold Yblf.
pose proof(contained_outside _ _ _ _ _ Own A1);pose proof(contained_outside _ _ _ _ _ Own B);
pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
}
destruct Post as(stop&P&Al&Span&R).
destruct(YcTf _ _ _ _ _ _ R)as(new&Contents&S).
exists stop,new;exact(conj P(conj Al(conj Span(conj Contents S)))).
Qed.
End QcW7.

Module QcW8.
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
Import QcL Qas QbA QdA Qaq Qb2 Qah Qarm Qad Qae QU QZ QaH QY QQ QN QT Qaxp QcW7 Qb9 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YiWS(hp:word 64)item next:=
forall b len,w2n b+len<=w2n hp ->
(forall c k,YZ item c k ->YU b len c k) ->
forall c k,YZ next c k ->YU b len c k.

Lemma YiWT hp item:YiWS hp item item.
Proof. intros b len _ D;exact D. Qed.

Lemma YiWU(hp h:word 64)item next:
w2n hp<=w2n h ->YiWS h item next ->YiWS hp item next.
Proof. intros G Step b len L;exact(Step b len ltac:(lia)). Qed.

 
Theorem YiWV {F}(s t:state 64 F)hp ws item owns key value ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
sourceBase<=w2n ws ->YbU s hp ws item ->Yav owns item ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
Yb5 32(YeOQ ws owns)key ->
Ya s(strlit "t")(Yx item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop arrays,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YbU t stop ws(YdA item arrays) /\Yav owns(YdA item arrays) /\
YiWS hp item(YdA item arrays) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low Cache Away Bounds Query T K V Run.
destruct(YeOR s t hp ws item owns key value ret M H A Limit Low Cache Away Bounds Query T K V Run)
as(stop&arrays&Ptr&Al&Span&Next&Clear&Keep).
exists stop,arrays;refine(conj Ptr(conj Al(conj Span(conj Next(conj Clear(conj _ Keep)))))).
destruct Cache as(_&_&Width&Older&Ready).
destruct Query as(Fit&Cover).
set(regions:=YeOQ ws owns).
assert(Header:YZ item(Yx item)88)by(left;auto).
pose proof(proj2(Yda s hp item _ _ Ready Header))as Room.
assert(Apart:Yav regions item).
{ intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Yda s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
intros b n Before Gap.
set(X:=fun(c:word 64)k=>regions c k \/ (c=b/\k=n)).
assert(Sep:Yav X item).
{ intros c k d j[R|(-> & ->)];[exact(Apart c k d j R)|exact(Gap d j)]. }
destruct Ready as(Base&Key&Wide&Contents).
destruct(YiWR s t hp(Yx item)(Yau item)(table_stride item)(table_lanes item)
(table_arrays_at item)X key value ret Contents(proj1(Yfg X item)Sep)
ltac:(intros c k[R|(-> & ->)];[exact(proj2(proj2(RegionBounds c k R)))|exact Before])
ltac:(intros a W;rewrite Width in W;destruct(Cover a W)as(c&k&R&Cell);exists c,k;exact(conj(or_introl R)Cell))
ltac:(now rewrite Width)H A Limit Base Key eq_refl M T K V Run)
as(top&other&_&_&_&New&S).
assert(R:YaB t top(YdA item other))by exact(conj Base(conj Key(conj Wide New))).
destruct Next as(_&_&_&_&Actual).
pose proof(Ya7 t stop top(YdA item arrays)(YdA item other)
(YaQ _ _ _ Actual)(YaQ _ _ _ R)eq_refl)as E.
rewrite E;intros c k;exact(proj2(Yfg X(YdA item other))S b n c k(or_intror(conj eq_refl eq_refl))).
Qed.
End QcW8.

Module QcW9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.

Import Classical.

Import alignment.
Import Qbg QaB Qm6 QY QT QU Qci Qhw FirstDirectRows QAA QQ QdA QFE QaNL QbEY Qao QJ Qag Qan8 QN Qaq Qas Qa2 Qad Qa5 Qav Qaxl Qaxp Qae QcL.
Import QbSj QcW8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Definition YiWW {F}(t:state 64 F)(hp ws:word 64)item:=
exists stop next,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\
YbU t stop ws next/\YiWS hp item next.

Lemma YiWX {F}(x y:state 64 F)hp ws item:
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
YiWW x hp ws item ->YiWW y hp ws item.
Proof.
intros E D B(stop&it&P&S&C&Step).
pose proof(f_equal snd E)as Gg;cbn in Gg.
exists stop,it;split;[unfold Yo in*;rewrite Gg;exact P|].
exact(conj S(conj(cache_transfer x y stop ws it E D B C)Step)).
Qed.

Theorem YiWY {F}(e t:state 64 F)root hp fp sp ws item owns v:
mapped e ->Ya e(strlit "root")root ->YbU e hp ws item ->YaL e hp fp sp ->YbI hp fp sp ->
w2n hp<=w2n Yz ->sourceBase<=w2n ws ->Yav owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
Yb5 32(YeOQ ws owns)root ->
evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
YiWW t hp ws item.
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdNO _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yx item))e)in*.
destruct(Ydt2 _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yy n1=Yy e)by(unfold n1,Yy;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
assert(Base:YiWW e hp ws item).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|apply YiWT]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(Yf5(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;apply(YiWX e);[unfold Yy in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(Ydt2 _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(Ydh n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaL e2 hp fp sp)by(unfold YaL in*;rewrite Ge2;exact P).
assert(Cache2:YbU e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeOC e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
destruct(YfaA e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' &Pstop' &Al&_).
assert(Es:stop'=stop)by(unfold Yo in*;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(YQ _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaD _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(Ydh n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot&Eb3&Eot&Hot);subst b3.
destruct(Ydh n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok&_&Eok&Hok).
destruct(Ydh n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yx item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as<-;injection Eok as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:YbU e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yo e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop)
by(intros b len Ob;destruct(Bound b len Ob)as(X1&X2&X3);repeat split;lia).
destruct(YiWV e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)
as(stop3&arrays&P3' &Al3&Span3&CacheZ&_&Step&_).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(Yf5(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YQ _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
apply(YiWX z3);[unfold Yy in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(YdA item arrays);split;[exact P3'|split;[lia|exact(conj CacheZ(YiWU hp stop item _(proj1 Span)Step))]].
Qed.
End QcW9.

Module QcWA.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QbMN QbSl QbSp QbSU QbSo QbSk QbSn Qah QRe Qau QaJ Qaj Qai Qcz Q2b Qcd Qac Qan8 Qcq Qaa QG Qaxr QcJk QbA QU Qan Qcb QQ Qab QbSi QaWt QJ QN Qas Qaqe QbSg QbHX Qad Qav Qae QcL QbSj Qb2 QdA Qaxp Qaq QcKa QcW9 QcW8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiWZ {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
Yb4 s Yc8 Yc7 YG ->
Y3B s ws lo hi ->w2n YG<=w2n ws ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->
88<=w2n empty ->w2n empty+32<=w2n ws ->
reached YxR s YvM e ->
Y8 e ->(exists h,Yo e h/\w2n hp<=w2n h/\YbU e h ws item) ->
evaluate(YvM,e)=(Some(panSem.Return v),t) ->
YiWW t hp ws item.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into
(h&f&p&Ar&Ord) (h' &P&Span&C)Run.
unfold Yo in P;rewrite(proj1 Ar)in P;injection P as<-.
pose proof(YgI3 s hp ws nib lo hi M(proj1 A)
(proj1(proj2 O))Layout Forest Floor Nib Room)as Leaf.
destruct(YgI8 s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)
Default Hash Leaf Lo Hi EL EH Into)as(root&R&L&U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
set(X:=fun(b:word 64)len=>b=n2w 88/\len=w2n ws+40-88).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yav X item).
{ intros b len c k(-> & ->)Sg;left;pose proof(proj1(Yda e h item c k Ready Sg)).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len(-> & ->).
pose proof(proj2(Yda e h item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Query:Yb5 32(YeOQ ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;split;reflexivity|].
unfold YB;rewrite(Yns root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
destruct(YiWY e t root h f p ws item X v(path_mapped _ _ _ _ M Into)R C Ar Ord
(proj1(proj2 Ord))Low Apart Valid Query Run)as(top&next&Ptr&Grow&Cache&Step).
exists top,next;split;[exact Ptr|split;[lia|exact(conj Cache(YiWU hp h item next Span Step))]].
Qed.

Theorem YiWa input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys YxR s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->YbU s hp ws item ->
YaL s hp fp sp ->YbI hp fp sp ->
Yb4 s Yc8 Yc7 YG ->
Y3B s ws lo hi ->
FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->
FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->
FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->
88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->
evaluate(YxR,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\YbU t top ws next/\YiWS hp item next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgGc s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yo x hp)by(change(Yo(Yl x)hp);rewrite Frame;exact(proj1 A)).
destruct(YhyP input ctxt s0 k sys x z lower hp hp ws item v D Sys
(Yn _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(YwB s x hp ws item Frame WC)Get
(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yo(Yl t)h);rewrite Done;exact Hz|exact(conj(YwB z t h ws item Done Cz)(YiWT hp item))].
- assert(Ae:Y8 e).
{ refine(YkR Yfh6 start e YvM lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M(Yae _ _ _ D)U P _(Yn _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Y8y _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Yda s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yo e h)by(change(Yo(Yl e)h);rewrite Entry;exact Hz).
destruct(YiWZ s e y hp fp sp lo hi ws nib empty code_hash item out Ms A O Layout Forest(proj1 Work)
Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(YwB z e h ws item Entry Cz))))
Call)as(top&next&Hy&Grow&Cy&Away).
assert(Hu:Yo u top)by(change(Yo(Yl u)top);rewrite Next;exact Hy).
destruct(Yi1r input ctxt s0 k sys u last lower top ws next ret D Sys(Yn _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(YwB y u top ws next Next Cy)Body
(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yo(Yl t)fin);rewrite Exit;exact Hf|exact(conj(YwB last t fin ws next Exit Cf)Away)].
Qed.

Theorem YiWb input ctxt s0 k sys s t lower hp ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
reached QG.entry_call start main sys ->reached main sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->Yo s hp ->YbU s hp ws item ->
YgIH s ws ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top/\YbU t top ws next/\YiWS hp item next.
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Run Time.
unfold Yo in H.
assert(Same:h=hp)by(unfold YaL in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(YhyO input ctxt s0 k sys Yco s D Sys At)as Eq.
destruct(Ydt2 _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(YxR,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Yco s YxR e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(Y8y _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y3B e ws lo hi).
{ apply(Ycpb s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(YiWa input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys
(Yn _ _ _ _ _ _ At Path)U P Work(YwB s e hp ws item eq_refl WC)A O Layout Fe
(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yl t=Yl z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yo(Yl t)top);rewrite Frame;exact Ptr|split;[exact(YwB z t top ws next Frame Ready)|exact Away]].
Qed.
End QcWA.

Module QcWB.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QZ5 QcM QhF QfJ Q1S QbSp QaJ Qd5 Qa8 Qai Q2b QJ Qcd Qfy QcKb QpL QcKa QN Qaq Qas QG Qad QcWA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiWc input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
let tables:=(old++fresh)++warm in let X:=Yi1u bs tx msg kb tables in
reached QG.entry_call start YA sys ->reached YA sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n msg ->Yaj bs tx ->
YaC s ws item ->Yfab ws item bs ->
(forall b len,YnP ws item b len ->YU b len kb 32) ->
Ygl s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
(forall r,List.In r tables ->Yav(YnP ws item)r) ->
YgIH s ws ->Ytb bs tx msg item ->
w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ycd s ws bs ->
exists next,Yoh t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg next/\YpA hp item next.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place.
destruct(Yi1v input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_&next&Gap&Keep&Cache).
exists next;split;[exact(conj(Keep Place)Cache)|split;[exact Gap|]].
destruct Live as(h&H&_&_&Min&Ready).
pose proof(proj1 Lay)as Ptr;unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YiWb input ctxt s0 fuel sys s t lower hp ws item ret
D Sys At U P Work Ptr Ready Reader Run Time)as(top&other&Pt&New&Apart).
pose proof Cache as((hp' &Ptr' &Al&Max&_) &_).
unfold Yo in Pt,Ptr';rewrite Pt in Ptr';injection Ptr' as<-.
assert(Curr:YaC t ws other)by(exists top;exact(conj Pt(conj Al(conj Max(conj Min New))))).
destruct(live_cache_unique t ws next ws other(proj1 Cache)Curr)as(_& ->).
intros b len _ _ Bound;exact(Apart b len Bound).
Qed.
End QcWB.

Module QcWC.
Import QcTe Qdr QZ QY.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QbkQ QbS7 Q1S Qb9C Qb8y QbSp Qcv Qah QRe Qau Qb8n Qan QrP QaJ Qaj QaC QfQ QkU QQ Qa8 Qab Qai Q2b Qao QJ Qcd QcKg Qfy QcWB QpL QcKa Qcq Qaa Qbj QN Qaq Qas QG Qad Qb6 Qd5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YiWd input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first ret prior kbuf address lo inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
reached QG.entry_call start YA sys ->reached YA sys Yco s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
Yaj bs tx ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ytb bs tx msg item ->YgIH s ws ->
Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner ->
(forall c k,YZ item c k ->YU log YJ c k) ->
(forall r,List.In r inner ->Yav(YZ item)r) ->
evaluate(Yco,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(Qdr.account_snapshot s t bs tx/\Yb6 s t bs tx msg fence first/\Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner) /\
exists next,Yoh t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg next/\forall hp,Yo s hp ->YpA hp item next.
Proof.
intros D start Sys At U P Work WS Order K88 KB Before After
(Place&Live&Key&Kb&hp&old&fresh&warm&Lay&Sep)Loc Reader Rows Journal ClearInner Run Time.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_).
split.
2:{ destruct(YiWc input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret
D Sys At U P Work ltac:(lia)Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place)as(next&Post&Gaps&Step).
exists next;split;[exact Post|split;[exact Gaps|]].
intros h0 P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as<-;exact Step. }
destruct Live as(h&Ptr&_&_&Min&WC).
set(tables:=inner++(old++fresh)++warm)in*.
set(X:=Yi2E bs tx msg log tables)in*.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(YhyO input ctxt s0 fuel sys Yco s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YJ)with 16777216;change(YJ)with 16777216 in After;lia. }
pose proof(Yf4N s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcA s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
assert(Clear:Yav X item).
{ intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Part)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- unfold tables in I;apply in_app_or in I as[I|I].
+destruct(ClearInner r I c k b len Seg Part);[right|left];assumption.
+destruct(Sep r I c k b len(or_intror Seg)Part);[right|left];assumption.
- exact(Journal c k Seg). }
destruct(Yi1t input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)
as(stop&next&Top&Ready&Away&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:Ygd s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(Yco,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yo in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf5I ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9C.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(Yco,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yho Yco s t(w2n hp)ret Code eq_refl eq_refl eq_refl
(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yo in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold Yf5I;cbn[List.In];tauto. }
assert(Cells:forall a,Y7z bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YB b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YB in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[[C|[C|[C|(r&b&len&I&Sg&C)]]]|C].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+apply(Frame log YJ a);[right;auto|exact C].
}
assert(KeepLayout:forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Cells;left.
destruct A as[Part|[Part|[Part|(r&b&len&I&Sg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
{ pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&_).
refine(YiPa s t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply KeepLayout;left.
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Group row(in_or_app _ _ _(or_intror InGroup))))|].
intros b len a Part Cell;apply KeepLayout;right;right;right;exists row,b,len;auto. }
split;[exact(YZl s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Lay Top Al Span Bs Ts Dom Byte KeepLayout)|].
exact(Ygui s t stop bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp old fresh warm inner
Rows Lay After Dom Byte Counters Bs Ts Cells Top Al Span).
Qed.
End QcWC.

Module QcWD.
Import QcV1 Qdr Qgr.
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
Import QGb Qjg QhF Qw3 QbSR Q1S QbgZ Qbgf Qbga QDI QbEi QbNI QT QU QrP QaJ Qaj QaC QQ Qa8 Qab Qai Q2b Qaf QJ QaV Qcd Qac Qfy QcKX QcKY QcWC QpL Qcq QaI QN Qaq Qas QG Qad Qb6 QiD QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiWe body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(body=Yh guestFn_get_storage_original \/body=YBh) ->
reached QG.entry_call start YA sys ->
reached YA sys body c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd c ws bs ->Ytb bs tx msg item ->Yaj bs tx ->
Ygw c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+32<=w2n bs ->
Ybw c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,YZ item u len ->YU log YJ u len) ->
(forall r,List.In r inner ->Yav(YZ item)r) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->
Qdr.account_snapshot c t bs tx/\
Yb6 c t bs tx msg fence first/\
Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner/\
exists next,Yoh t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg next/\forall hp,Yo c hp ->YpA hp item next.
Proof.
intros D start Choice Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yl t=Yl c \/exists en fin before last rv,
reached YA sys(Yh guestFn_record_pre_state_read)en/\Yl en=Yl c/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached YA sys Yco before/\evaluate(Yco,before)=(Some(panSem.Return v),last) /\Yl t=Yl last).
{ destruct Choice as[->| ->].
- exact(YZB _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run).
- exact(Yfze _ sys c t addr v At(YP _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases
as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- split;[exact(YdZ c c t bs tx E(Yjj c bs tx))|].
split;[exact(Ya1 c t bs tx msg fence first E)|].
split;[exact(YcN c t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L E Rows)|].
exists item;split;[exact(Yrd c t ws item kb bs pl rows n bo arr tx log builder msg fence first E(conj Placed Cache))|].
split;[exact Loc|intros hp H q len _ _ _ Clear;exact Clear].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(YhQ c mark bs addr Entry Key)as Rk.
pose proof(Y1J mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val
(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi1l c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val
Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaO _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi1n input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(RowsB:Ybw before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner).
{
apply(YcN marked before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Next).
exact(proj2(Ygnl mark marked bs pl rows n bo arr tx log builder msg fence first prior kbuf address low inner addr val
Mm L Rk(YcN c mark bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Entry Rows)A Write)).
}
assert(Place:Ycd before ws bs).
{
apply(Yhb c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yam mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0. }
pose proof(Yi1k mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
}
destruct(YiWd input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first v prior kbuf address low inner
D Sys Path U P Work WS Order K88 KB B L(conj Place Cb)Loc Ready RowsB Log Sep Read Time)
as((AfterMark&Resume&Rt) &next&Pc&Gaps&Grow).
split.
{ pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
refine(YdZ c done_ t bs tx Exit _).
refine(Yci c before done_ bs tx _ AfterMark).
refine(YdZ c marked before bs tx Next _).
refine(Yci c mark marked bs tx
(YdZ c c mark bs tx Entry(Yjj c bs tx))_).
refine(YiTk mark marked bs pl rows n bo arr tx log builder msg fence first addr val
(Ycl c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry RM0)_ Mm A Write).
destruct Rk as(h0&row&Hp0&Slot0&R0&Size0& [(Hi&Fit0)|Resident]).
- left;left;split;[exists h0,row;auto|rewrite Size0 in Fit0;auto].
- right;exists h0,row;auto 6. }
split.
{ refine(YeL c mark t bs tx msg fence first
(Ya1 c mark bs tx msg fence first Entry)_).
refine(YeL mark marked t bs tx msg fence first _
(YeL marked before t bs tx msg fence first
(Ya1 marked before bs tx msg fence first Next)
(YeL before done_ t bs tx msg fence first Resume
(Ya1 done_ t bs tx msg fence first Exit)))).
destruct(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
as(_&_&_&h0&o0&f0&w0&Lay0&_).
assert(Tables:Yam mark bs pl rows n bo arr tx log builder msg fence first)
by(exists h0,o0,f0,w0;exact Lay0).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yid mark bs tx msg fence first base X Tables RX)as Joined.
apply(Yd0 marked bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Ygnk mark marked bs tx msg fence first addr val Ow Mm Rk A Write Joined
ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)
ltac:(left;right;split;reflexivity))). }
split;[exact(YcN done_ t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Rt)|].
exists next;split;[exact(Yrd done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H.
destruct(proj1 Cache)as(h0&Hp&_&Limit&_).
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Init:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite Entry;exact H).
destruct(Yho(Yh guestFn_record_pre_state_read)mark marked(w2n hp)val(proj1 Mm)eq_refl eq_refl eq_refl
(ex_intro _ hp(conj Init(conj(N.le_refl _)Limit)))Write)as(top&Ptr&BoundTop).
assert(Top:Yo before top)by(change(Yo(Yl before)top);rewrite Next;exact Ptr).
intros u len Lo Sz Fit;exact(Grow top Top u len Lo Sz ltac:(lia)).
Qed.
End QcWD.

Module QcWE.
Import QcV1 Qdr Qgr.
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
Import Qjg QhF Q1S QbgZ QDI QbEi Qtz QU QrP QaJ Qaj QaC QQ Qa8 Qab Qai QJ Qcd Qfy QpL QcW6 QcWD Qaa QN Qaq Qas Qa2 QG Qaz Qby Qad Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiWf input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=Yfv in
reached QG.entry_call start YA sys ->
reached YA sys body c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YbF c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd c ws bs ->Ytb bs tx msg item ->Yaj bs tx ->
Ygw c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n(YE bs)+64<=w2n log ->Yga c tx ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
Ybw c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner ->
(forall u len,YZ item u len ->YU log YJ u len) ->
(forall r,List.In r inner ->Yav(YZ item)r) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->
Qdr.account_snapshot c t bs tx/\
Yb6 c t bs tx msg fence first/\
Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner/\
exists next,Yoh t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg next/\forall hp,Yo c hp ->YpA hp item next.
Proof.
intros D start body Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
assert(W88:88<=w2n ws)by(pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge;lia).
destruct(storage_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb prior kbuf address low inner
K88 KB Gap L Rows W88 Placed Mc Addr Sk Order Links Cache Key Run)
as(mid&last&Lex&End&Exit&Arg&Readable&Prefix&Place&R&FromKey&Early&Grow).
destruct(YiWe YBh input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner
D(or_intror eq_refl)Sys(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))U P Work WS B L Prefix Place Loc Order Readable Arg K88 ltac:(lia)
R Log Sep End Cut)as(FromRead&Late&Last&post&Pc&Gaps&Step).
split;[exact(YdZ c last t bs tx Exit(Yci c mid last bs tx FromKey FromRead))|].
split;[exact(YeL c mid t bs tx msg fence first Early
(YeL mid last t bs tx msg fence first Late
(Ya1 last t bs tx msg fence first Exit)))|].
split;[exact(YcN last t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Last)|].
exists post;split;[exact(Yrd last t ws post kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H b len Low Sz Bound;destruct(Grow hp H)as(top&Ptr&Le).
exact(Step top Ptr b len Low Sz ltac:(lia)).
Qed.
End QcWE.

Module QcWF.
Import QaQ QcUy Qdr QQ2 QaA QcTe QEo.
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
Import QIF Q1S QbgZ QbMx QbHo QbN9 QDI Qiz QY QT QaJ Qap QaC QaU QeA Qkb QdH QQ Qa8 Qai QJ Qcd Qfy QcW4 QcW2 QcWE Qaa QN Qaq Qas Qa2 QG Qaz Qby QbZ2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiWg input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o
ws cache prior kbuf address lo items addr base cm:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_op_sload)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n ws<=w2n bs ->
lower<=clock(snd(evaluate(YA,sys))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word addr ->
(forall u len,YZ cache u len ->YU log YJ u len) ->
(forall r,List.In r items ->Yav(YZ cache)r) ->
let P:=fun x=>YiWL x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in
let Post:=fun x=>YiWO x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in
w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ytb bs tx msg cache ->P h ->
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yaj bs tx ->YOI h rec bs pl rows n bo arr tx log builder msg fence first ev ->
qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yaf o ->Post t/\Qdr.account_snapshot h t bs tx.
Proof.
intros D start Sys At U Pair Work WS Cut Safe Ptr Cell Sep Inner P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Q Run Good.
refine(YiWP h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base
Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames _ Q Run Good).
intros x z site args body ls rt v Lex Here En Body _(Rows&Pl&Marks&Read&hp&H&Bound).
pose proof(proj2(YfyB h x(fun _=>True)site args(proj1 M)Logic.I
ltac:(unfold YlC;intros;exact Logic.I)Lex Here))as ->.
pose proof(proj1 Links)as(top&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n top<=scratchStart)in Lim;lia).
pose proof(YgV6 h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(YfyZ x addr args body ls rt(Yc2 _ _ _ _(proj1 M)Lex)Target Here En)as(-> &Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Hit.
destruct(Yrd x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place&Prefix).
destruct(YiWf input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first kb addr ws cache v prior kbuf address lo items
D Sys(Yn _ _ _ _ _ _ At Hit)U Pair Work WS Before After Prefix Place Loc Order
(YhQ x c bs addr eq_refl Read)Arg Lo Hi Buffer(proj2(Ygy x c tx msg eq_refl)Marks)
(All _ _(Yac _ _ _ _ Lex))
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)
Sep Inner Body Cut)as(Snap&_&Rz&next&Pc&Gaps&Step).
split;[|exact(Yci x c z bs tx
(YdZ x x c bs tx eq_refl(Yjj x bs tx))Snap)].
split;[exact Rz|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros p len Min Size End;exact(Step hp H p len Min Size ltac:(lia)).
Qed.
End QcWF.

Module QcWG.
Import QaQ QcUy Qdr QQ2 QaA QcTe QEo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QIF Q1S QbgZ Qef QDI Qtz QY QT Qah Qkv Qvr QcKG QT7 Qfb Qet QrP QaJ Qap QbM Qaj Qa9 QwN QEe QaC Qkb Qsu QcJt QdH QQ Qab Qai Qc8 QJ Qcd Qac Qag Qfy QcW4 QcW5 QcWF QcKx QRv QpL Qaa QN Qaq Qas QG Qaz Qby Qad Qct.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Example load_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YiWh input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b
ws cache kb prior kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 84)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->Yad s ev ->
YkB s bs pl rows n bo arr tx log builder msg fence first ->
Yaw s ->YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->
Ya9 start ws ->w2n ws<=w2n bs ->w2n kb+128<=w2n ws ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Yoh s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->
Ytb bs tx msg cache ->
(forall u len,YZ cache u len ->YU log YJ u len) ->
(forall r,List.In r items ->Yav(YZ cache)r) ->
Qdr.account_snapshot s t bs tx/\Ybw t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\
exists next,Yoh t ws next kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg next/\forall base,Yo s base ->YpA base cache next.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner Links Target Kb Work WS Floor Before Buffer After Pl Rows Loc Sep Inner.
destruct(Yi2j input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head&_).
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb0&Lo&Al&B&Key&Space).
unfold QT7.Yee in Key;rewrite Kb in Key;injection Key as<-.
rename Kb into Key.
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yi0q input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(Yi0p input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached YA s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ylp input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }

assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(YvE s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm&addr&Ptr&Cell&Safe&Read).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
assert(Re:Yga s tx)by(split;apply Marks;cbn;tauto).
assert(Result:YiWO t bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp/\Qdr.account_snapshot s t bs tx).
2:{ destruct Result as((R&next&Pc&Gaps&Step) &Snap).
split;[exact Snap|].
split;[exact R|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros base H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;exact Step. }
refine(YiWQ s t ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp
Fetch Ms Fr Gap(YcD s ev rec St)Before After(proj2 Pl)_ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(YoB s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(YgV s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))
by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(intros p u At;exact(Sk p u(Yn _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
split.
- refine(YiWg input ctxt s0 k lower s g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
ws cache prior kbuf address lo items addr hp cm D Site Hit U P Work WS _ Safe _ _ Sep Inner ltac:(lia)ltac:(lia)Before Buffer After Loc _
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg Q Act Flow).
+rewrite Run;exact Time.
+change(Yj(Yl g)ev 112=Word cm);rewrite E;exact Ptr.
+change(Yj(Yl g)cm 32=Word addr);rewrite E;exact Cell.
+refine(conj(YcN s g bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E Rows)
(conj(Yrd s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(conj(proj2(Ygy s g tx msg E)Re)(conj(YhQ s g bs addr E Read)_)))).
exists hp;split;[change(Yo(Yl g)hp);now rewrite E|lia].
- refine(proj1(proj1(proj1(proj1(YhzN(fun _=>True)g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg
(fun _ _ _ _=>Logic.I)_(fun _ _ _ _ _ _=>Logic.I)Logic.I Q Act Flow))))).
intros site f args Stack Here x body ls rt o z At(Bank&_)En Body Good.
exact(conj(YVm _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Bank En Body Good)Logic.I).
Qed.
End QcWG.

Module QcWH.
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
Import Qid QkP Qef Qar Qkv Qet Qan QaJ QbY QaF QbM Qaj QaC QQ QbP Qai QJ Qac Qfy QcVy Qkt QcWG Qmh Qia Qj1 QkC QxL QeN Qkm QaR QN QG Qct QnZ QlZ QHC Qb6 QY Q6Z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiWi input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->Y7 x bs tx msg fence first owns ->
YaK x ev rec tail ->Ynr bs tx msg fence first x ->YoI head bs msg x ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yr5 x msg ->YrT x bs tx msg fence first ->Yaw s ->lower<=clock t ->
eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->
YeP s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcI t p b len ->YcI s p b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e&rr&aa&ak&_&_&_&L)Buf Journal Stack(regions&Owned&All)Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(Order&ws&item&WS&Work&Floor&_&Place&Cache&_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfT bs tx msg fence first x s ev Eq Target)as T.
refine(YiWH s t bs pl rows n bo arr tx log buf msg fence first _ ws item kb Old _ After(conj Place Cache)Reserved0 _ Back _).
- change(2701132496<=w2n bs)in Sponge;lia.
- exists regions;split;[exact(Ya1 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros address lo items Prev Loc Sep Inner.
exact(proj2(YiWh input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak
ws item kb first(n2w 0)address lo items D Site Fetch Run X Fr Gap(proj2 L)U P Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After
(conj Place Cache)Prev Loc Sep Inner)).
Qed.
End QcWH.

Module QcWI.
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

Theorem YiWj {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first ws item kb:
mapped start ->reached QG.entry_call start YA s ->
160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yad s ev ->Y8 s ->Yd8 s ->
YjH s bs tx msg fence first ev ->
YZC msg s((ev,rec)::tail) ->
w2n ws+40<=w2n bs ->Ytb bs tx msg item ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->evaluate(YA,s)=(None,t) ->
Ycd t ws bs/\YaC t ws item.
Proof.
intros M Site Range Fetch N X Buf Arena Ready Res Clear Room Loc Cache Place Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E&_) &_) & (Act&_) &_&L88).
destruct(YuG s ev Buf Arena(Ready ev E))as(H32&H64&Gas&Align&_).
pose proof Cache as(Live&_&_&hp&old&fresh&warm&Layout&_).
assert(Storage:YF0 s ev l hp(fun a=>w2n a+8<=w2n bs \/
exists base len,YnP ws item base len/\YB base len a)).
{ destruct(YgEk s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act L88 Res Layout)as(data&count&cap&H&Hi&Vec&Pos&Fit&Low&Top&Gap&_).
pose proof Layout as(_&_&_&F1&F2&F3&F4&F5&_).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
assert(Below:forall base len,YnP ws item base len ->w2n base+len<=w2n hp).
{ pose proof Live as(h&Hh&_&_&Ws&C).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
intros b k I;exact(proj2(proj2(YkU s hp ws item Ws C b k I))). }
intros a A.
assert(FitA:w2n a+8<=w2n hp).
{ destruct A as[| (b&k&I&W)];[lia|specialize(Below b k I);unfold YB in W;lia]. }
split;[exact FitA|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&_).
destruct A as[|(b&k&I&W)];[lia|].
unfold YB in W;destruct I as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b k Seg)))as[High|End];[|lia].
assert(Alloc:YcI s ev data(8*cap)).
{ right;exists l,cap;exact(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Clear ws item Live ev rec(or_introl eq_refl)data(8*cap)Alloc b k Seg High).
unfold YU in Clear;lia. }
destruct(Y5v start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch
Ms N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as(_&Bs&Ts&Keep&_&stop&Ptr&Al&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
split.
- refine(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros x _ Bound;apply Keep;now left.
- destruct Live as(h&H&_&_&Low&C).
pose proof(proj1 Layout)as H0;unfold Yo in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(Yis s t hp stop ws item C(proj1 Bounds)_ D B _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 Ms)eq_refl _ _ Call).
+intros base len a R W;apply Keep;right;exists base,len;auto.
Qed.
End QcWI.

Module QcWJ.
Import QaR Qpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 BBCopy QbS2 QbS5 Qto Qbcd Qb6 QHg QY QgA Qet QcA QaJ QbY QbM QQ QbP Qab QjZ Qzg QJ Qac Qag QcRp Q7N Q0o QlZ QHC QeN Qkm QN QG Qad Qav.
Import QcM QhF QfJ Qar Qkv Qan QrP QaC Qfy Qia QcUs QyB QcWI QcRq QbS7 Qb4I Qo3 Qhl QaL Qjg Qd5 Qaq QkP QbS4.
Import extra.
Import ListNotations.
Import Qdg Qie Q6Z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiWk input ctxt s0 k(en u:S)root stack ev rec tail l op bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA en ->
160<=op<=164 ->eval en Yaq=Some(ValWord(n2w op)) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
YaK en ev rec tail ->Ycp en bs tx msg fence first((ev,rec)::tail) ->
Yad en ev ->Y8 en ->Yd8 en ->YjH en bs tx msg fence first ev ->
Yt6 en ->w2n log+YJ<=w2n tx ->
evaluate(YA,en)=(None,u) ->Yeb en u ev rec ->
YeP en u bs tx msg fence first ->
YfC bs pl rows n bo arr tx log buf msg fence first en((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yq8 en u.
Proof.
intros D start M Site Range Fetch N X Chain C Buf Arena Ready Res Order After Call Obs Move Old.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(Yjt input ctxt s0 k en D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(YmF input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(_&ws&item&W&_&_&Loc&Place&Cache&Sep).
pose proof Cache as(Live&_&_&hp&old&fresh&warm&Lay&_).
pose proof Lay as(Ptr&_&Hi&_).
destruct(Yi1Q en ev rec tail l Order Chain X)as(Tail&Big).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_&Pen&_&L).
destruct(YuG en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
assert(Origin:YgdB en u ev rec tail l hp).
{ refine(YgdD start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yo x hp)by(change(Yo(Yl x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yj x ev 88=panSem.Word l)by(change(Yj(Yl x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YTf x ev tail)by(change(YTf(Yl x)ev tail);rewrite Eq;exact Tail).
exact(YgEn x ev rec tail l bs tx msg fence first hp more Px Lx
(Ysy en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
assert(Room:w2n ws+40<=w2n bs).
{ specialize(Sep ws 40(or_introl(conj eq_refl eq_refl)));unfold YU in Sep;lia. }
destruct(YiWj start en u root stack ev rec tail l op bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb
M Site Range Fetch N X Buf Arena Ready Res(proj1(proj2(proj2 Old))C)Room Loc Cache Place Call)as(Pl&Li).
split.
2:{ refine(YiTG en u ws item item Live Li _).
intros base T b len _ _ _ Clear;exact Clear. }
refine(proj1(YiTD en u bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _)).
- intros w q Curr _ _.
destruct(live_cache_unique en ws item w q Live Curr)as(-> & ->).
exact(conj Li Pl).
- intros address lo items Rows Clear.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
pose proof(YgEo en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items
(proj1 Pen)L Res Lay After Ext(Clear C ev rec(or_introl eq_refl)))as Storage.
pose proof(YRC en u _ Men Fetch(YgEZ op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YgEp en u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items
Rows Lay After Dom Byte J _).
exact(Y5v start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- intros _ p r I b len Item.
pose proof Origin as(St&_&stop&Top&_).
pose proof(YiLI en u ev rec tail l hp stop root stack _ Chain N X Obs Top Origin Big
(YiLX en ev rec tail Chain))as More.
destruct(More ev rec tail(YiLY en u ev rec tail root stack Chain N(proj1(proj1 St))Obs)p r I b len Item)as[Prev|(Fresh&_)].
+left;exact(conj C Prev).
+right;intros base A;unfold Yo in A,Ptr;rewrite Ptr in A;injection A as<-;exact Fresh.
Qed.

Theorem YiWl input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA a ->
List.In(w2n op)YmX ->eval a Yaq=Some(ValWord(w2w op)) ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YbR start x ->Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
Y8 x ->Yd8 a ->w2n log+YJ<=w2n tx ->
evaluate(YA,a)=(None,u) ->YeP a u bs tx msg fence first ->
YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y.
Proof.
intros D start M Site Hit Fetch Begin End Time
(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_)
(Full&Floor&Own&Order&Store)Arena Ready After Call Move.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(Yhg x a root stack ev rec tail l Nest(f_equal(@Yy _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E1&R1&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(Yip x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yia start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y8 a)by(change(Y8(Yl a));rewrite Begin;exact Arena).
pose proof(YEm x a Begin Order)as Oa.
destruct(Yi1Q a ev rec tail l Oa C Xa)as(Tail&Big).
destruct(YiLK start a u root stack ev rec tail l(w2n op)bs tx msg fence first
M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xa C R Ba Aa Ready
(Ysy x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
Tail Big(Yyo x a msg Begin Floor)(YAN x a bs tx msg fence first Begin Own)Oa Call)
as(Xu&Obs&NewFloor&NewOwner&Ou).

enough(Post:YfC bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yq8 a u).
{ exact(conj(YiRk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Begin End Time Nest Spill Launch Xu Obs(proj1 Post))(YiTH x a u y Begin End(proj2 Post))). }
exact(YiWk input ctxt s0 k a u root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log buf msg fence first
D M Site Range Fetch Nest Xa C R Ba Aa Ready
(Ysy x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
Oa After Call Obs Move(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))).
Qed.
End QcWJ.

Module QcWK.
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
Import Qjl QbJ QaB Qjg Q06 QbV5 QhF QHK Qef Qbbf QDI QT QU Qbib Qau Qan QrP QaJ Qaj QaC QgL QQ QbT Qc5 Qab Qai QbL QJ Qcd Qac QcVo Qfd QgB Qnx Qaa QN Qqd QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqn Ygf panLang.Skip).

Local Lemma YiWm input ctxt s0 k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
mapped start ->reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->
Ye2 s tx 8 20 key ->Ye2 s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Map Root U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(YcN a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YnC s en tx 8 20 key E Phase)as Tx.
pose proof(YnC s en bs 72 20 key E Block)as Bs.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YgaR input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)GE). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YvS in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjD _ _ _ _ End))).
destruct(Yqd _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s Ygf b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqn Ygf panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_& (_&_&_&_&_& (hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrb start b u hp Map(Yae _ _ _ D)
Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
exact(Yww b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc
(fun k I=>Ygao b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.

Theorem YiWn input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya9 start ws ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->
let R:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
R s ->YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->R t/\Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge Before After Ix key Key Addr R Rows Prefix Placed.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(YiW3 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P Run Time Work Sponge key)as Cache.
destruct(Ywd bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident].
- assert(Mode:Yd5 s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(YoN s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
pose proof(YfZ s bs tx key(proj2(proj2 Ix))Mode)as Pair.
split;[|exact(Cache(or_introl Pair)Addr Prefix Placed)].
exact(YgLm input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D Root U P Run Time Sponge Before After key(proj1 Pair)(proj2 Pair)Addr Rows).
- split;[|exact(Cache(or_intror Resident)Addr Prefix Placed)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
exact(YiWm input ctxt initial k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items key ret
D M Root U P Rows Before After Sponge(proj1 Resident)(proj2 Resident)Addr Run Time).
Qed.
End QcWK.

Module QcWL.
Import Qcg QVt QcVm QQ2 Qdr QaA.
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
Import QGb QZ6 Qjg QhF Qw3 Qef QbMS QbgK QbV2 QDI QT QL3 Qfb Qb3 QtM Qan QrP QaJ Qap QSs QFs Qaj QaC QgL QaU Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qcd Qac Qag QcWK Qaa QN QkE Q7Y QG QEo Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiWo input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
let R:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->Ycd a ws bs ->C a ->(R u/\Ycd u ws bs/\C u) /\ Qdr.account_snapshot a u bs tx.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcD a ev rec St)as Floor.
set(Inv:=fun x=>R x/\Ycd x ws bs/\C x/\Yay x ev rec/\Qdr.account_snapshot a x bs tx).
assert(Same:forall x y,Yl y=Yl x ->Inv x ->Inv y).
{ intros x y F(Ry&Place&Cc&Stack&Snap).
split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Ry)|].
split;[exact(Yom x y ws bs F Place)|].
split;[exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[|exact(YdZ a x y bs tx F Snap)].
exact(Yer x y ev rec(f_equal(@Yy _)F)Stack). }
assert(BodyStep:forall h t r,reached YA a(Yh guestFn_op_selfbalance)h ->
Yl h=Yl a ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->Inv t).
2:{ assert(Return:R u/\dispatch_snapshot a bs pl rows n bo arr tx log builder msg fence first u/\ Ya3 u ev rec).
{ refine(Y7P _(YiVx a bs pl rows n bo arr tx log builder msg fence first)
YA a a u ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Before After _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(H&_&_&X&Snap).
pose proof H as(_& (_&_&_&_&_&RM&_) &_).
exact(conj H(conj(conj RM Snap)(proj1 X))). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YgLg YA a a u 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) (reached_root _ _)Fetch M Fr Floor Gap _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(_&L&H&X&_);exact(conj(proj1 X)(conj L H)). }
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Same a h E(conj Rows(conj Placed(conj Cache(conj St(Yjj a bs tx))))))as I.
destruct(YfT bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(Ygn3 YA a h t ev cm target r
Inv At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj2(proj2(proj2 Q))))))Same _ _ I Body Good).
- intros stmt x y o fuel Check Mx(Ry&Place&Cc&Stack&Snap)Call Flow.
pose proof(proj1 Stack)as Sx.
split;[exact(Yfg9 stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr Sx Call Flow Before After Ry)|].
split.
{ apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Place).
destruct(Ys5 stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_&_&Keep).
pose proof Cc as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia. }
split;[exact(Yfwz ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr Sx Call Flow Cc)|].
split.
2:{ destruct(Ys5 stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(Yci a x y bs tx Snap
(Y5o x y bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _)).
intros addr _ End _ _;exact(Keep addr End). }
exact(YYV stmt x y ev rec fuel o Check Mx Fr Sx(proj1(proj2 Stack))(proj2(proj2 Stack))Call Flow).
- intros en z v Site(mid&Fee&Eq)Arg(Ry&Place&Cc&Q&Snap)Get.
pose proof(YiAo h mid en ev Mh(proj1(proj1(proj1(proj2(proj2(proj2 I))))))Fr Fee Eq)as Outer.
pose proof(Y93 a h en ev(YQJ a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1 Q))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YE0 ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YBE h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfo a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywd bs tx msg fence first en target
(Ylm bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGd true en tx target).
{ destruct Query as[[L|H]|[resident _]].
- left;right;exact(Yi3j en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact resident. }
destruct(YeV en ev rec Q)as(sp&Sp&Bound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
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
pose proof(YJf en z ev rec Fr Gap Gk High Q)as Stack.
destruct(YiWn input ctxt s0 k a en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items
D Root Site U P Get ltac:(lia)Work Sponge Before After(proj2 EnIx)target
(Ylm bs tx msg fence first h en target Pass Key)Arg Ry Cc Place)as(New&Pl&Ca).
refine(conj New(conj Pl(conj Ca(conj Stack(Yci a en z bs tx Snap _))))).
exact(YiTn input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get
ltac:(lia)Sponge(proj2 EnIx)target(Ylm bs tx msg fence first h en target Pass Key)Arg).
Qed.

Theorem YiWp input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
let R:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first in
R a ->Ycd a ws bs ->C a ->R u/\Ycd u ws bs/\C u.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
exact(proj1(YiWo input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items
D U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work Rows Placed Cache)).
Qed.
End QcWL.

Module QcWM.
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
Import QkP QcM QhF QfJ Qef Qar Qkv Qet Qan QrP QaJ QbY QaC QbP Qai QJ Qac Qfy Qkt QRv QZH Qmh QcWL Qia QcUs Qj1 QkC QeN Qkm QaI QaR QN QG Qct QnZ Q6Z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiWq input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->Y7 x bs tx msg fence first owns ->
YaK x ev rec tail ->Ynr bs tx msg fence first x ->YoI head bs msg x ->
Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yaw s ->lower<=clock t ->
eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->
YeP s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcI t p b len ->YcI s p b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets R Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as((_&Top) &ws&item&_&Work&_&_&Place&Cache&_).
pose proof(YvE s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfT bs tx msg fence first x s ev Eq Target)as T.
assert(Step:forall address lo items,
Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items/\
Ycd t ws bs/\YaC t ws item).
{ intros address lo items Prev.
destruct(YiWp input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items
D U P Site Fetch Run Time(proj1 X)Fr Gap Ix T Sponge Before After Work Prev Place Cache)as(Post&Pl&Live&_).
exact(conj Post(conj Pl Live)). }
refine(YiTI s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_&_&_&address&lo&prior&_&Hist&Fl&_).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items&Prev&_).
destruct(Step address lo items Prev)as(_&Pl&Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QcWM.

Module QcWN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import Qe7 BBCopy QkP Qdg QgA Qet QaJ QZ Qbe Qap QfN QbY QbM QbB Qa4 QbP QsJ QqG QJ Qac Qag QqW QlZ Qie Qia QeN Qkm QN QG QoN.
Import extra.
Import ListNotations.
Import QnZ QbR7 Qmw QY Q6Z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiWr(a out:S)ev rec:
YH ev ->Yct a ev rec ->
(forall x,Yec a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->
forall b len,YcI out ev b len ->YcI a ev b len.
Proof.
intros(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros b len[Del|(l&cap&S0&D&Size&Rest)].
2:{ assert(Keep88:Yj out ev 88=Yj a ev 88).
{ apply K;[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite Keep88,Slot in S0;injection S0 as<-.
assert(KeepV:forall i,List.In i[0;8;16] ->Yj out v i=Yj a v i).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;auto]|].
rewrite Off by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
rewrite KeepV in D by(cbn;tauto);rewrite KeepV in Size by(cbn;tauto).
right;exists v,cap;auto. }
left.
refine(YBJ a out ev tab b len Name _ _ Del).
- apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YiWs(a u:S)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yeb a u ev rec ->
(forall x,Yec a ev x ->scratchStart<=w2n x ->memory u x=memory a x) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcI u p b len ->YcI a p b len.
Proof.
intros Nest Xa Obs Keep p r I b len Rs.
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
destruct I as[Pair|I].
- injection Pair as<- <-;exact(YiWr a u ev rec Fe(proj1(proj1(proj2 Xa)))Keep b len Rs).
- pose proof(proj1(proj2 Xa))as Ps.
destruct(Ylv _ _ _ _ _ Nest p r I)as(Above&Fr).
pose proof Ps as(_&Tl&_).
refine(Y1u a u ev p r _ Fr Above(Tl p r I)b len Rs).
intros addr HighAddr;apply Obs;split;[right;exact HighAddr|].
intro Ex;subst addr;rewrite Yq in HighAddr by(pose proof(w2n_lt r);lia);lia.
Qed.

 
Theorem YiWt(start head x y a u:S)lower bs pl rows n bo arr tx log buf msg fence first Live Covered(op:word 8):
YiLP start head lower bs tx msg fence first Live Covered ->
QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YeP a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)YmX) ->Yd8 a) ->Covered(w2n op) ->
YbR start x ->Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
(forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaK x ev rec tail ->xinv ev rec tail l a ->
Yad a ev ->Ycp a bs tx msg fence first((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcI u p b len ->YcI a p b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yq8 a u) ->
YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y.
Proof.
intros Step Past On Time Lx Entry End Le Visit Fetch Call Low Move Copy Byte
(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_)
(Full&Old&Owned&Order&Store)Rule.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l&X) &_).
pose proof(Yhg x a root stack ev rec tail l Nest(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Yia start x bs tx msg fence first Full Old Owned))as Res.
destruct(Step x Past On Time Lx a u op Entry Visit Fetch Call Low Move Copy root stack ev rec tail l Nest Cx Res Xa Buf Byte)as(Xu&Obs&Keep).
enough(Post:YfC bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yq8 a u).
{ exact(conj(YiRk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Le Nest Spill Launch Xu Obs(proj1 Post))(YiTH x a u y Entry End(proj2 Post))). }
refine(Rule root stack ev rec tail l Nest Cx Xa _ _ _
(YiWs a u root stack ev rec tail l Nest Xa Obs Keep)).
- change(Yad(Yl a)ev);now rewrite Entry.
- exact(Yko x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 Res ev rec tail Cx)).
- exact(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)).
Qed.
End QcWN.

Module QcWO.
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
Import Qef QbgK QY QL3 Qb3 QtM QaJ QZ Qap QSs QFs Qaj QgL QgF Quo QQ QbT Qbm Qab QA1 QVg Q5v Qai QJ Qag QcKN Qaa QN QkE Q7Y QG QkM Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiWu input ctxt s0 k lower(a u:S)ev rec l bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
placeP a ev rec l ->placeP u ev rec l.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Pl.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yi12 a u ev rec l 71(or_introl eq_refl)Fetch M Fr Gap _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(placeP_data a h ev rec l(f_equal(@Yy _)E)Pl)as I.
destruct(YfT bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Cap;lia. }
refine(Ygn3 YA a h t ev cm target r
(fun x=>placeP x ev rec l)At Mh Fr Range Ptr Name
(fun x Q=>proj1(proj1(proj1 Q)))
(fun x y Eq=>placeP_data x y ev rec l(f_equal(@Yy _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx(X&Placement&Log)Step Flow.
exact(conj(YYV stmt x y ev rec fuel o Check Mx Fr(proj1 X)
(proj1(proj2 X)) (proj2(proj2 X))Step Flow)
(YfAq stmt x y ev rec l fuel o Check Mx Fr Gap X Placement Log Step Flow)).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAo h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y93 a h en ev(YQJ a h ev(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YE0 ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YBE h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(Yfo a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Ywd bs tx msg fence first en target
(Ylm bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YGd true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3j en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(YeV en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run Get)as Time.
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
assert(Same:forall i,i<=232 ->Yj z ev i=Yj en ev i).
{ intros i Small;unfold Yj;apply High.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros base cap B0 C0;rewrite Same in B0,C0 by lia;exact(proj1(proj2 Q)base cap B0 C0).
+rewrite Same by lia;exact(proj2(proj2 Q)).
Qed.
End QcWO.

Module QcWP.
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
Import QkP QbXq Qc7H Qef QgA Qet QaJ Qap QbM Qaj QgL QQ QbP Qbm QsJ Qab Qai QJ QcPO QcWO QeN Qkm QN Qaq Q7Y QG Qae Qan QS8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem YiWv input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 71)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->YdR s bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first s ev ->
nested_frames root stack((ev,rec)::tail) ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->YeP s t bs tx msg fence first ->
w2n YG<=w2n bs ->
xinv ev rec tail l t/\Yeb s t ev rec/\
(forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Fetch Run Time X Fr Gap Ix T Nest Buf C Move Sponge.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Hp&_&Lim&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YiWu input ctxt s0 k lower s t ev rec l bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T(conj St Place))as Post.
destruct(YiAp input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Buf Fr Gap Ix T)as((_&Obs) &_).
assert(Keep:forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YEg s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
exact(YiFh input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_introl Above)). }
assert(Heap:(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->
forall x,YB b len x ->memory t x=memory s x)).
{ intros p r I b len Item addr Cell.
destruct C as(owns&R&O).
destruct(O p r I b len Item)as(Own&Big).
pose proof R as(hp0&_&_&_&_&_&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len Own)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YB in Cell;change(w2n Yz)with scratchStart in Cap;lia).
destruct(YT9 s ev rec addr Fr Gap St LowWord)as(Clear&Hand&Live).
refine(YiFh input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_intror(or_intror(conj Sponge _)))).
exists owns,b,len;exact(conj R(conj Own(conj Big Cell))). }
pose proof(YhZU s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcWP.

Module QcWQ.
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
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Lemma YiWw(start head:S)lower bs tx msg fence first Live(A B:N->Prop):
YiLP start head lower bs tx msg fence first Live A ->
YiLP start head lower bs tx msg fence first Live B ->
YiLP start head lower bs tx msg fence first Live(fun v=>A v \/B v).
Proof.
intros Left Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf[Hit|Hit].
- exact(Left x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
- exact(Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
Qed.

Lemma YiWx input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->w2n YG<=w2n bs ->
Yi4 head msg owns ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log builder msg fence first/\Yaw x) ->
YiLP start head lower bs tx msg fence first
(fun x=>Live x/\Ynr bs tx msg fence first x/\YoI head bs msg x) (fun v=>v=71).
Proof.
intros D start U P Bound(_&_&_&Limit&_)Sponge Query Tables x Prefix Enabled TimeX(LiveX&Keys&Targets)a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x LiveX)as(Rt&R&Links).
pose proof(YvE x bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail Targets Chain Missing)). }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(YiWv input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D U P Site Fetch Run Time X Fr Gap(Yfo x a _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(YfT bs tx msg fence first x a ev Eq Target)Nest _ _ Move Sponge).
- change(Yad(Yl a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(reservedRows&ResTables&All).
exists reservedRows;split;[exact(Ya1 x a bs tx msg fence first Eq reservedRows ResTables)|].
intros p r I b len Item;apply(All p r I b len).
change(Yev(Yl x)p b len);rewrite<-Eq;exact Item.
Qed.
End QcWQ.

Module QcWR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb6 QdC Qbe QbM QcO QaL QbP QJ Qgr Qac QqW QcVR Qkm QaI QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiWy input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YbM bs tx log bo arr floor ->
(forall x,reached driver head Yca x ->Ybt x log) ->
(forall x,Live x ->Yam x bs pl rows n bo arr tx log builder msg fence first) ->
YiLP start head lower bs tx msg fence first Live(fun v=>v=93).
Proof.
intros D start(Before&Bo&Arr&Tx&_)Journal Tables x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Journal x(Yck head x Prefix))as(J&Cap).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Gl:globals a=globals x)by exact(f_equal(@globals 64 _)Eq).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(YiUr input ctxt s0 k a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap(Ycl x a _ _ _ _ _ _ _ _ _ _ _ _ Eq(Tables x LiveX))
Before ltac:(lia)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Nest _ _ Move).
- change(Yad(Yl a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Eq owns R)|].
intros p r I b len Item;apply(All p r I b len).
change(Yev(Yl x)p b len);rewrite<-Eq;exact Item.
Qed.
End QcWR.

Module QcWS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qar QdC Qan Qbe QaL Qai QJ QcVX Qjf Qkt QcVM QcKP QcWQ QcWR QqW QZH Qie Qia QcKv Qj1 QkC QaI QaR QN QG Qaz Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YiWz(v:N):=(v=93 \/v=71) \/(YiUw v \/v=84).

Section Steady.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
Definition YiX0 x:=Live x/\
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x/\
YhP bs pl rows n bo arr tx log buf msg fence first x.
Definition YiX1 x:=YiX0 x/\Ynr bs tx msg fence first x/\YoI head bs msg x.

 
Lemma YiX2 lower:
Yi17 start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YiX1.
Proof.
intros x Past On Time((Lx& (_&_&_&J) &Store) &_)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Eq(Store ev rec tail Chain))
as(Owner&Loc&High&Write).
destruct(YiHQ a _ bs pl rows n bo arr tx log buf msg fence first 84 Owner Loc
(fun r w i c p v h b n d=>High r w i c p v h b n(or_introl d))
(fun _=>R) (fun E=>False_rect _ ltac:(discriminate E)))as[(ws&item&W&B&P&_)|(Read&_)].
- exact(Yi2h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(proj1(J Past Lx a Eq))R).
- exact(Read eq_refl).
Qed.
End Steady.

Theorem YiX3 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->w2n YG<=w2n bs ->
Yi4 head msg owns ->
(forall x,reached driver head Yca x ->Ybt x log) ->
(forall x,Live x ->Y7 x bs tx msg fence first owns/\
Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->
YiLP start head lower bs tx msg fence first
(YiX1 start head bs pl rows n bo arr tx log buf msg fence first Live)YiWz.
Proof.
intros D start U P Bound Geo Front Query Journal Tables.
set(Active:=YiX1 start head bs pl rows n bo arr tx log buf msg fence first Live).
set(builder:=BuilderKeyBuffer buf).
refine(YiWw start head lower bs tx msg fence first Active(fun v=>v=93 \/v=71) (fun v=>YiUw v \/v=84)
(YiWw start head lower bs tx msg fence first Active(fun v=>v=93) (fun v=>v=71)
(YiWy input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor Active D Geo Journal
(fun x H=>proj1(proj2(Tables x(proj1(proj1 H))))))
(YiWx input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns
(YiX0 start head bs pl rows n bo arr tx log buf msg fence first Live)D U P Bound Geo Front Query
(fun x H=>Tables x(proj1 H))))
(YiWw start head lower bs tx msg fence first Active YiUw(fun v=>v=84)
(YiUx input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _)
(YiUm input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _
(YiX2 start head bs pl rows n bo arr tx log buf msg fence first Live lower)))).
- intros x Past On Time((Lx& (_&_&_&J) &_) &_)a Eq.
destruct(J Past Lx a Eq)as(_&Base&_&_&Act&Core&_).
exact(conj Base(conj Act Core)).
- intros x Past On Time((Lx& (_&_&_&J) &_) &_)a Eq.
destruct(J Past Lx a Eq)as(_&_&_&_&Act&_);exact Act.
Qed.
End QcWS.

Module QcWT.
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
Import QcM QfJ QOu QbUm Qar QaC Q6Z QhH Qvu Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiX4 {F}(s x y:state 64 F)ws item:
YaC x ws item ->YaC y ws item ->Yq8 s x ->Yq8 s y.
Proof.
intros X Y Prior hp w old post H A B.
destruct(live_cache_unique y ws item w post Y B)as(-> & ->).
exact(Prior hp _ _ _ H A X).
Qed.

Lemma YiX5(s x y:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yle x y ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yq8 s x ->
Yi9 y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 s y.
Proof.
intros Before After Op Pre Prior.
split;[exact(YDm x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
destruct Pre as(_&item&address&inner& (Place&Prefix) &_).
pose proof Prefix as((hp&H&A&Cap&_) &_).
destruct Op as(G&D&Byte&K).
refine(YiX4 s x y ws item(proj1 Prefix)_ Prior).
refine(proj1(proj2(YgLI x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _))).
- unfold Yo;now rewrite G.
- intros;now rewrite G.
- intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
Qed.
End QcWT.

Module QcWU.
Import QcVm Qgr Qdr QQ2 QaA Qxs.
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
Import Qir QZ6 Qw3 QbMS QDI Qar QT Qah QU QaJ Qap QaC QaU QcJu QQ Qbm QaE Qcg QJ Qac Qag QhH Qoy Qiu QmS QN QGL Qat Q6Z Qjg QcWT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Theorem YiX6(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first address lo:
let builder:=BuilderKeyBuffer buf in
let I:=fun x:state 64 HostMemory.HostMemory=>YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qdr.account_snapshot s x bs tx in
eval s Yaq=Some(ValWord(n2w 85)) ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall h y r,reached YA s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->
I y/\Ya3 y ev rec) ->
evaluate(YA,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Body Call.
set(en_d:=Ya0 s(n2w 85)).
pose proof(YiO YA s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yaf r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yl z=Yl y/\I y/\Ya3 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw YA s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(Yzv YA s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((prior& (rn&inner&Data) &Bound) &Snap) &Stack).
pose proof Data as(_&_&_&_&RM&_).
pose proof(Ycl y z _ _ _ _ _ _ _ _ _ _ _ _ SF RM)as Rz.
destruct(Yfx2 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After(dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first) (YiVx s bs pl rows n bo arr tx log builder msg fence first)s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;
split;[exact(YcN y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After SF(ex_intro _ prior(conj(ex_intro _ rn Data)Bound)))|];
split;[exact(conj Rz(YdZ s y z bs tx SF Snap))|
exact(YhZ y z ev rec(f_equal(@Yy _)SF)Stack)])Call)
as((next& (count&RowsNext) &LowNext) & (_&Finish) &_).
split;[|exact Finish].
exists next;split;[exists count,inner;exact RowsNext|exact LowNext].
Qed.
End QcWU.

Module QcWV.
Import QOu Qbc.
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
Import QbgP QbMy Qw3 Qbgc QbTk QbTn QbU8 QbTo QbMu QEl Qar QT Qce Qap QaC QaU QAA QQ Qa8 Qao QJ QhH Qvu QN Qa2 Qaz Qby Qae Q6Z QcWT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YiX7(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r(J:state 64 HostMemory.HostMemory->Prop):
let I:=fun x=>(Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 h x) /\J x in
(forall x y,Yle x y ->J x ->J y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52 ->
J x ->J y) ->
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->YN site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros I Operand Buffer M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgKM h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op((Pre&Motion) &Aux);split;[|exact(Operand x y Op Aux)].
exact(YiX5 h x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre Motion).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YVk List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as((Pre&Motion) &Aux).
destruct Pre as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Yk2 x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh At))Ev)as Ex.
destruct(YIC h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex(All site x At))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
2:{ destruct Eff as[S|W];[|exact(Buffer x z G D B W Aux)].
refine(Operand x z(conj G(conj D(conj B _)))Aux).
intros a EndA;apply S;intro Bad;pose proof(YuB ev a Fr Bad);change(w2n a+8<=w2n Yz)in EndA;lia. }
destruct Eff as[S|W].
+refine(YiX5 h x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj G(conj D(conj B _))) (conj RT _)Motion).
*intros a EndA;apply S;intro Bad;pose proof(YuB ev a Fr Bad);change(w2n a+8<=w2n Yz)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(YgnY x z bs pl rows n bo arr tx log builder msg fence first ws item kb
K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).
split;[|exact(YiX4 h x z ws item(proj1 Prefix)(proj1 Post)Motion)].
split.
*refine(YKs x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhb x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(YfyD x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb
K88 ltac:(lia)Before After G D B Early Rows).
++exact(YEa x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner
(proj1 Order)Gap After G D B Block Rows).
Qed.
End QcWV.

Module QcWW.
Import Qdr QQ2 QaA QcWV Qxs QrP QOu Qbc.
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
Import QbgP QbMy Qw3 Qbgc QbTk QbTn QbU8 QbTo QbMu QEl Qar QT Qce Qap QaC QaU QAA QQ Qa8 Qao QJ QhH Qvu QN Qa2 Qaz Qby Qae Q6Z QcWT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YiX8(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r address lo:
let J:=fun x:state 64 HostMemory.HostMemory=>YjT x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qdr.account_snapshot h x bs tx in
let I:=fun x=>(Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 h x) /\J x in
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yaj bs tx ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
(forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall site f args x body ls rt v z,
(f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->
lreach opcode h site x ->YN site f args ->I x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->
I h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->I t.
Proof.
intros J I M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YiX7 h t ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r J _ _
M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time).
- intros x y Op((reg& (rn&items&Facts) &Bound) &Snap).
split.
2:{ pose proof Facts as(_&_&_&_&RM&_).
pose proof Op as(_&D&B&W).
refine(Yci h x y bs tx Snap
(Y5o x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;exact(W p End). }
destruct(YyO x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items
Before After Op(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Low).
exists next;split;[exists count,items;exact Result|exact Low].
- intros x y G D B W((reg& (rn&items&Facts) &Bound) &Snap).
split.
2:{ pose proof Facts as(_&_&_&_&RM&_).

refine(Yci h x y bs tx Snap
(Y5o x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe(proj1 Order)Gap);lia. }
assert(Post:Ybw y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items).
{ destruct W as[Early|Block].
- exact(YfyD x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items kb
K88 ltac:(lia)Before After G D B Early(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))).
- exact(YEa x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items
(proj1 Order)Gap After G D B Block(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))). }
destruct Post as(next& (count&Result) &Low).
exists next;split;[exists count,items;exact Result|exact Low].
Qed.
End QcWW.

Module QcWX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qb6 Qtz QEl Qar QhE Qb8 QT Qap QaC QQ Qa8 QcW1 QhH QN Qaz Qby Q6Z QcWT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.

Lemma YiX9(c t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws kb X:
mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeT c fl ev a b ->Ybg c ev msg ->Yaj bs tx ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
Yi9 c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yq8 origin c ->Yq8 origin t).
Proof.
intros M Fr Ev Sk Car Links Order K88 Fit Before Gap After Run
(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep).
pose proof(proj1(Yk2 c ws bs item(proj1 Prefix)Place))as Low.
destruct(YiWK c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev fl a b v ws item kb first(n2w 0)address(w2n tx)inner
M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run)
as(_&Next&Cache&Placed&_&Keep&_).
split;[|intro origin;exact(YiX4 origin c t ws item(proj1 Prefix)(proj1 Cache))].
split;[exact(Keep X RT)|].
exists item,address,inner;exact(conj(conj Placed Cache)(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End QcWX.

Module QcWY.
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
Import Qjg Qar QT Qun Qvz Qap Qh3 QaC QdH QQ Qa8 Qab Qao QJ QcJb QhH Qvu QcWX QN Qa2 Qaz Qby Q6Z QcWT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YiXA(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yq8 origin x ->Yq8 origin z).
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhy2 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
set(e:=set_locals ls(dec_clock x))in*.
refine(YiX9 e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v ws kb X
Mx Fr Name(All site x Lex) (Yit x e fl ev c d eq_refl Car)L Order
Low Fit Before Gap After Run _).
exact(YDm x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
Qed.
End QcWY.

Module QcWZ.
Import Qdr QQ2 QaA.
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
Import Qjg Qun Qvz Qh3 QdH Qab Qao QJ QcJb Qvu QcWX Qa2.

Import Qb6 Qtz QEl Qar QhE Qb8 QT Qap QaC QQ Qa8 QcW1 QhH QN Qaz Qby Q6Z QcWT Qxs QcWY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YiXB(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache
X site args body ls rt v:
let builder:=BuilderKeyBuffer buf in
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall address lo,
YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YjT z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qdr.account_snapshot x z bs tx.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhy2 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Lex))as Mx.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwC)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros address lo Live.
destruct(YY4 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)
as(prior& (rn&items&Facts) &Bound).
destruct(YDm x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)
as(_&item&_&_& (Place&Current) &_).
pose proof(proj1(Yk2 e ws bs item(proj1 Current)Place))as Small.
destruct(YiWK e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws item kb first(n2w 0)address lo items
Mx Fr Name(All site x Lex) (Yit x e fl ev c d eq_refl Car)L Order Current Small Place
Low Fit Before Gap After(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Run)
as(Snap& (next& (count&Result) &Floor) &_).
split;[|exact(Yci x e z bs tx
(YdZ x x e bs tx eq_refl(Yjj x bs tx))Snap)].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
End QcWZ.

Module QcWa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qjg Qb6 QbTk QbTn QbU8 QbTo QDI QT Qce Qap QaC QeA QAA QdH QQ Qa8 Qao QeI Qac QcKd QcKS QcKt QN Qa2 Qaz Qby Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YiXC {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin:
mapped h ->Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
let I:=fun x=>YAV x bs pl rows n bo arr tx log builder msg fence first kb origin in
I h ->forall x site args ls,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->
I(set_locals ls(dec_clock x)).
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After I Init x site args ls Lex Here.
assert(Move:forall u z,Yl z=Yl u ->I u ->I z).
{ intros u z E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
- split;[exact(YdM u z bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(YcN u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E Rows).
- exact(Yi1H u z bs tx msg fence first origin(Ya1 u z bs tx msg fence first E)Q). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(Whole:YlC opcode h I Y3o).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yl u)u eq_refl Pre)as Ready.
apply(Move z(Yl z)eq_refl).
unfold Y3o in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDh Visit))Ev)as E.
destruct(YIC h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)
Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yi1I bs pl rows n bo arr tx log builder msg fence first kb origin u z
Low Fit Order Gap After G D B _(proj1 Ready)(proj2 Ready)).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuB ev ptr Fr Bad);lia.
- apply bool_decide_spec in Warm;subst f.
exact(Yi2Z h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin
q argv bdy ls0 rt v M Links Ev Fr Kb Low Fit Order All Cache Gap After Visit Call Ready En Run). }
exact(Move(Yl x) (set_locals ls(dec_clock x))eq_refl
(proj1(YgJr h x I site args(proj1 M)(Move h(Yl h)eq_refl Init)Whole Lex Here))).
Qed.
End QcWa.

Module QcWb.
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
Import Qjg QhF QbZ2 QbgZ QbTk QbTl QbEi Qtz Qiz QY QT QU QaJ Qap QaC QdH QQ Qa8 Qai Qao QJ Qcd Qac QcKg Qfy QcKq QcKh QcKc QcWa QcKk QcKd QcKS Qaa QN Qa2 QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YiXD input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(YA,sys))) ->
Ya9 start ws ->w2n ws<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ytb bs tx msg cache ->
mapped h ->Yga h tx ->
Ydb h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
Yaj bs tx ->
(forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygw h bs target ->
YbF h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd h ws bs ->w2n kb+128<=w2n ws ->
w2n(YE bs)+64<=w2n log ->
Y58 h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->
YAV h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd) ->
lreach opcode h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
body=Yfv/\
Ya(set_locals ls(dec_clock x))(strlit "addr")target/\
Yga(set_locals ls(dec_clock x))tx/\
Ygw(set_locals ls(dec_clock x))bs target.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Gap Sep Init Lex Call En.
pose proof(Yi2G h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Sep)as Clear.
destruct(Yi2T input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args body ls rt Gd D Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW
ltac:(intros u p ol ort v z Visit Enter Read;exact(Clear u YoM read_args ol Visit ltac:(split;reflexivity)))Lex Call En)
as(-> &Addr&Post&_).
split;[reflexivity|split;[exact Addr|split;[exact Post|]]].
destruct(YMM h x site args Lex Call)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
destruct(Yi1x h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target YoM read_args op ol ort
M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> &Pc&C&K&Arg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Hit.
assert(E:Yl(set_locals ls(dec_clock x))=Yl z)by(rewrite Resume;reflexivity).
apply(YhQ z _ bs target E).
apply(Yi2S z bs pl rows n bo arr tx log builder msg fence first kb h target Gd).
exact(Yi2M input ctxt s0 k lower sys(set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value
D Sys(Qaa.Yn _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Arg
(YiXC h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)
M Links Ev Fr Kb K88 KB Order All Cache B Gap L Init u YoM read_args ol Visit Called)
(Clear u YoM read_args ol Visit Called)Read Cut).
Qed.
End QcWb.

Module QcWc.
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
Import QaA QbTM Qbjd Qbgm QbTZ QbTY QbTU QU QK4 QMz QrP QaC Qawx QQ Qb9 QaI QaR QN Qaq Qas QD0 Qad Qae Qawn QmS Qcp.
Import ListNotations.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

 
Theorem YiXE {F}(s t:state 64 F)tx floor log kb address lo items hp outer registry count target ret:
mapped s ->YFE s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDk=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/Yzy s hp outer target) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n log ->YB b len x ->
memory t x=memory s x.
Proof.
intros M(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)
Low Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&Floor&Each&_) &_).
pose proof(YPB s hp outer(Yx outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)))as Top.
set(owns:=fun(d:word 64)n=>(d=log/\n=YJ) \/ (88<=w2n d/\24<=n/\w2n d+n<=w2n log)).
assert(JSize:24<=YJ)by(vm_compute;discriminate).
assert(Bounds:forall d n,owns d n ->88<=w2n d/\24<=n/\w2n d+n<=w2n hp).
{ intros d n[[-> ->]|(Min&Sz&End)];lia. }
assert(Log:owns log YJ)by(left;auto).
assert(Group:forall r,YaP s hp r ->w2n log+YJ<=w2n(Yx r) ->
YcY s hp owns[r]).
{ intros r Tr Bound;split;[|intros q u[<-|[]][<-|[]];congruence].
intros q[<-|[]];split;[exact(proj1 Tr)|].
intros d n c k[[-> ->]|(Min&Sz&End)]Seg.
- exact(YeKm s hp r log YJ Tr Bound _ _ c k(conj eq_refl eq_refl)Seg).
- exact(YeKm s hp r d n Tr ltac:(lia)_ _ c k(conj eq_refl eq_refl)Seg). }
destruct Choice as[Miss|(r&I&W&Pair)].
- assert(Q:Yzy s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJT s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(Ygt9 s t hp log outer target kb ret owns[]
M H Base Al Fit J Cap Ro Q Table Addr(Group outer Ro Floor)ltac:(intros q[])Bounds Log K Miss Run)
as(stop&row&src&Pt&Aligned&Grow&Eq&_&New&_&_&Gt&Unique&Keep&_).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
- destruct(Each r I)as(Tr&Earlier&Above&_).
pose proof(YeLB s hp kb r Al Tr Earlier)as Q.
destruct(YgJ9 s t hp log r kb ret owns[]M H Fit J Cap Tr Q Pair K
(Group r Tr Above)ltac:(intros q[])Bounds Log Run)
as(stop&row&Pt&Aligned&Grow&Eq&_&_&Gt&Keep&_).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
Qed.
End QcWc.

Module QcWd.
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
Import QaA QbTM Qbjd Qbgm QbTZ QbTY QbTU QY QU QK4 QMz QrP QZ QaC Qawx QQ Qb9 QcTe QcWc Qdr QayZ QaI QaR QN Qaq Qas QD0 Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Theorem YiXF {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:
Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->
mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YFE s tx floor log kb address lo items hp outer registry count ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDk=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/Yzy s hp outer target) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
88<=w2n bs ->w2n bs+80<=w2n log ->
Qdr.account_snapshot s t bs tx.
Proof.
intros RX Away M Rows State Addr K Table Query Run Min Before.
pose proof Rows as(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_).
pose proof State as(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice).
pose proof Lay as(_&_&_&BT&_&_&_&_&_&_&Bl&_&_&Group0&ND&_).
destruct(YiXE s t tx floor log kb address lo items hp outer registry count target ret
M State ltac:(lia)Addr K Table Query Run)as(endhp&_&_&_&Slab).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YiPa s t bs tx top old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply(Slab bs 80);try lia.
unfold YB;rewrite Yq by(pose proof(w2n_lt log);lia);lia.
- intros peer InOld.
assert(InA:List.In peer((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;now left).
split;[exact(proj1(proj1 Group0 peer InA))|].
intros b0 size a Seg Cell.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgoD s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
+destruct(YeZM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:Yzy s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgJT s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YSd outer active).
assert(Group:YcY s hp owns(outer::(items++rest))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrK _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))]. }
destruct(Ygt9 s t hp log outer target kb ret owns(items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peers).
refine(Peers peer b0 size a _ Seg Cell).
apply List.in_or_app;right;apply YrK;split;[exact InA|].
destruct(YeZL s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)
as(txRow&InTx&CellTx&_).
rewrite(proj2 Slot)in CellTx;injection CellTx as Eq.
rewrite Eq;unfold active in ND;rewrite<-List.app_assoc in ND.
exact(YeYp old(fresh++warm)peer txRow ND InOld(List.in_or_app _ _ _(or_introl InTx))).
+destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya7 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSd r items).
assert(Group:YcY s hp owns(r::(rest++active))).
{ apply(YwK s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrK _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrK _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLB s hp kb r Al Tr Earlier)as Q.
destruct(YgJ9 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&Peers).
exact(Peers peer b0 size a(List.in_or_app _ _ _(or_intror InA))Seg Cell).
Qed.
End QcWd.

Module QcWe.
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
Import QaA QbTM Qbjd Qbgm QbTZ QbTY QbTU QU QK4 QMz QrP QaC Qawx QQ Qb9 QaI QaR QN Qaq Qas QD0 Qad.
Import panProps.
Import Qir QcM QhF Qol QEl Qah QY Qc7s QcWc Qae.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Theorem YiXG {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X ws item:
Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->
mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
YFE s tx floor log kb address lo items hp outer registry count ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDk=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/Yzy s hp outer target) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
88<=w2n log ->w2n bs<=w2n log ->
YaC s ws item ->Ycd s ws bs ->
(forall b len,YZ item b len ->YU log YJ b len) ->
(forall b len,YZ item b len ->w2n log<w2n b+len ->X b len) ->
YaC t ws item/\Ycd t ws bs.
Proof.
intros RX Away M Rows State Addr K Table Query Run Low Before Live Place Gap High.
destruct(YiXE s t tx floor log kb address lo items hp outer registry count target ret
M State Low Addr K Table Query Run)as(stop&Pt&Al&Grow&Earlier).
pose proof(YhaK s t bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X
RX Away M Rows State Addr K Table Query Run)as Keep.
destruct(Yk2 s ws bs item Live Place)as(Min&End).
destruct Live as(h&H&_&_&Base&R).
pose proof State as(_&_&_& (_&_&_&_&Hp&_) &_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop;refine(conj Pt(conj Al(conj(proj2 Grow)(conj Base _)))).
refine(Yis s t hp stop ws item R(proj1 Grow)_ Dom Byte _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yqp,s) (proj1 M)eq_refl _ _ Run).
+intros b len x Part Cell.
destruct(YkU s hp ws item Base R b len Part)as(Lb&Size&_).
destruct(N.lt_ge_cases(w2n log)(w2n b+len))as[Large|Small].
*destruct Part as[(-> & ->)|Seg];[lia|].
refine(Keep b len x(High b len Seg Large)_ Cell).
destruct(Gap b len Seg);[right|left];assumption.
*exact(Earlier b len x Lb Size Small Cell).
- destruct Place as(l&u&Lo&P).
pose proof R as(_& (_&Slot) &_&Room&_).
pose proof P as(tab&b&i&v&c&S&Bound&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Lo|].
apply(Yrg s t ws bs l u tab P S);[now rewrite E|].
intros x Lx Ux.
apply(Earlier ws(w2n bs-w2n ws)x Min ltac:(lia)ltac:(lia));unfold YB;lia.
Qed.
End QcWe.

Module QcWf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaI Qbjk Qbjd Qbjm Qbjn QbTU QU QrP QtN QaC QQ QaR Qas QD0.
Open Scope N_scope.


Theorem YiXH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X:
Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->
mapped s ->YFE s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDk=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/Yzy s hp outer target) ->
evaluate(Yqp,s)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
Y7 t bs tx msg fence first X/\exists next,Ybw t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\
(forall q,List.In q next ->Yav X q).
Proof.
intros RX Sep M State Before L After Older Buf Hp Addr K Table Query Run RM Rows.
destruct(YgtW s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&RT&Saved) &Old&New).
pose proof(YgtV s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YgtR s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
RX State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,Yf1 registry p ->exists q,List.In q next/\Yx q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End QcWf.

Module QcWg.
Import QEl QcWd Qdr.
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
Import QcM Qhh QbZX QhF Qbjd Qw3 Qb6 QbUU QDI QY QU QrP QaC QQ Qag Qb9 QcWe QcWf QcJd QaI QaR Qaq Qas Qawo QD0 QaQ Qad Qbt QaW Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

 
Theorem YiXI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item(lo:N):
(forall h,Yo s h ->lo<=w2n h) ->mapped s ->Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->
evaluate(YeKp,s)=(Some(panSem.Return ret),t) ->
Y7 s bs tx msg fence first X ->
(forall q,List.In q items ->Yav X q) ->
w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
YaC s ws item ->Ycd s ws bs ->
(forall b len,YZ item b len ->YU log YJ b len) ->
(forall b len,YZ item b len ->w2n log<w2n b+len ->X b len) ->
Qdr.account_snapshot s t bs tx/\YaC t ws item/\Ycd t ws bs/\
Y7 t bs tx msg fence first X/\
exists next,Ybw t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next/\
(forall q,List.In q next ->Yav X q).
Proof.
intros Lower M R0 B A Addr Key Table Pos Run RX Away Ord Buf RM Live0 Place Gap High.
pose proof(YCV s bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)R0)as R.
destruct(Yhy5 s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret
M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
pose proof(Ya1 s en bs tx msg fence first Entry X RX)as RE.
assert(RF:Yam fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya1 t fin bs tx msg fence first(eq_sym Exit)_ RM). }
assert(HighLog:lo<=w2n hp).
{ pose proof Selected as(_&_&_& (_&_&_&_&H&_) &_).
apply Lower;unfold Yo;rewrite<-(f_equal(@globals 64 _)Entry:globals en=globals s);exact H. }
assert(Query:eval en YDk=Some(ValWord(n2w 1)) ->
w2n target<=w2n log \/Yzy en hp outer target).
{ intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgVk en bs tx msg fence first hp outer target
(Yb9 s en bs tx msg fence first target
(Ya1 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya1 s en bs tx msg fence first Entry X RX)
as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yau outer=20).
{ destruct(Ybl _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))
as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj en tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya7 en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
}
split.
{ destruct(Yk2 s ws bs item Live0 Place)as(Low&Fit).
refine(YdZ s fin t bs tx Exit _).
refine(Yci s en fin bs tx
(YdZ s s en bs tx Entry(Yjj s bs tx))_).
exact(YiXF en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X
RE Away Me Re Selected Ad K T Query Update ltac:(lia)B). }
destruct(YiXG en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X ws item
RE Away Me Re Selected Ad K T Query Update ltac:(lia)ltac:(lia)
(YqH s en ws item Live0(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))
(Yom s en ws bs Entry Place)Gap High)as(Curr&Placed).
split;[exact(YqH fin t ws item Curr(f_equal(@Yy _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(Yom fin t ws bs Exit Placed)|].
destruct(YiXH en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X
RE Away Me Selected B ltac:(lia)A Ord Buf HighLog Ad K T Query Update RF Re)as(Own&next&Rows&Sep).
split;[exact(Ya1 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Sep].
refine(YcN fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B A Exit _).
apply(YCV fin bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next);[|exact Rows].
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End QcWg.

Module QcWh.
Import QcV3 Qdr Qcq Qad.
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
Import QcM Qhh QhF Qc7q QbTe Qw3 QKx Q1S Qb6 Qbbf QDI QbTD Qar QT QU FirstDirectRows Qan QrP QnZ QaJ Qaj QaC QQ QbT QsN QnT Q47 Qab Qai QJ Qcd QeI Qag QRU QcWg Qia QeN Qnx Qaa QaI QaR QN Qaq Qas QG QaQ Qct Qae.
Import QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiXJ input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item(lo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys body s ->Ya9 start ws ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall h,Yo s h ->lo<=w2n h) ->
Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->
Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbW s bs tx) \/
(account_key_phase true s tx target/\YeS s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,YZ item b len ->YU log YJ b len) ->
(forall b len,YZ item b len ->w2n log<w2n b+len ->X b len) ->
Qdr.account_snapshot s t bs tx/\YaC t ws item/\Ycd t ws bs/\
Y7 t bs tx msg fence first X/\
exists next,Ybw t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next/\
(forall q,List.In q next ->Yav X q).
Proof.
intros D start Sys FromSys Work U P Lower Rows RT Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply Links;rewrite<-Id;exact Slot. }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgIx s t target kb ret M Addr Key Run)
as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YhH s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items).
pose proof(YcN s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Entry Rows)as Rc.
destruct(Yrd s account ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(Place&Prefix).
assert(Mode:account_key_phase true account tx target/\YeS account bs target \/
Ye2 account tx 8 20 target/\Ye2 account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(Yk3 account bs tx msg fence first target
(Yb9 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)
(YdM s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)). }
destruct(YiTb input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys(Qaa.Yn _ _ _ _ _ _ FromSys At)U P Read ltac:(lia)Work Sponge target Mode Arg Prefix Place)as(Placed&New).
pose proof(proj2(YiTx input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge Ta target Mode Arg))as Sacc.
assert(Both:R after/\YkX account after bs tx msg fence first(fun _ _=>True) /\
(Ycb en bs tx msg fence first target \/w2n target<=w2n log \/
(w2n Yz<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yb9 s account bs tx msg fence first target
(Ya1 s account bs tx msg fence first Entry)Created)as Ca.
destruct(Yk3 account bs tx msg fence first target Ca
(YdM s account bs tx Entry Ix))as(Kp&Kb).
pose proof(YhaH(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split.
{ exact(YgaR input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
split;[exact Pass|left].
apply(Yb9 after en bs tx msg fence first target
(Ya1 after en bs tx msg fence first Frame)).
exact(Yb9 account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgJe input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg Rc). }
split;[|right;exact Pos].
exact(YhaG(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target
(account_key_phase_frame true s account tx target Entry Phase)
(Yif s account bs target Entry Block)Arg Ta). }
destruct Both as(Ra&Pass&Pos).
destruct(Pass X(Ya1 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(YcN after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Frame Ra)as Re.
assert(EnFloor:forall h,Yo en h ->lo<=w2n h).
{ intros h Ptr.
destruct Ta as(hp&_&_&_&H&_&Lim&_).
assert(Bound:lo<=w2n hp).
{ apply Lower;unfold Yo;rewrite<-(f_equal(@globals 64 _)Entry:globals account=globals s);exact H. }
destruct(Yho(Yh guestFn_get_account_optional)account after lo v(proj1(path_mapped _ _ _ _ M At))
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)
(ex_intro _ hp(conj H(conj Bound Lim)))Read)as(top&Pt&Enough&_).
unfold Yo in Ptr;rewrite(f_equal(@globals 64 _)Frame:globals en=globals after)in Ptr.
rewrite Ptr in Pt;now injection Pt as<-. }
destruct(YiXI en fin bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item
lo EnFloor Me Re B L Ad K Ox Pos Tail(Ya1 after en _ _ _ _ _ Frame X RaX)
Away Ord Buf(Ya1 t fin _ _ _ _ _(eq_sym Exit)_ RM)
(YqH after en ws item(proj1 New) (f_equal(@Yy _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))
(Yom after en ws bs Frame Placed)Disjoint Track)as(Slookup&Live&Pl&Own&next&Result&Gap).
split.
{ refine(YdZ s fin t bs tx Exit _).
refine(Yci s account fin bs tx
(YdZ s s account bs tx Entry(Yjj s bs tx))_).
exact(Yci account en fin bs tx(YdZ account after en bs tx Frame Sacc)Slookup). }
split;[exact(YqH fin t ws item Live(f_equal(@Yy _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(Yom fin t ws bs Exit Pl)|].
split;[exact(Ya1 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Gap].
exact(YcN fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B L Exit Result).
Qed.

Theorem YiXK input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys body s ->Ya9 start ws ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybw s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->
Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbW s bs tx) \/
(account_key_phase true s tx target/\YeS s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall b len,YZ item b len ->YU log YJ b len) ->
(forall b len,YZ item b len ->w2n log<w2n b+len ->X b len) ->
YaC t ws item/\Ycd t ws bs/\
Y7 t bs tx msg fence first X/\
exists next,Ybw t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)next/\
(forall q,List.In q next ->Yav X q).
Proof.
intros D start Sys FromSys Work U P Rows RT.
intros Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
refine(proj2(YiXJ input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item
(w2n tx)D Sys FromSys Work U P _ Rows RT Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track)).
intros h H.
destruct RT as(top&_&_&_&Pt&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H,Pt;rewrite Pt in H;injection H as<-;lia.
Qed.
End QcWh.

Module QBi.
Import Qdr QQ2 QaA.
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
Import Ql7 QcM Qhh Qb6 Qfn Qar QT QU Qan QaJ QaC QsN QnT Qai QJ Qcd QeI QcWh QhH QaI QaR QG Qct Qae QY QcKS Q6Z QcWT QN QbNe QbEj Qxs QrP QtN Qas Qb9 QAZ.
Open Scope N_scope.
Local Opaque Yi evaluate.


Import Qad.
Local Opaque guestAst.

 
Lemma YiXL {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first(w2n tx)L ->
YjT s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
exists keep,Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo keep/\
forall q,List.In q keep ->List.In q L.
Proof.
intros(prior& (rn&A) &_) (other&Live&Floor).
destruct(Yg0V s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other
(ex_intro _ rn(ex_intro _ L A))Live)as(small&Meet&Spec).
destruct Meet as(m&all&Key&Cap&Dir&Hist&RM&OH&_).
destruct A as(_&_&_&_&_&_&Ext&Cv).
destruct(Yfah small L)as(keep&I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj2(proj1(Spec p)Reg)))].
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
- intros q Hit;exact(proj1(proj1(I q)Hit)).
Qed.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiXM input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws address(lo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys body s ->Ya9 start ws ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbW s bs tx) \/
(account_key_phase true s tx target/\YeS s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall h,Yo s h ->lo<=w2n h) ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YjT s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->
YjT t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qdr.account_snapshot s t bs tx.
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM Lower
(RT&item&addr&inner&Cache&Gaps&Disjoint&High&Rows&Away)Prior.
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/YnP ws item b len).
assert(RX:Y7 s bs tx msg fence first Full).
{ refine(Yej s bs tx msg fence first Full _(Yid s bs tx msg fence first _ _ RT
(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }

destruct(YiXL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)
as(keep&Start&Sub).
destruct(YiXJ input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address keep target kb ret Full sys ws item lo
D Sys FromSys Work U P Lower Start RX(fun q Hit=>Away q(Sub q Hit))Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint
(fun b len Seg _=>or_intror(or_intror Seg)))as(Snap&_&_&_&next& (reg& (count&Result) &Floor) &_).
split;[|exact Snap];exists reg;split;[exists count,next;exact Result|exact Floor].
Qed.
End QBi.

Module QcWi.
Import Qdr QQ2 QaA QBi Qxs.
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
Import Q1S QbgZ Qb6 QbEi Qtz QEl Qar QT QU QrP QaJ QaC Qa8 Qai QJ Qcd Q6Z Qfy QcWE QpL QcWD QhH Qvu QN Qaq Qas QG Qaz Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiXN body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys body c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yaj bs tx ->Ygw c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yh guestFn_get_storage_original \/
(body=Yfv/\w2n(YE bs)+64<=w2n log/\Yga c tx/\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->
Yi9 c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,
YjT c bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->
YjT t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\Qdr.account_snapshot c t bs tx) /\
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
set(builder:=BuilderKeyBuffer buf).
enough(Read: (forall lo item address inner,
Yoh c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ytb bs tx msg item ->
Ybw c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(forall c k,YZ item c k ->YU log YJ c k) ->
(forall r,List.In r inner ->Yav(YZ item)r) ->
Qdr.account_snapshot c t bs tx/\Yb6 c t bs tx msg fence first/\
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner/\
exists post,Yoh t ws post kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg post/\forall hp,Yo c hp ->YpA hp item post)).
{ split.
{ intros address lo Prior.
destruct Init as(_&item&active&inner&Cache&Gaps&Loc&High&Rows&Sep).
assert(active=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst active.
destruct(YiXL c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)
as(keep&Start&Sub).
assert(Clear:forall r,List.In r keep ->Yav(YZ item)r).
{ intros q I b len u size Seg;exact(Sep q(Sub q I)b len u size(or_intror(or_intror Seg))). }
destruct(Read lo item address keep Cache Gaps Start Loc Clear)as(Snap&_& (reg& (count&Result) &Floor) &_).
split;[|exact Snap];exists reg;split;[exists count,keep;exact Result|exact Floor]. }
pose proof(fun i a l p g r j o=>proj2(Read(w2n tx)i a l p g r j o))as Only;clear Read;rename Only into Read.
split.
- exact(YiTB c t bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)L Init Read).
- destruct Init as(_&item&address&inner&Cache&Gaps&Loc&High&Rows&Sep).
assert(Clear:forall r,List.In r inner ->Yav(YZ item)r).
{ intros q I b len u size Seg;exact(Sep q I b len u size(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(_&_&it&Pc&_&Grow).
exact(YiTG c t ws item it(proj1(proj2 Cache))(proj1(proj2 Pc))Grow). }
- intros lo item address inner(Place&Prefix)Loc Rows Log Sep.
pose proof(Yk2 c ws bs item(proj1 Prefix)Place)as(_&Bound).
destruct Choice as[->|(-> &Gap&Links&Sk)].
+exact(YiWe(Yh guestFn_get_storage_original)input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D(or_introl eq_refl)Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 ltac:(lia)Rows Log Sep Run Cut).
+exact(YiWf input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner
D Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut).
Qed.

Theorem YiXO body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys body c ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yaj bs tx ->Ygw c bs addr ->Ya c(strlit "addr")addr ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
(body=Yh guestFn_get_storage_original \/
(body=Yfv/\w2n(YE bs)+64<=w2n log/\Yga c tx/\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->
evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(YA,sys))) ->
Yi9 c bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
exact(proj2(YiXN body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X
D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)).
Qed.
End QcWi.

Module QcWj.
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
Import Qir QZ6 Qw3 QbMS QDI Qar QT Qah QU QaJ Qap QaC QaU QcJu QQ Qbm QaE Qcg QJ Qac Qag QhH Qoy Qiu QmS QN QGL Qat Q6Z Qjg QcWT.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiXP(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
let I:=fun x=>Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 s x in
eval s Yaq=Some(ValWord(n2w 85)) ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall h y r,reached YA s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl y) ->
I y/\Ya3 y ev rec) ->
evaluate(YA,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=Ya0 s(n2w 85)).
pose proof(YiO YA s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yaf r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yl z=Yl y/\I y/\Ya3 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw YA s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(Yzv YA s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep) &Motion) &Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y/\be x=be y/\
(forall name,List.In name Yiy ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\
(forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,YSY u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write(Dom&Byte&Keys&Words).
assert(Data:memaddrs v=memaddrs u/\be v=be u/\
(forall name,List.In name Yiy ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_&D&B&K&_)];[|exact(conj D(conj B K))].
split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]].
intros;now rewrite(f_equal(@globals 64 _)E:globals v=globals u). }
destruct Data as(D&B&K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(Yfx2 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap
ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;
split;[exact(YcN y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After SF Rows)|];
split;[refine(Keep y z(or_introl SF)_ _);[intros;now rewrite(f_equal(@memory 64 _)SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|
exact(YhZ y z ev rec(f_equal(@Yy _)SF)Stack)])Call)
as(Next& (Dm&Byte&Keys&Words) &_).
assert(PC:YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first y t _ _ Dm Byte Words Prefix).
+intros name A;apply Keys;apply in_or_app;now left.
+rewrite(Yap _ _(proj1 ws_pointer_after_init) (YA,s)(proj1 M)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)).
}
split;[|exact(YiX4 s y t ws item(proj1 Prefix)(proj1 PC)Motion)].
split;[exact(YiS y t bs tx msg fence first X RT Dm Byte Keys Words)|].
exists item,address,inner;refine(conj(conj _ PC)(conj Loc(conj High(conj Clear(conj Next Sep))))).
- apply(Yhb y t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
Qed.
End QcWj.

Module QcWk.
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
Import alignment.
Import QT Qax QaN QjV Qao Qjh Qa2 QbUV.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Definition no_setter:=excludes_site(fun _=>false)(fun f=>negb(bool_decide(f=strlit "set_storage"))).
Lemma YiXQ {F} p(s:state 64 F)q u args:
lreach p s q u ->YN q(strlit "set_storage")args ->no_setter p=true ->False.
Proof.
intros Lex Here Absent.
assert(B:no_setter q=true).
{ clear Here;induction Lex as[|a b c d L IH Step];[exact Absent|].
destruct Step;unfold no_setter in*;cbn[excludes_site]in IH;
try apply andb_true_iff in IH as[_ IH];try apply andb_true_iff in IH as[U V];
try exact IH;try assumption;destruct(negb _);assumption. }
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];
unfold no_setter in B;cbn[excludes_site]in B;repeat match type of B with context[match ?o with _=>_ end]=>destruct o end;discriminate B.
Qed.

Fixpoint setter_tail(p:prog 64):option(prog 64):=
if YgKp p then Some p else match p with
|Dec _ _ _ b=>setter_tail b
|DecCall _ _ f _ b=>if bool_decide(f=strlit "set_storage")then None else setter_tail b
|Seq a b=>if no_setter a then setter_tail b else None
|_=>None end.

Lemma YiXR {F} p:forall(s x:state 64 F)q args,setter_tail p=Some YgKr ->
lreach p s q x ->YN q(strlit "set_storage")args ->
caller_path YgKp YgKr x p s/\
q=panLang.Call(Some(None,None))(strlit "set_storage")YgKq.
Proof.
assert(Base:forall a(s x:state 64 F)q args,a=YgKr ->
lreach a s q x ->YN q(strlit "set_storage")args ->
caller_path YgKp YgKr x a s/\
q=panLang.Call(Some(None,None))(strlit "set_storage")YgKq).
{ intros a s x q args ->Lex Here.
destruct(YeD _ _ _ _ _ Lex)as[[->_]|[L|(u&_&L)]];[contradiction| |].
- destruct(YeQF _ _ _ _ _ _ L)as[[-> ->]|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? &Bad&_)];[split;[constructor|];reflexivity|discriminate Bad].
- exfalso;exact(YiXQ _ _ _ _ _ L Here eq_refl). }
induction p;intros st sx prog0 actual Check Lex Here;cbn[setter_tail]in Check;
try discriminate Check.
all:try(destruct(YgKp _)eqn:Mark in Check;
[apply(f_equal(fun o=>match o with Some v=>v|None=>YgKr end))in Check;cbn in Check;rename Check into E;exact(Base _ _ _ _ _ E Lex Here)|]).
all:try discriminate Check.
- destruct(YlP _ _ _ _ _ _ _ Lex)as[[->_]|(v&E&Sh&L)];[contradiction|].
destruct(IHp _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_dec;eassumption||reflexivity|exact Eq].
- destruct(no_setter p1)eqn:No in Check;[|discriminate Check].
destruct(YeD _ _ _ _ _ Lex)as[[->_]|[L|(u&A&L)]];[contradiction|exfalso;exact(YiXQ _ _ _ _ _ L Here No)|].
destruct(IHp2 _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_seq;eassumption|exact Eq].
- destruct(bool_decide _)eqn:No in Check;[discriminate Check|].
destruct(YgU _ _ _ _ _ _ _ _ Lex)as[[->_]|(b&ls&rt&v&u&E&Run&Sh&Rt&L)].
+destruct Here as[Eq _];rewrite Eq in No;discriminate No.
+destruct(IHp _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_bind;eassumption||reflexivity|exact Eq].
Qed.

Lemma YiXS:setter_tail(Yh guestFn_op_sstore)=Some YgKr.
Proof. vm_compute;reflexivity. Qed.
End QcWk.

Module QcWl.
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
Import QcB.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k Yqs)(functions guestAst)&&keeps_key k Yqs after_block_read)YwA=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yi.
Import QIE QzD Qw2 QiH Qcp QaI.
End QcWl.

Module QcWm.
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
Import alignment.
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFN QT7 Q8O Qp8 QU Qaf Qawt Qaws Qbo Qaa Qac QY QbUV QaH Qaw.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
End QcWm.

Module QcWn.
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
Import alignment.
Import QT QN Qad Qae Qcb QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaKR Qa3 Qa1.
Import list.
Import QaKS QJ Qah Qj2 Qax Ql3 QcG Qcs Qqh Qcv QaS QbN Qdy Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjb QjX QmN QbK Qav Qvt Qbl QG Qa1 Qk2 Qam.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import QFN QT7 Q8O Qp8 QU Qaf Qawt Qaws Qbo Qaa Qac QY QbUV QaH Qaw.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QcWm QaZ QjP QgB QxS.
Local Opaque guestAst.




Definition YiXT:=Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))):prog 64.
End QcWn.

Module QcWo.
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
Import QawJ QawF QbQ Qbb QbA Qa5 Qas QaI Qbj Qfi Qbo QaH Qae QT QU QQ QN QgS QaEo Qac QaQ Qao QaW QJ Qaq QZ Qad Qaf Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QawK Q42 QCS QdT Qih QawL QawM Qaw9 Q3f QVD QAS QwK Quz Qa2 QeA QawN.
Import Permutation.
Import QawQ QawP Qec Qej QawR QawH Qfi Qdj.
Import lemmas.
Import QeT Q7C Qsp Qec QcN QiX QgO QaC QaZn Qcr QY QaO.

Import QC6 QHQ Qcp Q6G Qmn Qnq QtN Qte QpK Q7Q QZD Ql2 QDq Q86 Qawh QiH QeP QIw Qib Qab Qyw QlS QGV QFk Qawi QbL QaB QD0 Qawp Qawo.

Import Qawq Qawr Qawt Q8O QT7 Qcq QbN Qcv Qax QfO QaS QG QzD Qawy Qw2 Qnw QeE Qah QIE QEZ QAa Qay Qax0 QcWl QCU QiL Qcw QgB Quw QgZ Qa9 QaV Qn4 Qeb Qbo QEj Qkc QaZD QcB.
Import SourceSemantics.
Import QrW QbV Qai Qan Qaj Qa1 QcT.
Local Opaque guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QaR Qau QcWn Qak QaG QaK Qe5 QxS.
Lemma YiXU {F}(s t:state 64 F)frame ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord frame) ->
evaluate(YiXT,s)=(Some(panSem.Return ret),t) ->
globals t=globals s/\forall a,a<>frame ->memory t a=memory s a.
Proof.
intros C Ev Run;destruct(YaSy _ _ _ _ _ _ s t ret C(proj2 YaT0)Run)as(rv&u&Pc&Finish).
pose proof(YjD _ _ _ _ Finish)as Frame.
lazymatch type of Pc with evaluate(_,?x)=_=>set(en:=x)in*end.
change(FLOOKUP(globals en)(strlit "ev")=Some(ValWord frame))in Ev.
unfold Yh in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(YcO _ _ _ _ _ _ Pc)as(v&Write&Return).
destruct(YtD _ _ _ _ Write)as(value&V);destruct(YAX _ _ _ _ V)as(x&y&_&_& ->).
destruct(YbH _ _ _ _ _ _(Ydx en _ frame 0 Ev)V Write)as(_&_&Keep).
destruct(Ybj _ _ _ _ Write)as(_&G).
pose proof(YjD _ _ _ _ Return)as Exit.
assert(E:Yl t=Yl v)by exact(eq_trans Frame Exit).
split;[change(globals(Yl t)=globals en);rewrite E;exact G|].
intros a Ne;change(memory(Yl t)a=memory en a);rewrite E;apply Keep;rewrite(proj1 WORD_ADD_0);congruence.
Qed.
End QcWo.

Module QcWp.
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
Import QjP QT QaK Qak QaF QaU QxS Qe8 Qaf Qao QJ Qgr Qac QcWk QgB Qbj QaI QN Qa2 QcWo QbUV QcWn Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma YiXV {F}(h x z y:state 64 F)site args body ls rt v r:
code h=Yi ->evaluate(opcode,h)=(r,y) ->Yaf r ->
lreach opcode h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
exists ret u fin,r=Some(panSem.Return ret) /\Yl u=Yl z/\
code u=Yi/\evaluate(YiXT,u)=(Some(panSem.Return ret),fin) /\
Yl y=Yl fin.
Proof.
intros C Run Good Lex Here En Writer.
destruct(YiXR _ _ _ _ _ YiXS Lex Here)as(Path&Eq).
subst site;destruct Here as(_& <-).
pose proof(YP _ _ C _ _(Yac _ _ _ _ Lex))as Cx.
destruct(evaluate(YgKr,x))as[out fin]eqn:Tail.
destruct(YjO _ _ _ _ _ Path _ _ Tail)as(last&Eval&Exit).
rewrite Run in Eval;injection Eval as<- <-.
unfold YgKr in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite fix_clock_evaluate in Tail.
destruct En as(vs&Args&Look&Tick).
match type of Tail with context[evaluate(?call,x)]=>rewrite(evaluate_eqn call)in Tail end.
cbn[evaluate_body]in Tail;rewrite Args,Look in Tail.
destruct(clock x=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Writer in Tail.
destruct(negb _)in Tail;[injection Tail as Bad _;subst r;contradiction|].
set(u:=set_locals(locals x)z).
change(evaluate(YiXT,u)=(r,fin))in Tail.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Writer)Cx)).
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- exists ret,u,fin;exact(conj eq_refl(conj eq_refl(conj Cu(conj Tail Exit)))).
- change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(Yjw(YiXT,u)Cu ltac:(vm_compute;reflexivity)_ _ Tail exn eq_refl).
Qed.

Lemma YiXW {F}(z u fin t:state 64 F)ret ev bs pl rows n bo arr tx log builder msg fence first:
Yl u=Yl z ->code u=Yi ->
evaluate(YiXT,u)=(Some(panSem.Return ret),fin) ->Yl t=Yl fin ->
YF fin ev ->scratchStart<=w2n ev ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
Yam z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros U C Run T Act Low Tables.
assert(G:globals fin=globals u).
{ destruct(YaSy _ _ _ _ _ _ u fin ret C(proj2 YaT0)Run)as(rv&endpc&Pc&Finish).
unfold Yh in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(YcO _ _ _ _ _ _ Pc)as(v&Write&Return).
pose proof(eq_trans(YjD _ _ _ _ Finish)(YjD _ _ _ _ Return))as Eq.
change(globals(Yl fin)=globals u);rewrite Eq;exact(proj2(Ybj _ _ _ _ Write)). }
unfold YF in Act;rewrite G in Act.
destruct(YiXU u fin ev ret C Act Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Ycl u z bs pl rows n bo arr tx log builder msg fence first(eq_sym U)_).
pose proof(Ycl t fin bs pl rows n bo arr tx log builder msg fence first(eq_sym T)Tables)as Post.
pose proof Post as(hp&old&fresh&warm&Ptr&A&Bound&_).
refine(YVb fin u bs pl rows n bo arr tx log builder msg fence first hp hp
Post Ptr _ A(conj(N.le_refl _)Bound)_ _(eq_sym D)(eq_sym B)_).
- unfold Yo;rewrite<-G;exact Ptr.
- now rewrite G.
- now rewrite G.
- intros a H;symmetry;apply Words;change(w2n hp<=scratchStart)in Bound;intro E;subst a;lia.
Qed.
End QcWp.

Module QcWq.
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
Import Ql7 QcM Qhh Qb6 Qfn Qar QT QU Qan QaJ QaC QsN QnT Qai QJ Qcd QeI QcWh QhH QaI QaR QN QG Qct Qae QY QcKS Q6Z QcWT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiXX input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys body s ->Ya9 start ws ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->
((Ycb s bs tx msg fence first target/\YbW s bs tx) \/
(account_key_phase true s tx target/\YeS s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))) ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yq8 origin s ->Yq8 origin t).
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM
(RT&item&address&inner&Cache&Gaps&Disjoint&High&Rows&Away).
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/YnP ws item b len).
assert(RX:Y7 s bs tx msg fence first Full).
{ refine(Yej s bs tx msg fence first Full _(Yid s bs tx msg fence first _ _ RT
(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }
destruct(YiXK input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address inner target kb ret Full sys ws item
D Sys FromSys Work U P Rows RX Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint
(fun b len Seg _=>or_intror(or_intror Seg)))as(Live&Placed&Own&next&Result&Gap).
split;[|intro origin;exact(YiX4 origin s t ws item(proj1 Prefix)Live)].
split;[exact(Yej t bs tx msg fence first X Full Own(fun b len Pkt=>or_introl Pkt))|].
exists item,address,next;refine(conj(conj Placed _)(conj Gaps(conj Disjoint(conj High(conj Result Gap))))).
destruct Prefix as(_&Sep&KeyGap&_).
refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first Live Sep KeyGap _).
refine(Yej t bs tx msg fence first _ _(Yid t bs tx msg fence first _ Full RM Own)_).
intros b len[Part|Part];[now left|right;now right].
Qed.

Lemma YiXY {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:
Yi1E s bs pl rows n bo arr tx log builder msg fence first kb(fun addr _=>w2n tx+72<=w2n addr) ->
forall p,Yj s tx 32=Word p ->w2n tx+72<=w2n p.
Proof.
intros(_&prior&addr&lo&inner&Floor&reg& (rn&_&_&Dir&_) &_)p At.
destruct Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
rewrite At in Slot;injection Slot as Eq;now rewrite Eq,Id.
Qed.
End QcWq.

Module QcWr.
Import Qdr QQ2 QaA QBi Qad Qxs.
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
Import Qjl QbYV Qhh QbZ2 Qb6 QbZH Qiz Qar QY QT Qan QaJ Qap Qm5 QaC QgL QQ QsN QnT Qai Qao QJ Qcd QeI QcKd QcKS QhH Qvu QcWq Qaa QaI QN Qa2 QG Qae Q6Z QcWT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiXZ input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n kb+128<=w2n log ->
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YAV x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yam z bs pl rows n bo arr tx log builder msg fence first ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall address lo,(forall hp,Yo x hp ->lo<=w2n hp) ->
YjT x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->
YjT z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\Qdr.account_snapshot x z bs tx) /\
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yq8 origin x ->Yq8 origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time RM Bundle.
destruct(YRV h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)
as(Body&Addr&Key);subst p.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
pose proof(YDm x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L
(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(YdM x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi1H x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard))
(Ya1 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(YcL bs target \/Ycb s bs tx msg fence first target)in Query.
assert(ModeKey:(Ycb s bs tx msg fence first target/\YbW s bs tx) \/
(account_key_phase true s tx target/\YeS s bs target/\
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:QgL.Yd5 s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(YfZ s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
{ intros address lo Lower Live.
destruct(YiXM input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws address lo
D Sys(Yn _ _ _ _ _ _ Path Visit)Work U Pair
(YiXY x bs pl rows n bo arr tx log builder msg fence first kb Input)
Room Low B L Addr Key ModeKey Run Time RM Lower Init
(YY4 x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live))as(Next&Snap).
exact(conj Next(Yci x s z bs tx
(YdZ x x s bs tx eq_refl(Yjj x bs tx))Snap)). }
exact(YiXX input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws
D Sys(Yn _ _ _ _ _ _ Path Visit)Work U Pair
(YiXY x bs pl rows n bo arr tx log builder msg fence first kb Input)
Room Low B L Addr Key ModeKey Run Time RM Init).
Qed.

Theorem YiXa input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_op_sstore)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n kb+128<=w2n log ->
mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
Yq4 ev cm kb ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args p ls rt ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YAV x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->
evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->
Yam z bs pl rows n bo arr tx log builder msg fence first ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X/\
(forall origin,Yq8 origin x ->Yq8 origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle.
exact(proj2(YiXZ input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v
D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle)).
Qed.
End QcWr.

Module QcWs.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcM Ql3 QT Qax Qcs QbN QcG Qft QfO Qao QJ Q6Z QaS QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Definition YiXb(p:prog 64):bool:=
match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_storage" \/f=strlit "get_storage_original")
|_=>false end.

Local Example store_floor_checks:
forallb(YaG YiXb writer_family)(functions guestAst)=true/\
YjS[]opcode=true/\YhI opcode=true/\
excludes_site YlQ Yl2 opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YiXc {F}(s x:state 64 F)low site f args:
code s=Yi ->YaJ low(globals s) ->reached opcode s site x ->
YN site f args ->(f=strlit "get_storage" \/f=strlit "get_storage_original") ->
YaJ low(globals x).
Proof.
intros Code Init At Here Name.
destruct store_floor_checks as(Table&Marks&Pure&NoInit).
assert(NoReset:forall p z a,reached opcode s p z ->YN p(strlit "mem_init")a ->False).
{ intros p z a Visit Hit;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaT _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YN]in Hit;try contradiction;destruct Hit as[->_];discriminate Off. }
refine(Ym9 opcode s low Code NoReset YiXb Table Marks Pure Init site x At _).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];destruct Name as[->| ->];reflexivity.
Qed.

Lemma YiXd {F}(s x y:state 64 F)site f args ws mid:
code s=Yi ->reached opcode s site x ->YN site f args ->
(f=strlit "get_storage" \/f=strlit "get_storage_original") ->
FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YaC x ws mid ->Yq8 s x ->Yq8 x y ->Yq8 s y.
Proof.
intros Code At Call Name Same Mid First Second hp w item next H A B.
pose proof Mid as(h&Ptr&Rest).
pose proof A as(h0&P&Al&Cap&Data).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(YiXc s x(w2n hp)site f args Code
(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))At Call Name)as(h1&PH&Low&_).
unfold Yo in Ptr;rewrite Ptr in PH;injection PH as<-.
assert(Eq:w=ws).
{ destruct Data as(_&K&_).
destruct Rest as(_&_&_&Kx&_).
rewrite Same,K in Kx;now injection Kx. }
subst w.
intros b len Min Size Bound Clear.
exact(Second h ws mid next Ptr Mid B b len Min Size(N.le_trans _ _ _ Bound Low)
(First hp ws item mid H A Mid b len Min Size Bound Clear)).
Qed.
End QcWs.

Module QcWt.
Import Qdr QQ2 QaA Qcg QaU QcWU QcWW QcWZ Qxs Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaA Qid QkP QGb QIF QfJ Qw3 QbgZ Qef Qb6 Qfn QbUU QDI QbEi Qtz Qiz Qar QY QT Qkv QNW Qfb Qet Qan QnZ QaJ Qap QaF QbM Qaj QwN QEe QaC QgF Qsu QdH QQ QbT Qab Qkz Qai Qao QJ QeI Qac Qag QcKg Qfy QcWb QRv QcKc QcKd QcKS Qia QyB QhH QcWV Qvu QcWi QcWj QcWp QcVJ QcWY QcWr QcKu QeN Qaa QaI QaR QN Qa2 QG Qaz Qby Qru QaQ Qct Q6Z QcWs.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Theorem YiXe input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 low:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yaw s ->YcB bs tx msg fence first s ev ->
lower<=clock t ->YwT lower s ev rec ->Yad s ev ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcI s p b len ->owns b len/\w2n msg+176<=w2n b) ->
Ycp s bs tx msg fence first frames ->
w2n YG<=w2n bs ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
(forall h site x args,reached YA s opcode h ->lreach opcode h site x ->
YN site(strlit "set_storage")args ->forall hp,Yo x hp ->low<=w2n hp) ->
YjT s bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low ->
(YjT t bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low/\Qdr.account_snapshot s t bs tx) /\
((forall p r,List.In(p,r)frames ->forall b len,YcI t p b len ->YcI s p b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t).
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge RuntimeEnd LowAt LiveS.
set(P0:=fun x:state 64 HostMemory.HostMemory=>YjT x bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low).
pose proof X as(St& (Act&_) &Place).
pose proof(Yhzd input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.

destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)
as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YIT s bs pl rows n bo arr tx log buf msg fence first frames ws item kb Storage Owner Res ltac:(lia)Cache)as Init.
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
enough(Branch:forall h z r,reached YA s opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,z) ->Yaf r ->
(forall ret,r=Some(panSem.Return ret) ->Yl t=Yl z) ->
((Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames) /\Yq8 s z) /\P0 z/\Qdr.account_snapshot h z bs tx) /\
Ya3 z ev rec).
{ split.
- refine(YiX6 s t ev rec bs pl rows n bo arr tx log buf msg fence first addr0 low
Fetch Ms Fr Gap(YcD s ev rec St)Before After _ Run).
intros h z r At E Body Flow Returned.
destruct(Branch h z r At E Body Flow Returned)as((_&Post&Snap) &Stack).
exact(conj(conj Post(Yci s h z bs tx
(YdZ s s h bs tx E(Yjj s bs tx))Snap))Stack).
- intro Back.
destruct(YiXP s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames)
Fetch Ms Fr Gap(YcD s ev rec St)Before After Name
(fun h z r At E Body Flow Returned=>let Q:=Branch h z r At E Body Flow Returned in conj(proj1(proj1 Q))(proj2 Q))Run)as(Post&Motion).
split;[|exact Motion].
refine(YiLa t bs pl rows n bo arr tx log buf msg fence first frames ws kb(YnQ s frames)Post _).
intros p r In b len Alloc;exists p,r;exact(conj In(Back p r In b len Alloc)). }
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylp input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YCv s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).

assert(Start:store_scratch s ev rec l z).
{ refine(YiUj s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(YgV s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yy _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yy _)E)Cell). }

assert(Writers:forall site args x body ls rt v y,
lreach opcode h site x ->YN site(strlit "set_storage")args ->
QJ.entry_call x(strlit "set_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
Yam y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(YiXV h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)
as(ret&u&fin&Result&U0&Cu&Ep&Z).
refine(YiXW y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep
(eq_trans(Returned ret Result)Z)_ _ RuntimeEnd).
- unfold YF;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcD s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:(Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames) /\Yq8 h z) /\P0 z/\Qdr.account_snapshot h z bs tx).
{ destruct Post as((Out&Motion) &LiveZ);exact(conj(conj Out(YiTH s h z z E eq_refl Motion))LiveZ). }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(YiX8 h z ev bs pl rows n bo arr tx log buf msg fence first kb ws(YnQ s frames)lower r addr0 low
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After
(fun site x Lex=>All site x(Yac _ _ _ _ Lex))
_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here((Pre&Prior) &LiveX&SnapX)En RunY EndY.
set(BundleY:=Yi9 y bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames)).
assert(Still:BundleY/\ (forall origin,Yq8 origin x ->Yq8 origin y) ->BundleY/\Yq8 h y).
{ intros(R&T);exact(conj R(T h Prior)). }
assert(ReadStep:(f=strlit "get_storage" \/f=strlit "get_storage_original") ->
((forall ad lo,YjT(set_locals ls(dec_clock x))bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->
YjT y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo/\Qdr.account_snapshot(set_locals ls(dec_clock x))y bs tx) /\
BundleY/\Yq8 x y) ->(BundleY/\Yq8 h y) /\P0 y/\Qdr.account_snapshot h y bs tx).
{ intros NameF(Next&R&Transfer).
split.
2:{ destruct(Next addr0 low(YY4 x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveX))as(Ry&Sy).
exact(conj Ry(Yci h(set_locals ls(dec_clock x))y bs tx
(YdZ h x(set_locals ls(dec_clock x))bs tx eq_refl SnapX)Sy)). }
destruct Pre as(_&nowitem&_&_& (_&Prefix) &_).
pose proof(proj1 Prefix)as(_&_&_&_&_&Wsx&_).
assert(Wsh:FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Name. }
exact(conj R(YiXd h x y site f args ws nowitem(proj1 Mh)
(Yac _ _ _ _ Lex)Here NameF(eq_trans Wsx(eq_sym Wsh)) (proj1 Prefix)Prior Transfer)). }
pose proof(YoB s h bs pl rows n bo arr tx log builder msg fence first ev aa ak
(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcK s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[apply Still|].
+refine(YiXA h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
(YnQ s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY).
+destruct(YiXB h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item
(YnQ s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY addr0 low LiveX)as(Ry&Sy).
exact(conj Ry(Yci h x y bs tx SnapX Sy)).
- pose proof(YvE s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)
by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
destruct(Yi1x h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt
Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhQ s h bs addr E Read)Ch(Yom s h ws bs E Placed)PW Lex Here En)
as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_intror eq_refl));refine(YiXN(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(YnQ s frames)
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space
(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YDm x c bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames)
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(YvE s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YGV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)
as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yj h p i=Yj s p i)
by(intros p i;change(Yj(Yl h)p i=Yj s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi2a s bs pl rows n bo arr tx log builder msg fence first Gd/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part)))]. }
assert(L0:Yga h tx).
{ apply(proj2(Ygy s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y58 h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(YcN s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E
(YCV s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part))). }
assert(Tracked:YAV h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(YdM s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya1 h h bs tx msg fence first eq_refl)|].
destruct(YfT bs tx msg fence first s h ev E Target)
as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:YlU bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcD s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:YoK s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi2c input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd
D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K
(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Join:((forall ad lo,(forall hp,Yo x hp ->lo<=w2n hp) ->
YjT x bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->
YjT y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo/\Qdr.account_snapshot x y bs tx) /\
BundleY/\ (forall origin,Yq8 origin x ->Yq8 origin y)) ->(BundleY/\Yq8 h y) /\P0 y/\Qdr.account_snapshot h y bs tx).
{ intros(Next&Old);destruct(Next addr0 low(LowAt h site x args At Lex Here)LiveX)as(Ry&Sy).
exact(conj(Still Old)(conj Ry(Yci h x y bs tx SnapX Sy))). }
apply Join;refine(YiXZ input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first(YnQ s frames)addr kb ws ev cm site args body ls rt v
D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
Lex Here En Sponge Before After _ RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre).
refine(Yi26 h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args
Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(YiXD input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd
D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order
(fun q u Reach=>All q u(Yac _ _ _ _ Reach))
Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)
(YhQ s h bs addr E Read)Ch(Yom s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)
as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_introl eq_refl));refine(YiXN Yfv input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(YnQ s frames)
D Site(Yn _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space
(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Yac _ _ _ _ Lex))))))RunY Cut _).
exact(YDm x c bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames)
Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|split;[|exact(Yjj h bs tx)];exact(YY4 s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E LiveS)].
split.
2:{ intros hp0 ww prev0 post0 H0 AA0 BB0.
destruct(live_cache_unique h ww prev0 ww post0 AA0 BB0)as(_& ->).
intros b0 len0 Min0 Size0 Bound0 Clear0;exact Clear0. }
refine(YDm s h bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames)Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.

Theorem YiXf input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yaw s ->YcB bs tx msg fence first s ev ->
lower<=clock t ->YwT lower s ev rec ->Yad s ev ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcI s p b len ->owns b len/\w2n msg+176<=w2n b) ->
Ycp s bs tx msg fence first frames ->
(forall p r,List.In(p,r)frames ->forall b len,YcI t p b len ->YcI s p b len) ->
w2n YG<=w2n bs ->
YeP s t bs tx msg fence first ->
YfC bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t.
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Back Sponge Regions.
pose proof Storage as(_&_&_&addr0&low&prior&_&R&_).
destruct(Regions(YS bs pl rows n bo arr tx log builder fence first)(proj1 L))as(more&Rt&Sub).
refine(proj2(YiXe input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 0
D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge
(Yej t bs tx msg fence first _ more Rt Sub)_(ex_intro _ prior(conj R _)))Back).
- intros;apply N.le_0_l.
- intros q H;apply N.le_0_l.
Qed.
End QcWt.

Module QcWu.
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
Import Qid QkP Qef Qb6 Qar Qet Qan QnZ QaJ QbY QaF QbM Qaj QaC QQ QbP Qai QJ Qac Qkt QlZ Qmh QHC Qia QcWt Qj1 QkC QxL QeN QaR QN QG Qru Qct Q6Z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiXg input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->Y7 x bs tx msg fence first owns ->
YaK x ev rec tail ->Ynr bs tx msg fence first x ->YoI head bs msg x ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yr5 x msg ->YrT x bs tx msg fence first ->Yaw s ->lower<=clock t ->YwT lower s ev rec ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
YeP s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcI t p b len ->YcI s p b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e&rr&aa&ak&_&_&_&L)Buf Journal Stack(regions&Owned&All)Links Time Memory Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(YfT bs tx msg fence first x s ev Eq Target)as T.
refine(YiXf input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Links T Time Memory Buf Before GapKey After Old _ Reserved0 Back Sponge Move).
exists regions;split;[exact(Ya1 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcI(Yl s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
Qed.
End QcWu.

Module QcWv.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qid QkP Qef QDI Qar QgA Qet Qan QaJ QbY QaF QbM Qaj QaC QQ QbP QsJ Qab Qkz Qai QJ Qac QtQ Qkt QcKc QcK3 QlZ QcVK QZH Qmh QHC Qia QcKv QcKe Qj1 QkC QxL QcKu QcJl QiD QeN QaR QN QG Qru Qct.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiXh input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->Yl s=Yl x ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yi4 head msg owns ->Y7 x bs tx msg fence first owns ->
YaK x ev rec tail ->Ynr bs tx msg fence first x ->YoI head bs msg x ->
YoK s ->YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yr5 x msg ->YrT x bs tx msg fence first ->Yaw s ->lower<=clock t ->YwT lower s ev rec ->
eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->
YeP s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
xinv ev rec tail l t/\Yeb s t ev rec/\
(forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets IxLive ActWarm Buf Journal Stack Owner Links Time Memory Fetch Run Move Nest X Reserved0 Old.
pose proof ActWarm as(e&rr&aa&ak&_&_&_&L).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yt7 head x bs tx msg fence first ev owns Query Rt
(Yt8 head bs msg x ev rec tail Targets Chain Missing)). }
set(builder:=BuilderKeyBuffer buf)in*.
assert(Clear:Yhzt s msg((ev,rec)::tail)).
{ intros ws it Live p r I base len Rel;exact(proj1(proj2(proj2 Old))Reserved0 ws it Live p r I base len(or_introl Rel)). }
assert(Source:Yi2a s bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))).
{ destruct Old as(Cache&Loc&High&Write).
assert(Access:QtQ.YiHK bs pl rows n bo arr tx log builder msg fence first s((ev,rec)::tail)85).
{ refine(YiHQ s _ bs pl rows n bo arr tx log buf msg fence first 85 Cache Loc(fun _=>Clear) (fun _=>Reserved0)_).
intros _;destruct Write as(address&lo&prior&BelowPrior&State&Floor&Gap0).
exists address,lo,prior;refine(conj(N.le_trans(w2n log) (w2n tx)lo ltac:(lia)BelowPrior)(conj State(conj Floor _))).
intros hp0 q Hp Ready Reg b0 len c sz Watch Seg;apply(Gap0 hp0 q Hp Ready Reg b0 len c sz);[|exact Seg].
destruct Watch as[(Rsv&p&r&I&Rel)|Cache0];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]]. }
destruct Access as[(ws&it&W&Low&Place&Case)|(_&Case)];[|exact(proj1(Case eq_refl))].
destruct(Case eq_refl)as(floor&kb&address&lo&inner&Guard&Rows).
exact(Yi2g s bs pl rows n bo arr tx log builder msg fence first ws it floor kb address lo inner _
W Low Place ltac:(lia)Rows Guard). }
pose proof(proj1 X)as Entry.
pose proof(Yi2C input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive
(YfT bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)
Sponge Before After
(Yi2d input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive Links
(YfT bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)
Journal ltac:(rewrite Run;exact Time)Source))as Duties.

refine(YiUk input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Time Memory Nest Buf Reserved0 Move
(Yi22 input ctxt s0 k lower s ev rec msg D Site U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site) (Yi2B start lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))Duties))
_).
intros p r I base len Rel watch Cell.
refine(Yhzw s lower ev rec msg watch
(Yhzu input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)
D Site ActWarm(proj1 Source)Reserved0 Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard Reserved0 p r I base len Rel)as Away.
destruct Reserved0 as(owns0&RT&Above).
destruct(Above p r I base len Rel)as(Own0&High).
exists(Y8F base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(Yd0 s bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(YcN x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
Before After eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(YfT bs tx msg fence first x s ev Eq Target)as Ta.
destruct(Yi28 input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))
as(_&kb&cm&target&_&_&Kb&_&_&PtrH&CellH&_).
exact(proj2(Yi2c input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive Links Ta U P ltac:(rewrite Run;exact Time)
(path_mapped _ _ _ _ M Site)Journal Source
h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z
(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QcWv.

Module QcWw.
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
Import QkP QcM Qol QfJ QEl QY QaC Qmt Qia Qfy QhF QaR QN Qaq Qas Qaz Qa5 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YiXi {F}(s t:state 64 F)bs tx msg:=
forall ws item,YaC s ws item ->Ycd s ws bs ->Ytb bs tx msg item ->
YaC t ws item/\Ycd t ws bs.

Definition YiXj {F}(s:state 64 F)bs tx log msg fence first a:=
(exists owns b len,Y7 s bs tx msg fence first owns/\
owns b len/\w2n(YE bs)+64<=w2n b/\
YU log YJ b len/\YB b len a).

Definition YiXk {F}(s:state 64 F)bs tx log msg fence first a:=
(exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
w2n ws<=w2n a/\w2n a+8<=w2n bs) \/
YiXj s bs tx log msg fence first a.

 
Theorem watched_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
YeP s t bs tx msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YiXk s bs tx log msg fence first a ->memory t a=memory s a) ->
YiXi s t bs tx msg.
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&_)Move G Dom Byte Keep w q C _ _.
destruct(live_cache_unique s ws item w q Cache C)as(-> & ->).
destruct(Move _ Tables)as(more&Rt&Sub).
destruct Rt as(stop&_&_&_&Pt&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
specialize(Loc _ _ Cache).
pose proof(Yk2 s _ bs _ Cache Place)as(_&Span).
destruct Cache as(hp&H&A&Max&Low&R).
pose proof R as(Bind& (_&Slot) &_&Room&Ready).
split.
- assert(Frame:YbU t hp ws item).
{ refine(Yis s t hp hp ws item R(N.le_refl _)G Dom Byte _).
intros b len addr Seg Cell;apply Keep.
destruct Seg as[(-> & ->)|Seg].
- left;exists ws;split;[exact Bind|unfold YB in Cell;lia].
- destruct(proj1(Gaps b len Seg))as[Below|Above].
+pose proof(YtL _ _ _ Ready _ _ Seg).
left;exists ws;split;[exact Bind|unfold YB in Cell;lia].
+right;eexists;exists b,len;exact(conj Tables(conj(or_intror(or_intror Seg))(conj Above(conj(Loc b len Seg)Cell)))). }
exists stop;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct Frame as(B&WordAt&Size&Old&Base&Width&Wide&Min&Ak&An&Ao&End&Shape).
do 11(split;[assumption|]);split;[|exact Shape].
assert(Last:more(array_order(table_arrays_at item)) ((YcZ(table_arrays_at item)+1)*8)).
{ apply Sub;right;right;right;right;right;split;reflexivity. }
exact(proj2(proj2(Bounds _ _ Last))).
- destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrg s t ws bs l u tab P S);[now rewrite E|].
intros addr Lo Hi;apply Keep;left;exists ws;split;[exact Bind|lia].
Qed.
End QcWw.

Module QcWx.
Import Qfb.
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
Import QbMS QDI QbNQ QY Qkv QGW QAT QGa QrP QaJ Qap QwN QEe QaC QQ Qab Qcg QJ Qag QxL QN QG Qct QaQ Qee QkP QcUs Qia Qfy QcM QhF QeN Qkm Qar Qet QbP Qb3 QgA QcJX Qaz Qaq QcWw QZH Qah Qir QnZ Q6Z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YiXl input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya3 s ev rec ->
Yaw s ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->
Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\
(forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ylp input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=fun y:state 64 HostMemory.HostMemory=>forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory s a).
assert(Keep:forall x y,YSY x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y _ Mem Old ws Bind a L U;rewrite Mem;[exact(Old ws Bind a L U)|].
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya3 t ev rec).
2:{ exact(conj(proj1 Result)(proj1(proj2 Result))). }
refine(Y7P Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhZ s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yfzn start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M Hit Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)
as(Ry&_&Same&St).
split;[exact Ry|split;[|exact St]].
intros ws Bind a L U;rewrite Same;[now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s)|].
pose proof(proj2(Yhxq input ctxt s0 k s ws kb D Site Bind Key)).
pose proof(proj1 Order).
split;[right;lia|split;[left;lia|split;[lia|]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Theorem YiXm input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
w2n log+YJ<=w2n tx ->Yaw s ->
eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->
YeP s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcI t p b len ->YcI s p b len) ->
(forall a,YiXj s bs tx log msg fence first a ->memory t a=memory s a) ->
YfC bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start M Site After Links Fetch Run Move Nest X Reserved0 Old Back High.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcD s ev rec(proj1 X))as Low.
refine(YiTI s t bs pl rows n bo arr tx log buf msg fence first _ _
Old _ Move _ _).
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(watched_cache s t bs pl rows n bo arr tx log buf msg fence first _ Old Move _ Dom Byte _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YA,s)
(proj1(path_mapped _ _ _ _ M Site))eq_refl _ _ Run).
+intros a[(ws&Bind&L&U)|Above];[|exact(High a Above)].
destruct Old as(_&_&_&address&lo&prior&_&R&Fl&_).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(items&Prev&_).
exact(proj2(YiXl input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links Prev Fetch Run)ws Bind a L U).
- intros address lo items R.
exact(proj1(YiXl input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)
msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links R Fetch Run)).
- intros _ p r I b len Part;split;[exact Reserved0|exists p,r;exact(conj I(Back p r I b len Part))].
Qed.
End QcWx.

Module QuE.
Import QoY Qdr QQ2.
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
Import Qir QZ6 QDo QOu Qw3 Q1S QbMS QDI Qar QT Qah QU QRn QeZ Qf4 Qce QrP QaJ QbF Qap QaF QaC QaU QQ Qbm Qab QaE Qcg Qao QJ QaV Qac Qoy Qiu QN Qas QGL QbEt Qa2 Qat Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Local Abbreviation Step:=(@YzP F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Abbreviation Same:=(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After).
Definition YiXn(x:state 64 F):=Step x/\account_snapshot s x bs tx.
Lemma YiXo(x y:state 64 F):Yl y=Yl x ->YiXn x ->YiXn y.
Proof.
intros E(Sx&Snap);exact(conj(Same x y E Sx)(YdZ s x y bs tx E Snap)).
Qed.
Lemma YiXp(x y:state 64 F):
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
YiXn x ->account_snapshot s y bs tx.
Proof.
intros D B Keep(((prior& (rn&_&_&_&_&RM&_) &_) &_) &Snap).
refine(Yci s x y bs tx Snap
(Y5o x y bs pl rows n bo arr tx log builder msg fence first _ RM(fun _ _ W=>W)D B _)).
intros a _ End _ _;exact(Keep a End).
Qed.

Definition YiXq main(start:state 64 F)lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YMe ->lreach opcode h site x ->YN site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z/\account_snapshot x z bs tx.

Theorem tracked_return main(start t:state 64 F)lower ev rec:
mapped start ->Ya3 s ev rec ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->Step s ->YiXq main start lower ->
evaluate(YA,s)=(None,t) ->YiXn t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,y) ->Yaf r ->YiXn y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgRR h y ev YiXn r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Data Inv;split.
+exact(YiU4 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z Data(proj1 Inv)).
+destruct Data as(_&D&B&W);exact(YiXp x z D B W Inv).
- intros site f args x p ls rt v z Name At Here(Px&Snap)Call0 Eval Time0.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px Call0 Eval Time0)as(Post&Next).
exact(conj Post(Yci s x z bs tx Snap Next)).
- exact(YiXo s h Eq(conj Seed(Yjj s bs tx))). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yfax)by(right;now left).
set(Q:=fun y:state 64 F=>YiXn y/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y).
set(en:=Ya0 s(n2w op)).
pose proof(YiO main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(YiXo x y SF W)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(YuA op))h ->
Yl h=Yl s ->evaluate(Yh(YuA op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(YuA op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(YuA op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(Yzw main start en z op _ _ ret(YTN op Kind) (YTM op Kind)(proj1 M)Hop Dispatch Run)
as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(Yzv main start en z op _ _ exn(YTN op Kind) (YTM op Kind)(proj1 M)Hop Dispatch Run)
as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(YiXo z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ytt entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(YiXo last t Fin).
pose proof(YiXo z entry eq_refl Qz)as Entry.
split;[|exact(YiXp entry last Dom Be(fun a End=>Words a ltac:(lia))Entry)].
destruct Entry as((Rows&Place&Cache) &_).
split.
+apply(Yfx1 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last Ymy _ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ymy,entry)(proj1 Mz)_ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros;apply Words;lia.
+split.
{ refine(Yhb entry last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia. }
refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
*intros key I;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros;apply Words;lia.
Qed.
End Layout.
End QuE.

Module QcWy.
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
Import QkP QcM QbkY Q1S Qfn Qar Qet QAZ QrP QnZ QbY QqH QbP QcVG Q7N Qpu QlZ QHC Qia QyB QhH QmS Qaq Qas Qad Q6Z.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiXr(s t:S)ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb:
let frames:=(ev,rec)::tail in let builder:=BuilderKeyBuffer buf in
YaK s ev rec tail ->nested_frames root stack frames ->
xinv ev rec tail l s ->Yo s hp ->
Yr5 s msg ->YrT s bs tx msg fence first ->Yt6 s ->
YeP s t bs tx msg fence first ->
Yguq s t bs tx msg fence first ev hp ->
rj_inv s ev rec tail l bs tx msg fence first t ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames) ->
(forall item address inner,
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall q,List.In q inner ->Yav(fun b len=>YnQ s frames b len \/YnP ws item b len)q) ->
(forall b len,YnQ s frames b len ->forall c k,YZ item c k ->YU b len c k) ->
Yoh t ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner) ->
YfC bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t.
Proof.
intros frames builder C N X Ptr Floor Owner Order Move Headers Post
(_&item&address&inner&Pl&Gaps&Loc&High&Rows&Sep)Step.
destruct(Step item address inner Pl Rows Sep High)as(Pt&Next).
split.
2:{ refine(YiTG s t ws item item(proj1(proj2 Pl)) (proj1(proj2 Pt))_).
intros base Top b len _ _ _ Clear;exact Clear. }
destruct(YiUZ s t ev rec tail l root stack bs tx msg fence first hp C N X Ptr Floor Owner Order Move Headers Post)
as(_& (owns&R&All) &_).
pose proof X as(_& (_&Tl&_) &_).
destruct Post as(Xt&_&Obs).
pose proof(proj1(proj1 Xt))as St.
pose proof(YiLY s t ev rec tail root stack C N St Obs)as Ct.
destruct Headers as(Del&Log).
assert(Back:forall b len,YcI t ev b len ->
YcI s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
assert(Old:YMz s(fun b len=>YnQ s frames b len \/w2n hp<=w2n b)).
{ intros e r rest Ch p v I b len Item;left;exact(YiLX s ev rec tail C e r rest Ch p v I b len Item). }
assert(Carry:YMz t(fun b len=>YnQ s frames b len \/w2n hp<=w2n b)).
{ refine(Yi1W s t ev rec tail root stack _ C N Tl Old St Obs _).
intros b len P;destruct(Back b len P)as[A|Fresh];[left;exists ev,rec;split;[left;reflexivity|exact A]|now right]. }
refine(YiLa t bs pl rows n bo arr tx log buf msg fence first frames ws kb(YnQ t frames)_ _).
2:{ intros p r I b len P;exists p,r;auto. }
split.
{ refine(Yej t bs tx msg fence first _ owns R _).
intros b len(p&r&I&P);exact(All ev rec tail Ct p r I b len P). }
exists item,address,inner;refine(conj Pt(conj Gaps(conj Loc(conj _(conj Next _))))).
- intros b len(p&r&I&P)c k Seg.
destruct(Carry ev rec tail Ct p r I b len P)as[A|Fresh];[exact(High b len A c k Seg)|right].
pose proof(proj1(proj2 Pl))as(h&H&_&_&Min&Ready).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(N.le_trans _ _ _(proj2(proj2(YkU s hp ws item Min Ready c k(or_intror Seg))))Fresh).
- intros q I b len c k[ (p&r&Hit&P)|Watch]Seg;[|exact(Sep q I b len c k(or_intror Watch)Seg)].
destruct(Carry ev rec tail Ct p r Hit b len P)as[A|Fresh];[exact(Sep q I b len c k(or_introl A)Seg)|right].
destruct Rows as(_& (_&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner q Ext I h old fresh warm Lay))as Rq.
pose proof(proj1 Lay)as H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(N.le_trans _ _ _(YPB s hp q c k Rq Seg)Fresh).
Qed.
End QcWy.

Module QcWz.
Import QcTe Qdr QZ QY.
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
Import QcM QbkQ QbS7 Qw3 QHg QEl Qar QnZ QaC QkU Qd5 QoY QeN QaI QmS QaR QN Qaq Qas Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Lemma YiXs {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Ygl x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
memaddrs t=memaddrs x ->be t=be x ->
(forall a,Y7z bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a) ->
account_snapshot x t bs tx.
Proof.
intros(_&_&_&BT&_&_&_&_&_&_&Bl&_&_&Gr&_)Dom Byte Keep.
refine(YiPa x t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yj;apply Keep;left;left.
unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Gr row InGroup))|].
intros b len a Part Cell;apply Keep;left;right;right;right;exists row,b,len;auto.
Qed.

 
Theorem YiXt {F}(s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L
(X:word 64->N->Prop)cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=@YzP F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
w2n log+YJ<=w2n tx ->
(forall q,List.In q L ->Yav(YcI s ev)q) ->
(forall b len,YcI s ev b len ->forall c k,YZ item c k ->YU b len c k) ->
Step x ->Yo x cursor ->Yo t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->YcI s ev base len/\w2n msg+176<=w2n base/\
exists owns,Y7 x bs tx msg fence first owns/\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->Step t/\account_snapshot x t bs tx.
Proof.
intros builder Step After SepRows SepCache(Rows&Placed&Cache)Ptr Pt Al Span Dom Byte Keys Owned Frame.
destruct(Yk2 x ws bs item(proj1 Cache)Placed)as(Base&Woff).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yo in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,Y7z bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Ys0 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YB in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YB in J;lia].
destruct(YfIY x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybe x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y0U x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y0U x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y0U x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split;[|exact(YiXs x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(Ygui x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold Y7z,Yh9;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YPB x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
apply Frame;[unfold YB in Cell;lia|].
intros d size Hit.
pose proof(SepRows r I d size b len(proj1(Owned d size Hit))Seg)as Clear.
unfold YU in Clear;unfold YB in Cell;lia.
- split.
{ apply(Yhb x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a _ Low;apply Frame;[lia|];intros b k U;destruct(Owned b k U)as(_&Above&_);lia. }
split.
+
pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yo in Hp,H0;rewrite Hp in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yis x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*apply Keys;cbn;tauto.
*intros base len a R W.
destruct(YkU x hp ws item Low C0 base len R)as(_&_&End).
unfold YB in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc&Above&_).
destruct R as[(-> & ->)|Seg].
-- lia.
-- pose proof(SepCache d size Alloc base len Seg)as Away;unfold YU in Away;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YqN x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcWz.

Module QcX0.
Import Qdr.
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
Import QbXP QbYM Qbjy QDo Qb6 QdZ Qcv QY QT Qa3 QDa Qce QnZ Qap QfN QaF QaC QAA QQ Qih Qab Qbn Qao QJ QoY QcWz QeN Qkm QN Qaq Qas Qib Qa2 Qc0 QhR Qad Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YiXu {F}(s h x t:state 64 F)pl rows n bo arr log buf address lo kb ws item L ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=@YzP F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall q,List.In q L ->Yav(YcI s ev)q) ->
(forall b len,YcI s ev b len ->forall c k,YZ item c k ->YU b len c k) ->
Yb6 s x bs tx msg fence first ->Q x ->
mapped h ->YF h ev ->YH ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Yct s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,YxS s tab ev a ->memory x a=memory s a) ->
Ygd x ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Q t/\account_snapshot x t bs tx.
Proof.
intros Q Before After SepRows SepCache Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)
Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpC _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvP At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YZ7 _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfB _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdZ.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygk 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycf x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFU s x y tx msg Step(YMc x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yo y cursor)by exact P.
destruct(YGk(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYn y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(FromY:Q t/\account_snapshot y t bs tx).
2:{ exact(conj(proj1 FromY)(Yci x y t bs tx
(YdZ x x y bs tx eq_refl(Yjj x bs tx))(proj2 FromY))). }
refine(YiXt s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L(Yev s ev)cursor top
After SepRows SepCache(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y eq_refl Old)
Py Pt Al(conj More Cap)D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+exact(YbG _ _(Ybx(strlit "journal_n")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "journal")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "journal_cap")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbG _ _(Ybx(strlit "ws")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya1 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(Ygtn s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End QcX0.

Module QcX1.
Import QcV3 Qdr QQ2 QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qbg QjA QbXh QbTe Qiz Qar QT QU Qan QaJ QZ Qaj QaC QgL QQ QbT QbP Qab Qai Qao QJ Qcd QoY QRU Qaa QN Qa2 QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YiXv input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\Qdr.account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfZ x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
destruct(YiTx input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_introl(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgJe input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiTb input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Yci en x _ bs tx
(YdZ en en x bs tx eq_refl(Yjj en bs tx))_).
refine(Yci x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(YdZ y last st bs tx eq_refl _)end.
refine(Y5o y _ bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(YiU4 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem YiXw input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\Qdr.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YST h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YiXv input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w ws item items
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout
(Yim x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl(conj Hi Fit) (YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Run)as(Z&Snap).
exact(conj Z(Yci x y z bs tx
(YdZ x x y bs tx eq_refl(Yjj x bs tx))Snap)).
Qed.
End QcX1.

Module QcX2.
Import Qdr QVt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QjA Qhh QbhH QHK Qef Qb6 Qiz Qar QT QU Qan QaJ Qaj QaC QgL QQ Qa8 QsN QnT Qab Qai Qao QJ Qcd Qac QoY QWg Qnx Qaa QN Qa2 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YiXx input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->YcB bs tx msg fence first o ev ->Yaj bs tx ->
lreach opcode h site x ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\Qdr.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YgpA input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yim x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
destruct(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rows&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Mode:account_key_phase true y tx key/\ YeS y bs key \/
Ye2 y tx 8 20 key/\Ye2 y bs 72 20 key).
{ destruct Key as[Sep|New].
- assert(Mode:Yd5 y bs tx key).
{ destruct Sep as[Low|Hi];[exact(YoN y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
left;exact(YfZ y bs tx key(proj2(proj2 I))Mode).
- right;exact(Yk3 y bs tx msg fence first key
(Yb9 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
destruct(YiTd input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v ws item kb
D M0 Sys Path U P(conj Cache Rows)Before After Sponge Work Mode A Run Bound)as(Next&Live).
split;[exact(conj Live Next)|].
refine(Yci x y z bs tx
(YdZ x x y bs tx eq_refl(Yjj x bs tx))_).
refine(YiTn input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Run Bound Sponge I key _ A).
destruct Key as[Sep|NewKey];[now left|right].
exact(Yb9 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)NewKey).
Qed.
End QcX2.

Module QcX3.
Import Qdr QcVn.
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
Import QjA QbXh QbVJ QbVD Qar QY QT QU QcA QZ QaC QQ QbP Qab Qao QJ QoY Qmc QN Qas Qa2 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(items:list table_instance).
Local Abbreviation Step:=(@YzP F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

Lemma YiXy(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z/\Qdr.account_snapshot x z bs tx.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yf6 o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj y msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
destruct(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rs&Cs).
split.
2:{ exact(Yci x y z bs tx
(YdZ x x y bs tx eq_refl(Yjj x bs tx))
(YiVz y z ev bs pl rows n bo arr tx log builder msg fence first a _ v
Fr RM Mx Act S168 S152 Key Run)). }
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before After Rs).
- exact(YgME y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v
Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End QcX3.

Module QMb.
Import QuE Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA Qef Qar QT Qan QaJ QaC QQ Qa8 Qab Qai Qao QJ Qcd Qac QcX1 QoY QcX2 QcX3 QN Qas Qa2 QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Cases.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb ws:word 64)
(item:table_instance)(items:list table_instance).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Definition YiXz lower f:Prop:=
forall h site args x body ls rt v z,reached YA s opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z/\account_snapshot x z bs tx.

Theorem YiY0 input ctxt s0 k root stack ev rec tail l a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
mapped s ->Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->
YiXz lower(strlit "move_ether") ->
YiXz lower(strlit "emit_transfer_log") ->
YiXz lower(strlit "htab_set") ->
YiXq s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items YA s lower.
Proof.
intros D start Sys U P Floor Before After Cache M B Loc Order Move Emit Del.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YiXy s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YiXw input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old).
- exact(YiXx input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Move h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Del h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Cases.
End QMb.

Module QcX4.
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
Import QjA QbYJ QDo QbYI QbkM QbXZ QbhQ QbhS Qef Qb6 QHg QbhY Qiz Qar QY QT Qah Qce Qan QnZ QaJ QfN QaF Qaj QcL4 QaC QQ Qa8 QbP Qab Qai QJ QcX0 QMb Qaa QmS QN Qaq QdF Qas Qa2 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiY1 input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjH s bs tx msg fence first ev ->
(forall q,List.In q items ->Yav(YcI s ev)q) ->
(forall b len,YcI s ev b len ->forall c k,YZ item c k ->YU b len c k) ->
reached QG.entry_call boot main s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YiXz s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "htab_set").
Proof.
intros D boot main builder Log SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb6 s x bs tx msg fence first).
{ refine(YgTw h x site args(fun u=>Yb6 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(YiS u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygud input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJv input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.

exact(Ygpk input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeL s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi33 input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YZN input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YiXu s h x z pl rows n bo arr log buf address lo kb ws item items ev rec tail bs tx msg fence first hp site args body ls rt v
Before After SepRows SepCache Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QcX4.

Module QcX5.
Import QcWz Qdr.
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
Import HostMemory.
Import Qir QcM QbXM QbWR QbkP QbkQ QbkN QbWT QbS7 Qw3 QHg Qbgt QEl Qar QY QT Qah Qa3 QnZ Qap QfN QaF QaC Qd5 QQ Qab QJ QoY QmS QN Qaq Qas QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Theorem YiY2 input ctxt s0 k(s:state 64 HostMemory.HostMemory)x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH ev ->YF s ev ->YF x ev ->Yct s ev rec ->
Yj s ev 88=panSem.Word l ->YgR3 s x ev ->
w2n log+YJ<=w2n tx ->
YjH s bs tx msg fence first ev ->
(forall q,List.In q L ->Yav((YcI s ev))q) ->
(forall b len,(YcI s ev)b len ->forall c k,YZ item c k ->YU b len c k) ->
YZF s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t/\account_snapshot x t bs tx.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Res SepRows SepCache Pres(Rows&Placed&Cache)Run.
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgOV x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(YbG _ _(Ybx(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(YbG _ _(Ybx(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y7z bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Yguh input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After Res(Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
destruct(Yk2 x ws bs item Cx Placed)as(Base&Off).
assert(Older:forall a,w2n a+8<=w2n hp ->
(forall data cap,Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->(YcI s ev)data(8*cap) ->
w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->
memory t a=memory x a).
{ intros a Low Away.
refine(YYS input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim Low _ Run).
refine(Ygue s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size Small Heap.
apply(Away data cap Data Size Small Heap);right;exists l,cap;auto 8. }
assert(Band:forall a,w2n a+8<=w2n bs ->memory t a=memory x a).
{ intros a Low;pose proof Lay as(_&_&_&_&_&_&MF&FH&_).
apply Older;[lia|];intros data cap Data Size Small Heap _.
destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia. }
split;[|exact(YiXs x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(Ygui x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;destruct I as[<-|[<-|[<-|[]]]].
*exact(YbG _ _(Ybx(strlit "journal_n")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbG _ _(Ybx(strlit "journal")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbG _ _(Ybx(strlit "journal_cap")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold Y7z,Yh9;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YPB x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
unfold YB in Cell;apply Older;[lia|].
intros data cap _ _ _ _ Chain.
pose proof(SepRows r I data(8*cap)b len Chain Seg)as Away;unfold YU in Away;lia.
- split;[apply(Yhb x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;auto|].
split.
+pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yo in H,H0;rewrite H in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yis x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_emit_transfer_log,x)(proj1 Mx)eq_refl _ _ Run).
*intros base len a R W.
pose proof(YkU x hp ws item Low C0 base len R)as(_&_&End).
unfold YB in W;destruct R as[(-> & ->)|Seg];[apply Band;lia|].
apply Older;[lia|];intros data cap _ _ _ _ Chain.
pose proof(SepCache data(8*cap)Chain base len Seg)as Away;unfold YU in Away;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YqN x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcX5.

Module QcX6.
Import Qdr.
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
Import QjA QDo QbYI QbkM QbXZ QbhQ Qef Qb6 QHg Qiz Qar QY QT Qah Qce Qan QnZ QaJ QfN QaF Qaj QaC QQ Qa8 QbP Qab Qai QJ QoY QMb QcX5 Qaa QN Qaq QdF Qas Qa2 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiY3 input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
YjH s bs tx msg fence first ev ->
(forall q,List.In q items ->Yav(YcI s ev)q) ->
(forall b len,YcI s ev b len ->forall c k,YZ item c k ->YU b len c k) ->
reached QG.entry_call boot main s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YiXz s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "emit_transfer_log").
Proof.
intros D boot main builder Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root YA s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJv input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.

pose proof(Ygud input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCw h x site args At Here))as Rel.
assert(FromY:(@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items)z/\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Yci x y z bs tx
(YdZ x x y bs tx eq_refl(Yjj x bs tx))(proj2 FromY))). }
refine(YiY2 input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Res SepRows SepCache _
(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Call).
intros _ owns Rt;exact(Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End QcX6.

Module Q51.
Import Qab QcVk Qdr QcUy QlS Qaq QaQ Qas Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QbN6 Qjg QOu QbMu QY QT QbLd Qb06 QU Qax QdI QrP Qain QaC QQ Qa8 Qdv Qe8 QdW Qaf Qao QacM QJ QbLb Qag QN QdF Qaz QbLi Qby Qam QB9.
Open Scope N_scope.

Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yuk:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdv.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP Yi(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yuk,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.


Lemma Y6d {F}(s t:state 64 F)bs tx:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->account_snapshot s t bs tx.
Proof.
intros Mem Dom Byte;split.
- intros spec I z h br R Name Keep;split.
+unfold Yj;rewrite Mem;exact Name.
+intros b len a Part Cell;rewrite Mem;exact(Keep b len a Part Cell).
- intros X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+refine(Yly t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl
(eq_sym Dom) (eq_sym Byte)_).
intros;now rewrite Mem.
+unfold Yj in Slot;now rewrite Mem in Slot.
Qed.

Theorem YiY4 {F}(en caller:state 64 F)
bs pl rows n bo arr tx log builder msg fence first:
mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
reached clear_storage en YH5 caller ->
account_snapshot en caller bs tx.
Proof.
intros Map(Ready&Reads&Floor&Linked)Order Key High After At.
set(P:=fun s=>account_snapshot en s bs tx).
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Snap.
exact(Yci en s t bs tx Snap(Y6d s t bs tx(f_equal fst Data)Dom Byte)). }
assert(Seed:P en)by exact(Yjj en bs tx).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YH5=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydcc clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en YH5 caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydk _(@YbQ F 10)p Good s t r
(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbQ F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcF s t(strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YS9 en s p(strlit "htab_set")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables&Indexes&Ordered&Links&_).
pose proof(Yel s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Y0H en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
refine(Yci en z t bs tx(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YiTh z t bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 24 52 56 32)tab ret(proj1 Tz)ltac:(right;right;now left)Field
(path_mapped _ _ _ _ Map Entered)T _).
left;exists key,(n2w 1);exact(conj K(conj V Run)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcF s t(strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yai s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yuk z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym3 en z clear_storage Yuk
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(Yjp z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(YS9 en s p(strlit "sk_make")xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
refine(Yci en s t bs tx Live _).
exact(YiVt s t bs pl rows n bo arr tx log builder msg fence first
(proj1 Order)ltac:(lia)Names Domain Byte Words(proj1 Init)).
Qed.
End Q51.

Module QcX7.
Import Q51 QcVj Qb2w QaR QaW Qae.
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
Import QaA QbaW Qar QY QT QU QrP QZ QaC QQ Qab QJ QcTe QcUy Qdr QbL0 QiX Qbj QaI QN Qaq QG Qaz QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiY5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first rowfloor kbuf address lo L tab key ret:
mapped s ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address builder msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M(prior& (rn&N&_&D&_&R&_) &_)Before After Slot T K Run.
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YfsW(Yh guestFn_jdel)s s t hp log tab key rn ret M H Lim Fit J Cap T K N
(reached_root _ _)Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y6d s t bs tx(f_equal fst Same)Dom Byte). }
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:Y7 en bs tx msg fence first owns).
{ refine(YU4 s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 32=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Yci s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdZ en fin t bs tx Ft _).
refine(YiTh en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 32 20 24 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
now right.
Qed.
End QcX7.

Module QcX8.
Import Q51 QcX7 Qdr.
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
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).



 
Theorem YiY6 start u t ret L ws item kb:
mapped start ->reached QG.entry_call start clear_storage u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
YtM log L item ->
Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->
account_snapshot u t bs tx.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall a b:S,Yy b=Yy a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra&Ca);split.
- refine(YyO a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfyS a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yfuj u t ret(proj1 Map)Run)
as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Y6d u t bs tx(f_equal fst Early)Domain Byte).
- assert(Pre:P caller).
{ refine(YguR u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb
Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(YguQ x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv
(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yy _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz&Cz).
pose proof(YiY4 u caller bs pl rows n bo arr tx log builder msg fence first
Map Init Order Key KeyGap After At)as Scan.
refine(YdZ u last t bs tx Exit _).
refine(Yci u z last bs tx(YdZ u caller z bs tx Entry Scan)_).
pose proof Init as(Ready&Reads&Floor&Links).
destruct(YS9 u caller YH5(strlit "jdel")Y6f
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
pose proof(Yel caller z _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)
(conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YW7 u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)
as(tab&addr&_&Slot&T&K).
rewrite<-Eq in Slot.
exact(YiY5 z last bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L tab addr value
(path_mapped _ _ _ _ M Path)Rz Before After Slot T K Eval).
Qed.
End Loss.
End QcX8.

Module QcX9.
Import QcVj Qb2w QaR QaW Qae.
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
Import QaA QbaW Qar QY QT QU QrP QZ QaC QQ Qab QJ QcTe QcUy Qdr QbL0 QiX Qbj QaI QN Qaq QG Qaz QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiY7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YDf(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V
(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:Y7 en bs tx msg fence first owns).
{ refine(YU4 s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be
(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yj en tx 16=Word tab).
{ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Yci s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdZ en fin t bs tx Ft _).
refine(YiTh en fin bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 16 20 24 32)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
left;exists key,value;auto.
Qed.
End QcX9.

Module QcXA.
Import QFr Q51 QcX9 Qdr.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbg QZ6 Qjg QbYa Qhh QJk QbeW Qef QDI QbNA QKq QY QT QEP QbLe QU QrP QaC QQ Qa8 Qab QGU QJ QeI Qac Qag Qeu QbLk QbLj QaI QJI QN Qas QG Qaz Qby QaQ Qad Qee QlF QaW QB9 QDX Qm5 QmE QbkA.
Open Scope N_scope.


Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader.



Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiY8(start en t:S)floor kbuf address lo L ws item kb
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x:S=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let Cache:=fun x:S=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached QG.entry_call start commit en ->
88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->
YtM log L item ->
Rows en ->Cache en ->
(forall u v value,reached commit en clear_storage u ->
R u ->YbW u bs tx ->YbY u tx ->
(forall spec,List.In spec tx_rows ->YfW u tx spec) ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
account_snapshot u v bs tx/\Rows v/\Cache v) ->
mapped en ->R en ->YbW en bs tx ->YbY en tx ->
(forall spec,List.In spec tx_rows ->YfW en tx spec) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya en(strlit "addr")ca ->(YcL bs ca \/YiF en bs tx msg fence first ca) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
account_snapshot en t bs tx/\Rows t/\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>account_snapshot en st bs tx/\R st/\YbW st bs tx/\YbY st tx/\
(forall spec,List.In spec tx_rows ->YfW st tx spec) /\
(YcL bs ca \/YiF st bs tx msg fence first ca) /\Rows st/\Cache st).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Snap&Tables&Indexes&Ordered&Linked&Read&Ru&Cu);split.
{ exact(Yci en u v bs tx Snap(Y6d u v bs tx(f_equal fst Data)Dom Byte)). }
split.
- exact(YzE u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEj u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhD u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YA6 u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(Yqh u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(YuP u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yww u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:Yxc commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Snap&Tables&Indexes&Ordered&Linked&Read&Ru&Cu).
pose proof(Ym3 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)))
by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Ygu6 start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca
M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split.
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyE en u tx Code Visit Ts)as(tab&k&val&_&Slot&T&Arg&V).
exact(Yci en u v bs tx Snap
(YiY7 u v bs pl rows n bo arr tx log builder msg fence first tab k val value
(path_mapped _ _ _ _ Map Visit)Tables Before After J C Slot T Arg V Eval)). }
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->
reached jset u(Yh guestFn_htab_set)z ->
Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybe z hp row ->
Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YMI z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yx1 en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(Yfub en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)
as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+destruct(YguI en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)
as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(Yqh u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y3O u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)as(Step&Layout).
split;[exact(Yci en u v bs tx Snap Step)|].
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact Layout].
destruct Read as[Sep|Created];[now left|right].
refine(Yqh u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgUR u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(YZV en t ret P Code Same Writers Run
(conj(Yjj en bs tx)(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0))))))))as(Sn&_&_&_&_&_&Result).
exact(conj Sn Result).
Qed.
End QcXA.

Module QcXB.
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
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first).


Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).



Theorem YiY9 start u t ret ca L ws item kb:
mapped start ->reached QG.entry_call start commit u ->
88<=w2n ws ->w2n ws+40<=w2n bs ->
YtM log L item ->
Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->
Rows L u ->Cache ws item kb u ->
Ya u(strlit "addr")ca ->(YcL bs ca \/YiF u bs tx msg fence first ca) ->
evaluate(commit,u)=(Some(panSem.Return ret),t) ->
account_snapshot u t bs tx/\Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read Run.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(YiY8 start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca
M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
split.
- exact(YiY6 bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
- exact(YguS bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(Yn _ _ _ _ _ _ Visit Site)
Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
Qed.

End Loss.
End QcXB.

Module QcXC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.

Import QT Qah QaT Qa9 QlK QOL Qs5 Qbk QdE QcB Qaf QJ Qaa Qjb QN QG Qh8.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Theorem YiYA input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_move_ether)sys ->
reached(Yh guestFn_move_ether)sys p u ->
FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Safe).
destruct(Yfm _ _ _ Closed _ _ _ _ C Safe move_initialized Root)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _
(YP _ _ C _ _ Visit)Stable Route)).
exact(Y20 input ctxt s0 k st D Visit).
Qed.
End QcXC.

Module QN8.
Import QVt QcXB Q51 QQ2 Qdr QaI.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import Qjl QbkG QbkH QDX Qbex QRD Qw3 QbYZ QCe Qb6 QZF Q7M QbkJ QKq QEl Qar QT QCB QU QcR Qan Qaj Qu4 Qm5 QaC QgL QQ QbT Qa8 Qe8 QsN QnT Qab Qai QdW Qaf QJ Qcd QoY QWg QcXC Qnx Qaa QN QdF QG QmE QcHw Qaz Qby Qad Qam QB9 QbLm Q1R.
Open Scope N_scope.

Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Theorem YiYB input ctxt initial k ws item L en fin value lower buf address lo kb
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
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiF en bs tx msg fence first sender) ->
(YcL bs recipient \/YiF en bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Step fin/\account_snapshot en fin bs tx.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Yb6 en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yow tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
refine(proj1(_:P fin)).
apply(YguZ en fin P value M(conj(conj Initial(Yjj en bs tx))(conj Live(fun X V=>V))));[| | | | |exact Whole].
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
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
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
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))).
Qed.

Theorem YiYC input ctxt initial k ws item L en fin value lower buf address lo kb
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
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YG<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/YiF en bs tx msg fence first sender) ->
(YcL bs recipient \/YiF en bs tx msg fence first recipient) ->
Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Step fin.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
exact(proj1(YiYB input ctxt initial k ws item L en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient D Root Work Gap High Initial Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap)).
Qed.
End QN8.

Module QcXD.
Import Qdr.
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
Import QEh QjA QDX QB2 QOL QOk Qef Qb6 Qiz QgZ QeE Qar QT Qah QU Qau Qan QaJ QaT Qaj Qa9 Qm5 QaC QxE Qca Qbk QQ Qa8 Qab Qai Qc8 Qaf Qs5 QJ Qcd Qag QoY QMb QN8 Qaa QN QdF Qa2 QG Qaz Qby QJk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiYD input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys move en ->
Ya9 start ws ->YtM log items item ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
Step en ->Step t/\account_snapshot en t bs tx.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(YiYB input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YKX _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem YiYE input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let Step:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
Ya9 boot ws ->YtM log items item ->
reached QG.entry_call boot main s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
YiXz s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "move_ether").
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydj opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(FromY:Step z/\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Yci x y z bs tx
(YdZ x x y bs tx eq_refl(Yjj x bs tx))(proj2 FromY))). }
exact(YiYD input ctxt initial k s ws item items address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound
(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgK x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QcXD.

Module QvG.
Import QuE Qdr.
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
Import QjA QcM QDX Qef QHg Qar Qb8 Qet QnZ QaJ QbY QbM Qaj QaC QjT Qrk QQ QbP Qab Qai QJ Qcd QcX4 QcX6 QoY QcXD QMb QeN QN Qaq QdF Qas QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiYF input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->
Ybg s ev msg ->YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YjH s bs tx msg fence first ev ->
Ya9 start ws ->
(forall c k,YZ item c k ->YU log YJ c k) ->
(forall q,List.In q inner ->Yav(fun b len=>YcI s ev b len \/YnP ws item b len)q) ->
(forall b len,YcI s ev b len ->forall c k,YZ item c k ->YU b len c k) ->
YiXq s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner YA s lower.
Proof.
intros builder D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal
(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(_&_& (Startup&_&Access&_) &_) &
_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
assert(Gap:YtM log inner item).
{ intros b0 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
assert(SepRows:forall q,List.In q inner ->Yav(YcI s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size(or_introl A)). }
refine(YiY0 s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner
input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(YiYE input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiY3 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiY1 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.

Theorem YiYG input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->
Ybg s ev msg ->YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YjH s bs tx msg fence first ev ->
Ya9 start ws ->
(forall c k,YZ item c k ->YU log YJ c k) ->
(forall q,List.In q inner ->Yav(fun b len=>YcI s ev b len \/YnP ws item b len)q) ->
(forall b len,YcI s ev b len ->forall c k,YZ item c k ->YU b len c k) ->
YiXq s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner YA s lower.
Proof.
exact(YiYF input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)).
Qed.
End QvG.

Module QcXE.
Import QuE Qdr.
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
Import QkP QcM Q1S Qef QHg Qar Qb8 Qkv Qfb Qet QrP QaJ QbY QbM Qaj QaC QjT Qrk QQ QbP Qab Qai QJ Qfy QoY QcVI QcWy Qpu QlZ QHC Qia QyB QhH QeN QN Qaq Qas QG Qad QvG QqH Qjg QnZ Q6Z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiYH input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->
Ybg s ev msg ->YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YjH s bs tx msg fence first ev ->Yt6 s ->
Yr5 s msg ->YrT s bs tx msg fence first ->
YeP s t bs tx msg fence first ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
rj_inv s ev rec tail l bs tx msg fence first t/\
YfC bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t.
Proof.
intros D start builder frames U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order Stack Owner Move Head.
destruct(YiUe input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order)as(H&R).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)
as(_&ws&old&_&Work&_&_&_&Cache&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
split;[exact R|].
refine(YiXr s t ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb
Chain Nest X Ptr Stack Owner Order Move H R _ _).
- refine(YIT s bs pl rows n bo arr tx log buf msg fence first frames ws old kb Head _ C ltac:(lia)Cache).
destruct Owner as(owns&Rt&Full).
exists owns;split;[exact Rt|].
intros p r I b len Item;exact(conj(Full ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros item address inner Place Rows Sep High.
assert(Writers:YiXq s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner YA s lower).
{ refine(YiYG input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner
D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Work _ _ _).
- exact(proj1(proj2 Head)ws item(proj1(proj2 Place))).
- intros q I d size b len[A|A]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact A]|exact Seg].
+exact(Sep q I d size b len(or_intror A)Seg).
- intros b len A;apply(High b len);exists ev,rec;split;[now left|exact A]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After
YA s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcD s ev rec(proj1 X))
ltac:(rewrite Run;exact Time) (conj Rows Place)Writers Run)as((Nxt&Post) &_).
exact(conj Post Nxt).
Qed.
End QcXE.

Module QcXF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbVo QbY QaF Qkb Qs2 QbP QsJ QjZ QwG Qac QcRo Qpu Qie Qia QyB QhH QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 

 
Theorem YiYI(start s t y:S)lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb:
Yl y=Yl t ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yt5 s ev rec tail ->Yt6 s ->
(qbb s ev rec t \/YUk start s s t ev rec tail lower) ->
(forall x,Yec s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~YF t ev ->~YHh t) ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s((ev,rec)::tail)) ->
YhP bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros End Chain Nest Pack Order Route Cells Fresh Bundle.
pose proof(proj2(YiLE start s t lower ev rec tail root stack _
Chain Nest Pack Order(YiLX s ev rec tail Chain)Route Cells Fresh))as Back.
intros e r rest(E&R&Ch).
assert(Ct:YaK t e r rest).
{ rewrite(f_equal(@globals 64 _)End:globals y=globals t)in E,R.
exact(conj E(conj R(Yip y t e r _(eq_sym(f_equal(@memory 64 _)End))Ch))). }
apply(Yh2 bs pl rows n bo arr tx log buf msg fence first t y _ End).
exact(YiLa t bs pl rows n bo arr tx log buf msg fence first _ ws kb _ Bundle(Back e r rest Ct)).
Qed.
End QcXF.

Module QcXG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 QfY Qb6 Qdg Qar Qkv Qet QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM Qaj Qkb Qs2 QbB Qa4 QQ QbP Qjo Qab QjZ QaE Qcu QJ Qac Qfy QcQv QcQu QcRn QcXF Q0o Qpu QlZ QcRZ QcRY QcRm Qie Qia QyB QhH QeN QN QG Qat Qav Qk6 Q6Z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YiYJ(a u:S)bs pl rows n bo arr tx log buf msg fence first:=
exists ws kb X,Yi9 a bs pl rows n bo arr tx log buf msg fence first ws kb X/\
forall tag,Ydp tag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp tag u bs pl rows n bo arr tx log buf msg fence first ws kb X.

Theorem YiYK input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live Aux:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YiLC start head lower ->YiLA start head lower bs tx msg fence first Live ->
YiKt start head lower bs tx msg fence first Live Aux ->
YiKr start head lower bs tx msg fence first Live Aux ->
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->Live x ->Aux x ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->
~YbS(dec_clock x)y j ->y=YjJ(dec_clock x)u pc ->
~YeJ a op ->List.In(w2n op)Yfw ->List.In(w2n op)YnS ->Y8 a ->
w2n bs<=w2n log ->
(forall root stack ev rec tail l ws kb,
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yad x ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(qbb a ev rec u \/YUk start a a u ev rec tail lower) ->
YZj a u ev rec tail ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
forall stamp,Ydp stamp a bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ a((ev,rec)::tail)) ->
Ydp stamp u bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ a((ev,rec)::tail))) ->
YhP bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\
YiYJ a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Launch Quiet Paid Create x y j Past On Run Next Time Lx Evidence Bank W
(Full&Floor&Own&Order&Store)pc u op a Pc Site Fetch Call NC EndFull No I Byte Arena Before Action.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(proj1(Yia start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Buf&_).
pose proof(proj1 Exec)as(E&Cur&_).
assert(C:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l&X) &_).
assert(Xa:xinv ev rec tail l a)by exact(Yhg x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill))).
assert(Chain:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns&Rt&Ch).
exists owns;exact(conj(Ya1 x a bs tx msg fence first eq_refl owns Rt)Ch). }
assert(Handlers:Y7s(w2n op)YA a a ev rec tail).
{
destruct((N.eqb(w2n op)244||N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind
Arena ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241||N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[YnS List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr
Arena ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value
Arena ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YiJi(w2n op)YA a a u ev rec tail l bs tx msg fence first
Ca Xa(YAN x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites&Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte
Arena ev rec tail root stack C Exec Nest Buf)as(By&Route).
pose proof(YiJg start a u ev rec tail lower
(YQ _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
destruct(Yjt input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hb).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(YmF input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)
as(_&ws&old&_&_&_&_&_&Cache&_).
assert(End:Yl y=Yl u)by(rewrite EndFull;reflexivity).
enough(Init:Yi9 a bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ a((ev,rec)::tail))).
{ destruct(YiTJ bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ a((ev,rec)::tail))
a u Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key))as(Post&Motion).
refine(conj _(conj(YiTH x a u y eq_refl End Motion)_)).
2:{ exists ws,kb,(YnQ a((ev,rec)::tail)).
exact(conj Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key)). }
exact(YiYI start a u y lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb
End Ca Nest(proj1(proj2 Xa)) (YEm x a eq_refl Order)Route Cells Fresh Post). }
refine(YIT a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain Before Cache).
destruct(YAN x a bs tx msg fence first eq_refl Own)as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item)
(Yyo x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
Qed.
End QcXG.

Module QcXH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qbw0 Q7r QbfK Qch QxQ QT Qet QaJ Qbr Qf5 Qbq QaN QbT QbP Qbm QcO0 Qai QJ Qac Qag QcQx QcQw Qy3 Qkm Qaa QN Qaq QG Qkl Qav.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma YiYL input ctxt s0 k lower(a u:S)op ev rec root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Y8 a ->
(forall e pre,reached YA a(Yh(Yaz op))e ->Yl e=Yl a ->
evaluate(before_mark YbX(Yh(Yaz op)),e)=(None,pre) ->Yiq pre ev) ->
(forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
QcO0.paid_ready h(Yaz op)) ->
(forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre rr,evaluate(before_mark YbX(Yh(Yaz op)),h)=(rr,pre) ->YaW rr ->
YNM a pre ev) ->
(forall h y r,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
evaluate((Yh(Yaz op)),h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,Yev a p b len ->
forall x,YB b len x ->memory y x=memory a x) ->
YiJj op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room Ready Prefix Heap h y r At Eq Eval Flow.
assert(Kind:Yaz op=guestFn_op_callcode \/Yaz op=guestFn_op_call)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Eval)as Le.
assert(Rows:forall target v en,caller_path YbX target v(Yh(Yaz op))h ->
reached(Yh(Yaz op))h Ybn en ->Yy en=Yy v ->
YEh v en ->YzY en).
{ intros target v en Path Hit Same Addr.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
exact(Y2X _ _ h pre v en Exec Hit Data(eq_trans Same(eq_sym Data))Addr
(Ready h At Eq pre v target Exec Path Data)). }
destruct(YhHC input ctxt s0 k lower a h y(Yaz op)r ev rec root stack tail l hp
ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P
(Yn _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le) (proj1(or_comm _ _)Kind)Nest X Hp Hi
(fun pre rr E L=>YiJl a pre ev(Prefix h At Eq pre rr E L))
Rows(fun pre E=>Room h pre At Eq E)Eval Flow)
as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End QcXH.

Module QcXI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qef Qbvp QPx QxQ Qb8 QT Qkd Qb3 QaJ Qap QaF Qf5 QbM QT3 QD5 Qrk QpW QQ Qab Q0U QcNx QcM8 QcNz QcMA Q7X QcNy QZs Qai QJ Qac Qag Qy3 Qaa QaI QN QG Qd8 QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiYM input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
evaluate(YeA op,e)=(None,pre) ->Yiq pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec.
assert(Data:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Fe).
pose proof(Yer a e ev rec Data Ex)as Se.
pose proof(Yen a e ev Data Pb)as Be.
assert(Ae:Y8 e)by(unfold Y8,YaL in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:rjbL e ev rec e)by exact(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)).
pose proof(evaluate_decls_functions _ guestAst s0 D)as Cs.
pose proof(Yn _ _ _ _ _ _ Site Rl)as Root.
assert(Kind:exists bnd,(Yaz op=guestFn_op_call/\bnd=YNc) \/ (Yaz op=guestFn_op_callcode/\bnd=cc_bnd)).
{ destruct Op as[->| ->];[exists YNc;left|exists cc_bnd;right];split;reflexivity. }
destruct Kind as(bnd&Kind).
refine(proj2(YiC2 e pre ev rec _ bnd Kind Me Fr Gap _ Ie Exec)).
intros site f args B Wm Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Run Fl.
destruct(YgI YbX _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YFm start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap Ix Enter Run Fl)|].
exact(YhGw start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Run Fl Fits). }
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiBz input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yi6l input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiC1 input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yi7w input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep&Reg);
exact(YKf op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a z addr Reg Key))))
|right No=>Yi5W _(Yi6z input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|Al]].
- exact(YiBw input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst f;destruct Op as[->| ->].
+exact(YiBv input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
+destruct Kind as[(Bad&_)|(_& ->)];[discriminate Bad|discriminate B].
Qed.
End QcXI.

Module QcXJ.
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
Import Qjl Qbg Qc1H Qc1O Qc1B QKx QNC QT QU Qan Qaj QgL QQ Qab Qai QJ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiYN sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YkX en z bs tx msg fence first sel.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfZ x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof(proj2(YhQD sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)))as Keep.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y3r en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(Yib en y last _ _ _ _ _ sel(Yib en x y _ _ _ _ _ sel(Yof en x _ _ _ _ _ sel eq_refl)Keep) (YhPx y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End QcXJ.

Module Q9W.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qxg Qc1F QbNb QKx Qef QPx QxQ Qb8 QY QT QU Qnk Qb3 Qan QaJ Qap QaF Qf5 QbM QgL QaU Qrk Qsz QG8 QQ Qab Q0U Q7X QZs Qai Qao QJ Qac QcPN QcOc Qnx Qaa QaI QN QG Qam QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiYO sel input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YG<=w2n bs ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(YiDh x bs tx key \/Yd5 x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->
YkX x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
refine(Yib x en z _ _ _ _ _ sel(Yof x en _ _ _ _ _ sel eq_refl)_).
destruct Query as[Query|K].
2:{ destruct(YfZ en bs tx key(proj2(proj2 Ien))
(YCC x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(YhQ3 sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz(proj1 Ien)Floor key Tx Bl Arg). }
assert(Q:YiDh en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YnC x en _ _ _ _ eq_refl Tx)(YnC x en _ _ _ _ eq_refl Bl)). }
exact(YiFg sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.

Lemma YiYP sel input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YG<=w2n bs ->
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
reached(YeA op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
YdR x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,Yj h ev 112=panSem.Word pm/\ Yg0D ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\
Ycv bs tx msg fence first x addr) ->
YkX x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5X op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiYO sel input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.

Lemma YiYQ sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
sender_site site=true ->YN site(strlit "get_account")args ->
forall x p ls rt r z,reached(YeA op)e site x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YkX x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7w input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YrZ a u e x z YbX _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiYP sel input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)).
Qed.
End Q9W.

Module QcXK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg QKx QPx QxQ Qb8 QT Qpa QU QPy Qb3 QaJ Qap QAX Qf5 QaU Qrk Qsz QQ Qab QcM9 QVp Qai Qao QJ Qac Qag Q9W Qaa QN QG Qam QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiYR sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
YN site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(YeA op)e site v ->
QJ.entry_call v(strlit "get_account")args b l ty ->
forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yaf res ->
YkX v fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(YrZ a u e v fin YbX _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6m site=true).
{ unfold Yi6m;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi6x _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.

assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(Y2S input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)
as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(YiYO sel input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcXK.

Module QcXL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s Qxg QKx Qef QPx QxQ Qb8 QT Qpa Qkd Qnk QPy Qb3 QaJ QZ Qap QbU QAX Qf5 QbM QaU Quo Qrk QpW Qsz QQ QbT QjE Qab Q7W Q0U Qai Qaf Qao QJ Qac Qag QcXJ QcXK Q9W Qaa QaI QN QG Qam QPu QiE Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiYS sel input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(YeA 241)e site x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
YkX x fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(YrZ a u e x fin YbX _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
exact(Yib x inner fin _ _ _ _ _ sel(Yof x inner _ _ _ _ _ sel eq_refl)
(YiYN sel input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D(Yn _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.

Lemma YiYT sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->
YN site f args ->
forall x p ls rt r z,reached(YeA op)e site x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YkX x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YQq f W Ne Nw);contradiction.
- intros x p ls rt r z At En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiYQ sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiYR sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiYS sel input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcXL.

Module QcXM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qxg QKx QxQ Qb8 QT Qpa Qkd QPy Qb3 QaJ Qap QbU QAX Qbr Qf5 QaU Qrk QpW QQ QbT QjE QVp Qai Qao QJ Qac Qag QcRh Qaa QN QG QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YiYU sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
forall x p ls rt r z,reached(before_mark YbX(Yh f0))e site x ->rjbL x ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->YkX x z bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0.
refine(YiL3 sel input ctxt s0 k lower a u e x0 ev rec YbX _ site f args bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Y2S input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcXM.

Module QcXN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcO Qxg QbcN Qc1I QKx QbcK QTC QbRK Qb8 QT Qpa QYd QPy Qb3 QaJ Qap QAX Qf5 QaU Qsz QQ QFc QbRJ Qab QcM7 QbEz Qao QJ Qac QcRi Qaa QaI QN QAh Qam QPu QbRI QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem YiYV sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->Yaz op=f0 ->
mapped e ->Yl e=Yl(Ya0 s(n2w op)) ->
YH ev ->Yay s ev rec ->Y8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
YrD(YeA op)e P ->
forall site x args p ls rt,reached(YeA op)e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
YkX x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgBz s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgTE op Op)as(Cut&Only&Scan&_).
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)
_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G _ _ _ Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YrD(YKB op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(Yn _ _ _ _ _ _ Rz R)). }
pose proof(Yi6f op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6h op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Y8G _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YE1(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YgJ op)site)eqn:Mk.
- apply YgBY in Mk;subst site;destruct Here as(_& <-).
apply(Y59 x ev ls Fe(proj1 Px));exact(Y6u x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgTG op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(proj1(YgcH op Op))
e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgcN op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(YiL6(paid_tail op)_ e mid x(YgJ op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(YgcH op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y6u x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }

destruct Word as(addr&Addr&Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in*.
exact(Yib x en t _ _ _ _ _ sel(Yof x en _ _ _ _ _ sel eq_refl)
(YhQ6 sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx
(YnL x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y18(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End QcXN.

Module QcXO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP Q3s QCx Qxg QbXp Qc1E Qc1B Qbb8 QKx Qef QNC QSF QxQ Qb8 QT Qkd Qax Qb3 QaJ Qap QbU QAX Qf5 QbM QgF Qbq Qrk QpW QQ QjE Qab Q0U Q7g Qai Qao QJ Qac Qag QcXL QcXM QcXN QcOw QcR1 Qaa QaI QN QG Qd8 QPu QiE Qav Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiYW sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
forall pre r,evaluate(YeA op,e)=(r,pre) ->YaW r ->
YkX a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>YkX a y bs tx msg fence first sel).
assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 e).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,QkP.YeP a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Yj9 a ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
set(q:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa6.Ydn in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }

assert(Shift:forall x z,Yo2 x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(Yib a x z _ _ _ _ _ sel Lx
(YhPx x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YgSQ a ev ev ev ev ev ev rec q Fr Gap Cls Hand
Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8f a ev rec q z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgI YbX _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YiJt start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(Yib a x z _ _ _ _ _ sel Lx(YhQ2 sel start x z ev rec site' args p ls rt out bs tx msg fence first
CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
- assert(Wm:Ydr YhW name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+destruct(YiEH x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
(or_introl(conj eq_refl eq_refl))x p ls rt out z At(conj Ix eq_refl)Enter Eval Good)as(((Sz&_) &Bz&Az) &Slot).
destruct(Yj9 z ev rec 112 Fr Gap Sz eq_refl)as(_&_&_&_&_&Apart&_).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+refine(Yib a x z _ _ _ _ _ sel Lx _).
destruct(classic(name=strlit "warm_address"))as[->|Nw].
*destruct Lay as(_&_&Ix0&Handles).
refine(YiYV sel a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Me Fe Fr Ex Arena RM Links W1 W2 _ Cb site x args p ls rt At Here Enter out z Eval Good).
exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Fe)(f_equal memaddrs Fe)(f_equal be Fe)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix0)Links W1 W2)
(conj Ix0 Handles))).
*destruct Wm as[Wr|Other].
-- exact(YiYU sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wr Ne Nw Here x p ls rt out z At Ix Enter Eval Good).
-- refine(YiYT sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site name args(or_intror Other)Ne Nw _ _ Here x p ls rt out z At Enter Eval Good);
destruct Other as[->|[_ ->]];intro Bad;discriminate Bad. }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))
(Yof a e _ _ _ _ _ sel Eq))
(conj(Yen a e ev MG Pb)Ah)).
Qed.
End QcXO.

Module QcXP.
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
Import SourceSemantics.

Import HostMemory.
Import Qxg Q7r QbfK Qef QxQ Qb8 QY QT Qb3 QaJ Qap Qf5 QbM QaU Qrk QpW QaN QQ Qbm QcO0 Qai QJ Qac Qag QcXO QcP7 QcOw QcOF QeN Qkm QaI QN Qaq QG QiE Qav Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiYX input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
paid_ready e(Yaz op) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
(forall en mid,reached(Yh(Yaz op))e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->YzY en ->
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(YeA op,e)=(None,pre) ->
caller_path YbX tgt v(Yh(Yaz op))e ->
Yy pre=Yy v ->Yy en=Yy v ->YEh v en ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yev a ptr b len ->
forall q,YB b len q ->memory mid q=memory en q) ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yev a ptr b len ->
forall q,YB b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ(owns&R&Chain)Ready Run Flow Success ptr z InP b len Seg q InQ.
destruct(Chain ptr z InP b len Seg)as(Own&Floor).
pose proof R as(hp&_&_&_&Hp&_&Lim&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo&Hi).
assert(Loc:YQD ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);change(w2n Yz)with scratchStart in Lim;lia. }
assert(Mem:memory e=memory a)by exact(f_equal(@memory _ _)Fe).
enough(Keep:Yj t q 0=Yj e q 0).
{ unfold Yj in Keep;rewrite(proj1 WORD_ADD_0),Mem in Keep;exact Keep. }
refine(proj1(YiF0 q 0 e t ev rec op r Op Me Fr Gap Loc _ Ready Run Flow _)).
- intros pre rr Pre Good.
split;[exact(proj1(YiEJ input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yj;rewrite(proj1 WORD_ADD_0),Mem.
exact(proj2(YiYW(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre rr Pre Good owns R)
b len q Own Logic.I Floor InQ).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Success en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ).
Qed.
End QcXP.

Module QcXQ.
Import Qbh Qab QbT QaF Qkl Qc1X QM1 QbfC QdF QcNL QcXP Qaa QaV Qag QKx Qao.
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
Import SourceSemantics.

Import HostMemory.
Import Qxg Q7r QbfK Qef QxQ Qb8 QY QT Qb3 QaJ Qap Qf5 QbM QaU Qrk QpW QaN QQ Qbm QcO0 Qai QJ Qac Qag QcXO QcP7 QcOw QcOF QeN Qkm QaI QN Qaq QG QiE Qav Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiYY input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
sourceBase<=w2n bs ->
(forall pre v tgt,evaluate(YeA op,e)=(None,pre) ->
caller_path YbX tgt v(Yh(Yaz op))e ->Yy pre=Yy v ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgjH e pre ev bs tx msg fence first) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yev a ptr b len ->
forall q,YB b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Base Carry Run Flow.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
refine(YiYX input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain _ Run Flow _).
- intros pre v tgt Pre Path Data.
destruct(Carry pre v tgt Pre Path Data)as(Tables&Journal&Key).
exact(YX3 e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ.
destruct(Carry pre v tgt Pre Path E1)as(Tables&Journal&Key).
pose proof(YXM e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(Yn _ _ _ _ _ _ Rl Hit)as At.
pose proof(Yn _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Call))as Time.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))
Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P Time Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp&_&Bp&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
destruct Chain as(owns&R&Ch).
destruct(Ch ptr z InP b len Seg)as(Own&Floor).
pose proof(proj1(YiYW(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
rewrite(f_equal fst Same:memory en=memory pre).
refine(proj2(YhQV pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>True)input ctxt s0 k lower en mid
D U P Root Same De Be _ Base Tables Journal Keys Entry Dt Bt owns Rp)b len q Own Logic.I Floor InQ).
unfold Ybn;rewrite Call;exact Time.
Qed.
End QcXQ.

Module QcXR.
Import QcXQ QOO Qwn Qka Qan Qbh Qab QbT QaF Qkl Qc1X QM1 QbfC QdF QcNL QcXP Qaa QaV Qag QKx Qao.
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
Import SourceSemantics.

Import HostMemory.
Import Qxg Q7r QbfK Qef QxQ Qb8 QY QT Qb3 QaJ Qap Qf5 QbM QaU Qrk QpW QaN QQ Qbm QcO0 Qai QJ Qac Qag QcXO QcP7 QcOw QcOF QeN Qkm QaI QN Qaq QG QiE Qav Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiYZ input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,Yev a ptr b len ->
forall q,YB b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run Flow.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
refine(YiYY input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain(N.le_trans _ _ _ Base(proj1 Lay))_ Run Flow).
intros pre v tgt Prefix Path Data.
refine(YiEL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix _).
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
unfold YeA in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia.
Qed.
End QcXR.

Module QcXS.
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
Import HostMemory.
Import Qxg QbfC Qef Qka Qb8 QY QT Qb3 Qet QaJ QcNL QaF Qf5 QbM Qaj Qbq Qrk QQ QbT QbP Qbm Qab QcO0 Qai QJ Qac QcQv QcXH QcXI QcXR QcP7 QcOw Qwn QcQx QcQw QOO QeN Qaa QaI QN QdF QG QiE Qav.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiYa input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
(forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre rr,evaluate(YeA op,h)=(rr,pre) ->YaW rr ->YNM a pre ev) ->
Y7s op YA a a ev rec tail.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Cells.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached YA a(Yh(Yaz op))e ->
Yl e=Yl a ->QcO0.paid_ready e(Yaz op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiEL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exact(YX3 e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
assert(All:YiJj op a ev rec tail).
{ refine(YiYL input ctxt s0 k lower a u op ev rec root stack tail l D U P Site Body Low Op Nest X Arena _ Ready Cells _).
- intros e pre Rl Fe Prefix.
exact(YiYM input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix).
- intros e y r Rl Fe Run Flow.
refine(YiYZ input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail y r
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run _).
destruct Flow as[(v0& ->)|(err& ->)];[exact Logic.I|reflexivity]. }
split.
- intros h y r At Eq Run;exact(All h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Stack:Yay y ev rec).
{ pose proof(path_mapped _ _ _ _ M At)as Mh.
refine(proj2(YiF1 h y ev rec op _ Op Mh Fr Gap _(Ready h At Eq)Run eq_refl _)exn eq_refl).
- intros pre rr Pre Flow.
assert(Slot:Yj h ev 112=Yj a ev 112)by(unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory a)).
rewrite Slot.
exact(YiEJ input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site At Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Flow).
- intros en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(Yn _ _ _ _ _ _ At Inner)as Hit.
destruct(YiAH input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Hit)(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_intror Rows)U P
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body ReturnG))ReturnG)
as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent. }
destruct Stack as((V&C&E&_) &_).
exact(conj V(conj C(conj E(All h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcXS.

Module QcXT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import extra.
Import alist.
Import QcLJ Qbg QT QU Qnk QaJ Qap QbEX Qbr Qaj QaU QcLK Qkb Qsu QpW Qsz QQ QbT Qab QVg Qai Qao QJ Qaa QXy QaI QN Qb9L QkE QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Definition Y6w root(e o:S)ev rec site f args:=
forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
rjbL o ev rec z/\forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.

Theorem YiYb input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->forall a,w2n rec<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya6 _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(YQ2 en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3r x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yfa1 input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
exact High.
Qed.
Lemma YiYc input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
Y6w(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3w input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrZ a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiYb input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(Ypa o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.

Lemma YiYd input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y5T(set_locals ls(dec_clock x))) ->
Y6w(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3h input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
destruct(YrZ a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YIF input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcXT.

Module Q5w.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s Qxg Qef QPx QxQ Qb8 QT Qpa Qkd QPy Qb3 QaJ QZ Qap QbU QAX Qbr QaF Qf5 QbM QVe Quo Qrk Qsz QQ QbT QjE Q7W Q0U QVp QcM8 QcMA Q7X QZs Qai Qaf Qao QJ Qac Qag QcXT QcRb QcRc Qaa QaI QN QG QPu QiE Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiYe(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yaz 241=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w 241)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA 241)e P ->
YN site(strlit "is_account_alive")args ->
Y6w(before_mark YbX(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiYc input ctxt s0 k lower a u e o ev rec YbX _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi72 input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YVA
D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)
as(z&Rz&Tail&Iz).
pose proof(Yi73 _ paid_alive_path _ _ _(YP _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfo z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YV1 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.

Lemma YiYf(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->Yaz op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YrD(YeA op)e P ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
Y6w(before_mark YbX(Yh f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
refine(YiKw input ctxt s0 k lower a u e o ev rec YbX _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6Z input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI YbX _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.

Lemma YiYg(o:S)input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YN site f args ->
Y6w(YeA op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YeA op)e site x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi6l input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter). }
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(YgBT input ctxt s0 k lower a u e o ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here Seeds
x p ls rt r z At Ix Enter Run Fl).
- exact(YiKy _ e o ev rec site args Me Fr Gap Here Seeds
x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Run Fl). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiYd input ctxt s0 k lower a u e o ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yi7w input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep&Reg);
exact(YKf op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a z addr Reg Key))))
|right No=>Yi5W _(Yi6z input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(YiYf o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(YiYe o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Q5w.

Module QcXU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP Q3s Qxg QbXp Qef QxQ Qb8 QY QT Qkd Qax Qb3 QaJ QZ Qap QbU Qf5 QbM QgF Qbq Qrk QpW QQ QjE Qab Q7g Qai Qao QJ Qac Qag Q5w QcQx QcR1 Qaa QaI QN QG Qd8 QiE Qav.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiYh input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh(Yaz op))e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
forall pre r,evaluate(YeA op,e)=(r,pre) ->YaW r ->
YNM a pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(Yn _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yl e=Yl a)by exact Fe.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).

assert(MG:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 e).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,QkP.YeP a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
refine(proj2(proj1(proj1(YgSQ a ev ev ev ev ev ev rec q Fr Gap Cls Hand
(fun _=>True)(fun _ _ _ _=>Logic.I)e pre _ r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &_) &B&A)Enter Eval Good.
assert(Keep:Y8f a ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgI YbX _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
exact(YiJt start x z a site' ev rec args p ls rt out q CodeStart Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good).
- assert(Wm:Ydr YhW name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaT _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
destruct(YiYg x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here
x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &K).
destruct Watch as(_&Bank&Slot).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(K q(proj1(proj2(proj2 Cls))))Slot)]].
assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply K.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(Bank base cap E F). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))Logic.I)
(conj(Yen a e ev MG Pb)Ah)).
Qed.
End QcXU.

Module QcXV.
Import QcRZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Quq QfY Qef Qdg Qet QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM Qaj QbB Qa4 QQ QaL QbP Qjo Qab Qkz Qai QaE Qcu QJ Qac QcQv Qkt Qe4 QcXS QcXU Qmh Qs6 Qj1 QkC QeN Qaa QaR QN QjM QG Qat Qd8 QnI Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma YiYi input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->YBk start lower ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->
forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi4 head msg owns) ->
YiKt start head lower bs tx msg fence first Live(fun x=>Ynr bs tx msg fence first x/\YoI head bs msg x).
Proof.
intros D start U P At Paid RootAt Heap x y j Past On Run Next Cut Lx(Keys&Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yen x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail C Keys Saved).
- refine(Yt7 head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(Yt8 head bs msg x ev rec tail Targets C Missing). }
pose proof(YfT bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(YpS bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_&Links&W1&W2).
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
refine(YiYa input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l
D U P Site Body Low Lop Nest X Arena Lay Links W1 W2 Pb Tables Targ Chain Jname _ _).
- intros h AtH En pre Prefix Time.
pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2
(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)
as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Pb Arena h pre AtH En Prefix Time))).
- intros h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(YiYh input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Hit))Eq Fr Gap Ex Arena Lay Links W1 W2 Pb Tables Targ).
Qed.
End QcXV.

Module Qsv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qk0 Qjj QqV Qar Qbe QbB Qa4 QaL Qai QJ Qac QcRn Qjf Qkt QtJ QcRZ QcRY QcXV QcRm Qs6 Qj1 QkC QaR QN QjM QG Quk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YZk(start:S)lower:=
forall head bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop),
let Active:=fun x=>Live x/\Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x in
let Aux:=fun x=>Ynr bs tx msg fence first x/\YoI head bs msg x in
reached QG.entry_call start driver head ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi4 head msg owns) ->
YBk start lower/\YAv start lower/\YmD start lower/\
YiLC start head lower/\YiLA start head lower bs tx msg fence first Active/\
YiKt start head lower bs tx msg fence first Active Aux/\
YiKr start head lower bs tx msg fence first Active Aux.

Lemma YiYj input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YBk start lower ->YAv start lower ->
YiBd start lower ->YgBJ start lower/\QtJ.payment_rejected start lower ->
YZk start lower.
Proof.
intros D start U P Warm Paid Cr Launch Dispatch head bs pl rows n bo arr tx log buf msg fence first Live Active Aux At Source.
assert(RootAt:forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Active x ->
forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ intros x Past _ _(H&Head);exact(proj2(proj2(proj2 Head))Past H). }
pose proof(fun x(H:Active x)=>Source x(proj1 H))as Heap.
refine(conj Paid(conj Cr(conj Warm _))).
refine(conj(YiLD input ctxt s0 k head lower D U P At Launch Dispatch)(conj _(conj _ _))).
- refine(YiLB input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P _).
intros x Past On Time H;pose proof(proj2(proj2(proj2(proj2(RootAt x Past On Time H(dec_clock x)eq_refl)))))as J.
exact(conj(proj1 J)(proj1(proj2 J))).
- exact(YiYi input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Paid RootAt Heap).
- exact(YiKs input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Warm Cr RootAt Heap).
Qed.
End Qsv.

Module QcXW.
Import Qux Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCx QTH Qbb8 QbXs QbXr QbXy QT Qfb Qb3 QaJ Qap QaF QDW Q0y QaC QbI QaU Q7S Qbq QpW QaN QQ QbT QjE Qab Qai Qcu QoU QJ Qac Qag Qni QhH Qk5 Qaa QN QG Qkl Qa6.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYk input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay s ev rec ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot s x bs tx in
(forall pre result,evaluate(YdK(Yh f0),h)=(result,pre) ->YaW result ->
rjbL h ev rec pre/\Layout pre) ->
(forall pre en mid,evaluate(YdK(Yh f0),h)=(None,pre) ->
Yy pre=Yy en ->reached(Yh f0)h Ybn en ->
Yl7 en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Layout mid) ->
Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcD s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->YrI pre t ev ->
Layout t/\Ycj t).
{ intros pre((Ex&_) &_) (L&Snap)Tail.
destruct(Yj9 pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ykx pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Yjv ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[split|exists ev,rec;auto].
+exact(YiTM cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L).
+exact(Yci s pre t bs tx Snap
(YiTV cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path)). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfSm op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP L(ex_intro _ _ eq_refl) (One eq_refl))as(Pin&Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(One eq_refl)Pin)
(YdZ s mid t bs tx(One eq_refl)Snap)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YgST en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YgSZ h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t/\Ycj t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfSn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L);exact(Reject t LiveP L(YX9 t ev)). }
destruct(Prefix pre None Run I)as(LiveP&L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya6 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Yv4 input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(YgSf h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End QcXW.

Module QcXX.
Import Qux Qdr.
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
Import alignment.
Import Parameters.
Import Qbd2 Qbco Q5h QbmB Qbdv QbmL QT Qb3 Qan Qap Qbh QbY Qf5 Qaj QaC QpW QQ QbP Qbm Qab QoU QJ Qag QhH Qqy Qk5 Qaa QN QG Qkl Qad Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiYl input ctxt s0 k op(h pre en mid:S)ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh(Yaz op))h ->
(op=244 \/op=250) ->
evaluate(YdK(Yh(Yaz op)),h)=(None,pre) ->
Yy pre=Yy en ->reached(Yh(Yaz op))h Ybn en ->
Yl7 en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
rjbL h ev rec pre ->YH ev ->w2n rec+104<=w2n ev ->YoD en ev rec ->
YaK en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yo mid stop ->aligned 3 stop ->w2n stop<=w2n Yz ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ydp cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot pre mid bs tx.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack&_) &_&Arena)Fr Sep Log Cs N Hz Al Lim Front Before After LayoutPre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:Y8 en).
{ unfold Y8,YaL;rewrite<-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(Yer pre en ev rec(eq_sym Data)Stack)as St.
pose proof(Ygdc en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YgeF en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygyb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_&q&address&items& (_&Cache) &_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yo en top)by(unfold Yo;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(Yggd en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygyu input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
split.
- refine(YKo cacheTag pre mid top stop bs pl rows n bo arr tx log buf msg fence first ws kb X
Htop Hz Al(conj Growth Lim)Dom Byte _ Before After Mem LayoutPre).
intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- exact(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre mid top LayoutPre Htop Dom Byte Mem).
Qed.
End TrackCache.
End QcXX.

Module QcXY.
Import Qdr.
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
Import alignment.
Import Parameters.
Import Q5h QY QT Qh7 Qb3 Qet Qan QaJ QbY Qf5 QaC QaU Qbq QpW QQ QbP Qbm Qai Qcu QJ Qac QcXW QcXX QhH Qk5 Qaa QN QG Qi8 Qad Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiYm input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot s x bs tx in
(forall pre result,evaluate(YdK(Yh f0),h)=(result,pre) ->YaW result ->
rjbL h ev rec pre/\Layout pre/\(result=None ->Yj pre ev 88=Yj s ev 88)) ->
Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_&_&Chain)N Inv Hp Layout Prefix.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YiYk cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&_);exact(conj Bank Q).
- intros pre en mid E Data At Args Launch Live(Q&Snap) (v&Ret)Fin.
destruct(Hp v Ret)as(stop&Ptr&Al&Max).
pose proof Live as((Ex&Obs) &_).
pose proof(Yer pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:YoD en ev rec).
{ intros p Cell;apply(YOs s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite<-(proj2(proj2(Prefix pre None E I))eq_refl).
unfold Yj;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaK en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(Ypy s en ev rec _ _ Chain(proj1(YpO _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yo mid stop)by(change(Yo(Yl mid)stop);rewrite<-Fin;exact Ptr).
destruct(YiYl cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X
D(Yn _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N End Al Max Front Before After Q)as(Pin&Post).
exact(conj Pin(Yci s pre mid bs tx Snap Post)).
Qed.
End TrackCache.
End QcXY.

Module QDv.
Import Qux Qdr.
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
Import alignment.
Import Parameters.
Import Qmw QCx QMM QH6 QSF QY QT Qd3 Qb3 Qet Qan QaJ QZ Qap QbU QbY Qf5 QbM QaC QaU QgF Qbq QpW QQ QjE QbP Qab Qai Qcu Qao QJ Qbw Qac Qag Qni QcXY QhH Qvu Qk5 QN QG Qd8 QkM Qad Qav Qae Qa6.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiYn(s:S)ev rec i:
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
(i=88) ->let a:=(ev+n2w i)%w in
YlN ev rec a/\YeC ev rec a/\YLE ev a/\
w2n rec<=w2n a/\cellP s ev rec a(memory s a).
Proof.
intros(_&Roof&_)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)
by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia.
Qed.

Local Opaque evaluate Yi guestAst.

Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Ypg h x ev).
Definition YUd(x:S):=
((Ykx h x bs tx msg fence first ev rec(ev+n2w 88)%w/\Extra x) /\Yad x ev/\Y8 x) /\
record_words h x rec.

Definition YiYo(root:prog 64)site f args:=
forall x p ls rt rv z,reached root h site x ->YUd x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
Yaf rv ->YUd z/\Qdr.account_snapshot x z bs tx.

Lemma YiYp f0 pre r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->Qb3.Yay h ev rec ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yad h ev ->Y8 h ->Layout h ->
(forall site f args,Ydr YhW f=true ->YN site f args ->
YiYo(YdK(Yh f0))site f args) ->
evaluate(YdK(Yh f0),h)=(r,pre) ->YaW r ->
rjbL h ev rec pre/\Layout pre/\Qdr.account_snapshot h pre bs tx/\Yj pre ev 88=Yj h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiYn h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\Qdr.account_snapshot h x bs tx).
assert(Move:forall x y,Yo2 x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(Yyp cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_&Dom&Byte&Low).
exact(Yci h x y bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ykx h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y8 pre) /\
record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)
as((((Wz&ExtZ) &BGz) &RecZ) &Next).
exact(conj(conj(conj Wz(conj ExtZ(Yci h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yjj h bs tx)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.

Lemma YiYq input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
(forall site f args,Ydr YhW f=true ->YN site f args ->
YiYo h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(YdK(Yh f0))site f args) ->
(Layout t/\Qdr.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Wr.
refine(YiYm cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp _).
intros pre result E Fl.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)
by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy s)as MG.
assert(Ah:Y8 h)by(unfold Y8,YaL;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
destruct(YiYp h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind
(path_mapped _ _ _ _ Ms Hit)Fr Gap(Yer s h ev rec MG(proj1 Inv))Before After
(Yen s h ev MG Buf)Ah
(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)
Wr E Fl)as(L&Q&Snap&Log).
refine(conj L(conj(conj Q(Yci s h pre bs tx
(YdZ s s h bs tx Eq(Yjj s bs tx))Snap))_));intro;rewrite Log;exact(f_equal(fun x=>Yj x ev 88)Eq).
Qed.
End TrackCache.
End QDv.

Module Q7H.
Import QQ2 QcVn Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QCx Qw3 Q4o Qfn QTC QbmF QIQ QEl Qar QY QT QcA Qap QaC QaU Qsz Qk3 QQ QJ QDv Qmc QN Qas Qam Qae Qa6.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYr(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped x ->YH ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YjM x bs pl rows n bo arr tx log builder msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YE1(set_locals ls(dec_clock x))ev ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\Qdr.account_snapshot x z bs tx.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key(((Wx&Layout&High) &Bf&Ga) &Rx).
pose proof(proj1(proj2 Wx))as St.
destruct(YiYn x ev rec 88 Fr Gap St eq_refl)as(K&_&Unt&Lev&Cell).
set(a0:=(ev+n2w 88)%w)in*.
assert(Clear:Yex ev rec a0).
{ refine(conj K(conj Unt(conj Lev _)));unfold a0;split;intro Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Layout as(Rt&item&address&items& (Placed&Cache) &Gaps&Loc&High0&Saved&Sep).
assert(Seed:Yuz x bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)ev rec a0 x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y34 x bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)x z ev rec a0 args p ls rt r
M Fr Gap Clear Before After Seed Enter Body Fl Key)as(((Pres&Stack&Bank&Keep) & (R&C) &_) &BG).
destruct Key as(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18 en z ex(proj1 M)Body). }
pose proof(proj1(proj1 St))as Act.
pose proof(YNR x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)as Ry.
pose proof Ry as(a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YxN en bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj en ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
pose proof(QIQ.warm_address_above en z ev a hp addr rv Fr M Act S168 Row Hp Lim Arg Body)as Above.
assert(S152:Yj en msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
split.
2:{ exact(Yci x en z bs tx
(YdZ x x en bs tx eq_refl(Yjj x bs tx))
(YiVz en z ev bs pl rows n bo arr tx log builder msg fence first a addr rv
Fr RM M Act S168 S152 Arg Body)). }
split.
2:{ exact(Yqf h x z rec Rx(YQX x z ev rec St Gap Above)). }
split;[|exact BG].
split.
- split;[exact(Yp1 h x z _ _ _ _ _(proj1 Wx)Pres)|].
exact(conj Stack(conj Bank(eq_trans Keep(proj2(proj2(proj2 Wx)))))).
- split.
2:{ intros q End;rewrite<-(High q End);apply Above;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;change(w2n Yz)with scratchStart;lia. }
destruct(Pres X Rt)as(more&T&Inc).
split;[exact(Yej z bs tx msg fence first X more T Inc)|].
exists item,address,items;refine(conj(conj _(C ws item kb Cache))(conj Gaps(conj Loc(conj High0(conj(R items Saved)Sep))))).
destruct(Yk2 x ws bs item(proj1 Cache)Placed)as(Low&Top).
apply(Yhb x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Bound;apply(Ygyg en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M Act Fr Ry Arg Body Low Top q);lia.
Qed.

Lemma YiYs(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:
let builder:=BuilderKeyBuffer buf in
mapped x ->YH ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YjM x bs pl rows n bo arr tx log builder msg fence first ev ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YE1(set_locals ls(dec_clock x))ev ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key Inv.
exact(proj1(YiYr h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r
M Fr Gap Before After Root Enter Body Fl Key Inv)).
Qed.
End TrackCache.
End Q7H.

Module Q8h.
Import Qar QQ2 QcVn Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP Qir QbVd Q4o Qo2 QY Qah Qh2 QZ Qap Qx6 QaC QaU QQ Qi7 QwZ Qao QJ QDv Qqy QN QdB QG Qad Qam Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYt(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t/\Qdr.account_snapshot x t bs tx.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R&Sx&Bank&Cell) &Layout&High) &Bf&Ba) &Rx).
pose proof(Yqf h x t rec Rx(Y3D start x t site ev rec args p ls rt r Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl))as KeepRec.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split.
2:{ pose proof Layout as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_).
refine(Y5o x t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom Be _).
intros a _ End _ _;apply Low;exact End. }
split;[|exact KeepRec].
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 \/i=168 \/i=176 ->Yj t ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split;[|exact(conj Bz Az)].
split.
2:{ split.
- pose proof Layout as(_&item&address&inner& (_& (hp&Ptr&Al&Max&_) &_) &_).
assert(Pt:Yo t hp)by(unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact Ptr).
refine(YKo cacheTag x t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
Ptr Pt Al(conj(N.le_refl _)Max)Dom Be _ Before After _ Layout).
+intros key[<-|[<-|[<-|[<-|I]]]].
4:exact(Yap _ _(proj1 ws_pointer_after_init) (Yc9,u) (proj1 M)eq_refl _ _ Body).
4:apply K;cbn in I|-*;tauto.
all:match goal with|- FLOOKUP _ ?key=_=>
destruct(proj1(Forall_forall _ _)expand_counter_frame key ltac:(cbn;tauto))as(Closed&Ok);
exact(Yap key YdGs Closed(Yc9,u) (proj1 M)Ok _ t Body)end.
+intros q _ End;apply Low;change(w2n Yz)with scratchStart in Max;lia.
- intros q End;rewrite<-(High q End);apply Hz;[lia| |];intro E;subst q;rewrite Off in End by lia;lia. }
split.
- refine(Yp1 h x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Yti x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|rewrite<-Cell;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.

Lemma YiYu(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->
YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After Inv.
exact(proj1(YiYt start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r
Cs Root Here M Fe Gap Enter Body Fl Before After Inv)).
Qed.
End TrackCache.
End Q8h.

Module QcXZ.
Import Qdr.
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
Import alignment.
Import Parameters.
Import QT Qkd Qet Qan QaJ QbU QbY Qf5 QbM QaC QaU QQ QbT QjE QbP Qab Qai Qcu Qao QJ Qac Q8h QDv QhH Qk5 Qaa QG Qad Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiYv input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let Q:=YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
(forall site f args x p ls rt rv z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->
reached(YdK(Yh f0))h site x ->YN site f args ->
reached YA s p(set_locals ls(dec_clock x)) ->
Q x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->Q z/\Qdr.account_snapshot x z bs tx) ->
(Layout t/\Qdr.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q Wr.
refine(YiYq cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args Name Here x p ls rt rv z Visit Ix Enter Body Good.
destruct(YgI Yg6 _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YN]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply Ymc in Name;cbn[YhW List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(Yn _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiYt cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv
(evaluate_decls_functions _ guestAst s0 D) (Yn _ _ _ _ _ _ Site LocalSite)Call
(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(Yn _ _ _ _ _ _ Hit At)
Ix Enter Body Good(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcXZ.

Module Q8u.
Import Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QbcK QbcM Qb6 QTC QbY7 QHR Qar QbRK Qb8 QY QT Qpa QcLm QYd Q8U QPy QcLn Qb3 Qet Qan QaJ QZ Qap QbU QAX QbY Qf5 QbM QaC QcM6 QaU Qrk QRP QpW QQ QbT QjE QbP QFc QbRJ Qab Qai Qcu QbEz Qao QJ Qac Qag Q7H QcXZ QDv QcRd QcRi QhH Qk5 Qaa QaI QN QG Qad QAh QEw QPu QbRI QiE Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem YiYw(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yh5 op=f0 ->
mapped e ->Yl e=Yl(Ya0 s(n2w op)) ->
YH ev ->Yay s ev rec ->Y8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->
YrD(Yob op)z P) ->
forall site x args p ls rt,reached(YdK(Yh f0))e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
YfR x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\
YE1(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgBz s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G _ _ _ Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi57 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi56 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y8G _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YE1(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YgJ op)site)eqn:Mk.
- apply YgBY in Mk;subst site;destruct Here as(_& <-).
apply(Y59 x ev ls Fe(proj1 Px));exact(Y6u x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgT6 op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(price_setup_route op Op)
z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi56 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz price_site YfbH price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(YiL6(YdGo op)_ z mid x(YgJ op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(YgcA op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y6u x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.

Lemma YiYx input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let Q:=YUd cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
(forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached YA s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
Yb6 x z bs tx msg fence first/\Layout z/\Qdr.account_snapshot x z bs tx) ->
(Layout t/\Qdr.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Yh5 op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y7j input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiYv cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YiYw s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiYr cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydr YhW f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiKz input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)
as(((Sz&_) &Bz) &Keep).
enough(Result:Yb6 x z bs tx msg fence first/\Layout z/\Qdr.account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yj;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yp1 h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yj in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylg h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yrm s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
change(reached(YdK(Yh f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(Y9m input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Q8u.

Module Q69.

Import QQ2 Q51 Qdr.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QwP Q6e QNC Qb6 Qar Qb8 QT QU QEs Qnk Qet QaJ Qap QbY Qf5 QbM Qaj QaC QaU QVe Qsu Q7t Qrk QRP Q9h QpW QG8 QQ QbT QbP Qab Qai Qcu QJ Qcd QeI Qgr Qac Q8u Qni QcRg QcVr QhH Qqy Qaa QaI QN QG Qaz Qad Qam QiE Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YiYy input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys YiM ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->
YNp ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
evaluate(YiM,ex)=(Some(panSem.Return v),ef) ->
Ydp cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb6 ex ef bs tx msg fence first/\
Ydp cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
split.
{ intros own R;exact(proj1(YiL2 X input ctxt s0 k ex ef v lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run own R)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Layout:=fun x:state 64 HostMemory.HostMemory=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(Y1A ex ef v(fun y=>rjbL ex ev rec y/\Layout y/\account_snapshot ex y bs tx)Mx Run _
(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx&Fx&Snap);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|exact(Yci ex x y bs tx Snap(Y6d x y bs tx(f_equal fst E)Dom B))].
refine(YiTM cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(refund_memory x y _)Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx&Snap);split;[exact(Yi3K x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop& [H Ptr Al Bounds _ _ Dom B Keep] &Keys&_).
split.
2:{ pose proof Fx as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&A&_) &_) &_).
refine(Yci ex x y bs tx Snap
(YiTT x y bs pl rows n bo arr tx log builder msg fence first _ A(fun _ _ W=>W)Dom B _)).
intros h a Ph _ End _ _;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Keep a End). }
refine(YKo cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YiM ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yi3G input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypa ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdM ex en _ _ eq_refl Idx)Order eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ destruct(proj2(YiW7 cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X
D Sys(Yn _ _ _ _ _ _ Visit In)U P ltac:(lia)KeyGap After Work
(ex_intro _ target(conj Sponge(conj Order(conj
(conj(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(Yi3 ex en _ _ eq_refl Cache)(YdM ex en _ _ eq_refl Idx)))
(conj eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl))))))Body
(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz&Wz).
exact(conj Lz(Yci ex en z bs tx
(YdZ ex ex en bs tx eq_refl(Yjj ex bs tx))Wz)). }
exact(conj W(conj Buf(YgBS input ctxt s0 k lower en z ec _ D U P Re Yi3H Yi3I Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiYz input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached YA s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
Yb6 x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yi)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
destruct Enter as(vs&_&Found&_).
enough(Post:Yb6 en z bs tx msg fence first/\Layout z/\account_snapshot en z bs tx).
{ exact(conj(YeL x en z _ _ _ _ _(Ya1 x en _ _ _ _ _ eq_refl)(proj1 Post))
(conj(proj1(proj2 Post))(Yci x en z bs tx
(YdZ x x en bs tx eq_refl(Yjj x bs tx))(proj2(proj2 Post))))). }
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiW7 cacheTag input ctxt s0 k lower s en z rv bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Index Eval Len).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiYy input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Index Eval Len).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Yi3J en z ex C Eval).
Qed.

Lemma YiZ0 input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
forall f args x p ls rt rv z,
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
reached YA s p(set_locals ls(dec_clock x)) ->
rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yaf rv ->lower<=clock z ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->
Yb6 x z bs tx msg fence first/\Layout z.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
destruct(YiYz input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index)
as(Res&Post&_).
exact(conj Res Post).
Qed.

Lemma YiZ1 input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=Yaz op in
reached QG.entry_call start YA s ->reached YA s(Yh f0)h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(YA,s)=(None,u) ->lower<=clock u ->eval s Yaq=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
(forall v,r=Some(panSem.Return v) ->exists stop,Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz) ->
let Layout:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->Yad s ev ->Y8 s ->
let builder:=BuilderKeyBuffer buf in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
(Layout t/\Qdr.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena builder RM Lay Links W1 W2.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YiYx cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 _).
exact(YiYz input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap).
Qed.
End TrackCache.
End Q69.

Module QcXa.
Import QzY Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Quq QfJ Qar Qet QaJ QaX Qb4 QbY QbM Qaj QO5 QQ QbP Qab QjZ Qkz Qai QJ Qgr Qac Q69 Qfy Qni Qie Qia QhH Qs6 QxL QaR QN QG Qd8 Qad QnI Qav.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiZ2 input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let a:=Ybm(Ya5(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yl y=Yl u ->Y7 y bs tx msg fence first owns ->
receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->
YhP bs pl rows n bo arr tx log buf msg fence first x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yad x ev ->Y8 a ->
FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X/\Qdr.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop&_&_&_&Ptr&Al&Max&_)
(_&_&Before&After&AW&Core&_&Journal&_)Store Chain N Inv Buf Arena K Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM&Links&W1&W2).
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(Yy4 input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(YmF input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)
as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct Chain as(E&Cur&Spill).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;right;now right).
refine(YiVr cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(YiZ1 cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed
(Yen x a ev eq_refl Buf)Arena RM Lay Links W1 W2).
intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yo(Yl t)stop);rewrite<-(Fin v R),<-End;exact Ptr.
Qed.
End TrackCache.
End QcXa.

Module QcXb.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem YiZ3 sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yem d ->reached Yem d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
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
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Key z/\Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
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
unshelve epose proof(YghX s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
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
destruct(YgzJ u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_&_&_&_&Move&_&Early).

assert(Gap:YtM log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk2 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiY9 bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)boot u last v ca inner ws item kb
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YKX _ _ _ _ _ _ _ Ku)Body)as(Slast&Rend&Cend).
split;[|exact(YdZ s last t bs tx End(Yci s u last bs tx Su Slast))].
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
split;[exact(Move sel RT)|].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhb u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.

Theorem YiZ4 sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
Ya9 boot ws ->w2n(YE bs)+64<=w2n log ->
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yi)as C.
destruct dispatch_after_init_checked as(Closed&Base&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad Root)as(q&st&Q&Init&From).
pose proof(Yc5 Yd3 _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(YiZ3 sel ws kb input ctxt initial k st s t ca lower bs pl rows n bo arr tx log buf msg fence first ret
D Init(Yn _ _ _ _ _ _ From Rd)U P M I Addr K J Floor Call Time Seed).
Qed.
End TrackCache.
End QcXb.

Module QcXc.
Import QcXb Qdr Qux.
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
Import QbJ QYG Qhh Qya Qef Qb6 QeE Qar QT QU Qke Q6A QEF QcMh QyR QcMY Qly QaJ Qap Qbr QaC QaU Qsz QQ QbT Qe8 Qab Qai Qao QJ Qcd Qac QcNR QcUx QcRN QC1 QcV8 QcOa Qni QcOb QhT Qaa QN QdF Qa2 QG Qaz.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YiZ5 sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcR/\root=before_mark Ysg YcR) ->
reached YbB en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YHE h child msg) ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx root h(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)
site args Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(YiKc input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)
site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNe x site _ args p ls rt Here Enter)).
- exact(proj2(YrZ a u h x z Ysg YcR site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8h h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKb x child bs pl rows n bo arr tx log builder msg fence first
(YiAY h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);
cbn[QYG.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qef.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb9 x c _ _ _ _ _ _(Qb6.Ya1 x c _ _ _ _ _ eq_refl)Created)).
destruct(YiZ4 cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv
D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time
(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Yci a x z bs tx Snap
(Yci x c z bs tx(YdZ x x c bs tx eq_refl(Yjj x bs tx))Step))).
Qed.

Theorem YiZ6 sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
let Q:=Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
Q t \/exists m last,reached YbB en YcR m/\Q m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last/\
(exists child,YHE m child msg) /\
(forall site args,YN site(strlit "increment_nonce")args ->
Yhx(before_mark Ysg YcR)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y5C en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbB en YgH w ->YiDc msg a w ev).
{ intros w At;exact(proj2(YiDe input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbB en branch h ->(branch=gc_col \/branch=YcR) ->
exists child,YHE h child msg).
{ intros branch h At Kind;refine(YiDb msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDd msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YiZ5 sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R Body Low M Fr Gap)as Nonce.
destruct(YiU9 cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))
Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcR m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End TrackCache.
End QcXc.

Module QcXd.
Import QcXb Qdr Qux.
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
Import Qhh QNC Qch Qsk Qar QzX QjP Qka QkQ Qqa QT QU Qke Q8J Q6A QyR QcLQ Qkd Qau Qly QaJ Qap Qbr Qaj QaC QaU QCd Qbq QaN QQ Qe8 Qab Qai QfW Qao QJ Qcd Qac Qag QcRP QC1 QcXc QcOO Qni QhT Qaa QN QkE Qa2 QG Qaz QRT QnE.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark Ysg YcR).

Lemma YiZ7 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(YiKe input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywc _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdNv start a YA lower site' x args Map
(Qau.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJa(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
split;[|exact(Yci a x z bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(YiTM cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x(set_locals ls(dec_clock x))z(YBI x(set_locals ls(dec_clock x))eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.

Theorem YiZ8 sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
let Q:=Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
Q t \/exists h z w last v,reached YbB en YcR h/\Q h/\Yl t=Yl z/\
evaluate(YcR,h)=(r,z) /\reached YcR h YhO w/\Q w/\
evaluate(YhO,w)=(v,last) /\Yl t=Yl last/\
((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiZ6 cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaW v ->Q pre).
{ intros pre v Prefix Good.
refine(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h pre _ v YSu
YiD4 Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YiZ7 sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Ysg YcR site args
D Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path Ysg(Seq YhO(panLang.Return(panLang.Const(n2w 1))))w YcR h/\
reached YbB en(Seq YhO(panLang.Return(panLang.Const(n2w 1))))w/\
evaluate(Seq YhO(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDo _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiTr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After z t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiTr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre w Fr Gap
(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiD5 w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End QcXd.

Module QcXe.
Import Qux Qdr QVt.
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
Import alist.
Import extra.
Import QkP QbcV QCx QRD QbcC QbcB Qbc7 QH6 QcM0 Qan Qap QbM QaC Qcb QQ Qab QhH Qqy QN Qad Qav Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiZ9(x:S):=
(((Ykx e x ev ev ev ev ev ev rec watch/\
(Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot e x bs tx)) /\
Yad x ev/\Y8 x) /\record_words e x rec).

Lemma YiZA second early:
w2n rec<=w2n watch ->mapped e ->Yb4 e Yc8 Yc7 YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->
w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Y3u(creation_cut early second)e(YiZ9).
Proof.
intros Level M Layout Floor Fe Gap Front Before After.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yab hp size)).
{ destruct I as((((_&Cell) &Ix&Snap) &Buf&Ga) &Words).
destruct(Ygan x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
assert(Iz:Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YKo cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:QkP.YeP e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
assert(Sz:Qdr.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Yci e x z bs tx Snap
(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz Sz))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc e en second _ M Layout(Ygbd early second e en f args Visit))as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygbp x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo entry(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 entry z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End QcXe.

Module QcXf.
Import Qux Qdr QVt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QkP QJj QHK Qef Qar QY QT QcLu QcLt QcLz QcM3 Qnk Qan QaJ QZ Qap Qaj QaC QgL QXU QpW Qsz QQ Qa8 QsN QnT Qab QVg Q5v Qai Qao QJ Qbw Qcd QcXe QWg QcPN Qni Qnx Qaa QN QkE QG Qam.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiZB sel q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yh guestFn_op_create)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->YN site(strlit "get_account")args ->
YcE(creation_prefix false)e(YiZ9 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Seed&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Yi3h input ctxt s0 k lower a u e x ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi5g start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(YrZ a u e x z Yjh(Yh guestFn_op_create)site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi66 start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi5f start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yim x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(YeV x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YIF input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:YeP e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key/\ YeS c bs key \/
Ye2 c tx 8 20 key/\Ye2 c bs 72 20 key).
{ destruct(Ywd bs tx msg fence first c key Key(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(YfZ c bs tx key(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YoN c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left]. }
destruct(YiTd input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items key rv ws item kb
D M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Time)as(Post&Next).
split.
2:{ exact(Yci e x z bs tx Snap(Yci x c z bs tx
(YdZ x x c bs tx eq_refl(Yjj x bs tx))
(Y7c input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor(proj1 Ic)key Mode Addr))). }
split.
+exact(proj1(YiFg sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key(Ywd bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End QcXf.

Module QcXg.
Import Qux Qdr QVt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QCx QJj Qbb8 Qbc7 Qef QSF Qar QcM3 Qkd Qau Qd3 Qet Qan QaJ Qap QbM Qaj QaC QaU QgF QbEJ Qcb QXU Qbq Quo Qrk QpW QQ Qa8 QbP Qab Qai Qao QJ Qcd Qac Qag Q8h QcR2 QcXf QcXe Qni QDv QcR1 QhH Qvu Qaa QN QG QtX Qav Qa6.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma expand_create_bundle sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->Yex ev rec q ->
YiZ9 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
YiZ9 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiJt start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear
(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiJv start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(YiYn x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:YeP x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(YiYt cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r
Cs Root Here Mx Fr Gap Enter Body Fl Before After
(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))
as((((_&Stored&_) &_) &_) &Step).
assert(Empty:YeP e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cz)(conj Stored(Yci e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.

Lemma YiZC sel ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n YG<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ydp cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
forall q,Yex ev rec q ->YeC ev rec q ->cellP e ev rec q(memory e q) ->
YiZ9 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot e x bs tx).
assert(Shift:forall x z,Yo2 x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap);split.
- exact(Yyp cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- destruct D0 as((_&Dom&Byte&Below) &_).
exact(Yci e x z bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)). }
refine(Ygbe e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(YiZA cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)
e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgI Yjh _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf
Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YiZB cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:YeP e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(Yjj e bs tx)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma YiZD sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n YG<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
Ydp cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target pre r Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(Yj9 e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydn in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YiZC sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)
U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)
as(((_&Stored&Snap) &_) &_).
exact(conj Stored(Yci a e pre bs tx(YdZ a a e bs tx Ea(Yjj a bs tx))Snap)).
Qed.
End TrackCache.
End QcXg.

Module QcXh.
Import Qdr Qux.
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
Import QZ1 Qhh QBd QKx Qef QH6 QNC Qar QY QU Qke QcMT Q6A QVy QyR Qet Qly Qan QaJ QbM Qaj QDW QaC QaU QgF QQ1 Qbq Qsu Quo Qrk QQ QbP Qab Qai Qcg QJ Qcd Qac Qag QcOg QcR5 QC1 QcXd Q7G QcXg QwE Qni QC7 QcQx QhH QeN Qaa QN QG Qaz QtX Qav.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.
Lemma YiZE sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n YG<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ydp cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
w2n(YE bs)+64<=w2n log ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
YIo d e ev rec ->
evaluate(Yff d,e)=(r,t) ->Yaf r ->
(forall en,reached(Yff d)e YbB en ->
YJm a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152) ->
(forall w last v,reached YA a YhO w ->
Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yvu w msg ->evaluate(YhO,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
Ydp cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot w last bs tx) ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot a t bs tx.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain(_&_&Setup)Run Flow Sender Child.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YiZD cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
pose proof(YiK0 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YQb e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(EarlyB t _ Early eq_refl).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Ix&Pass).
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXl d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YNM a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfo pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(Yib a pre en _ _ _ _ _ _ Pass(Yof pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre&Spre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(YdZ a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(YbB,en)=(rr,mid) ->Yaf rr ->
(Ydp cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot a mid bs tx) /\
(Ya3 mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YgV e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(YiZ8 cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Journal(conj Init(conj Ben Sen))BodyRun Good)
as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:YqE rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiDp input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1 Live))))Call Rest F)as Launch.
split;[|right;destruct Cases as[(_&Ret)|(_&Err)];auto].
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct(Child w last v(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call))
Iw Launch Test ChildCase)as(Blast&StepChild).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Blast)
(YdZ a last mid bs tx Exit(Yci a w last bs tx(proj2(proj2 Iw))StepChild))). }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+destruct(Step _ Throw eq_refl)as((Pin&Snap) &_).
exact(conj(pinned_frame cacheTag mid t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Pin)
(YdZ a mid t bs tx Back Snap)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QVy.frame_set_var mid _ val _).
assert(Out:Ydp cacheTag w bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot a w bs tx).
2:{ exact(conj(pinned_frame cacheTag w t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back(proj1 Out))
(YdZ a w t bs tx Back(proj2 Out))). }
destruct(Step _ Call Logic.I)as((Bmid&Smid) &Alt).
pose proof(YdZ a mid post bs tx F Smid)as Spost.
pose proof(pinned_frame cacheTag mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Bmid)as Bpost.
destruct Alt as[St|[E|(ex&E)]].
*assert(Mp:mapped post)by exact(YQ _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr
(YhZ mid post ev rec(f_equal(@Yy HostMemory.HostMemory)F)St)Tail Go)as Refund.
exact(conj(YiTM cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Refund Bpost)
(Yci a post w bs tx Spost
(YiTV cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel post w Bpost Refund))).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y1Z post w _ Hs Tail)as(ret& ->).
split;[|exact(YdZ a post w bs tx ltac:(rewrite(QDW.started_skip post w ret Hs Tail);reflexivity)Spost)].
exact(pinned_frame cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After ltac:(rewrite(QDW.started_skip post w ret Hs Tail);reflexivity)Bpost).
*discriminate E.
Qed.
End TrackCache.
End QcXh.

Module QRA.
Import Qux Qdr.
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
Import QFa QbeE QxJ QI0 QbmP Qar Qcv Qah Qci Qau QcR Qan Qap QaF Qaj Qcs QaC QfQ QQ QgI QRx QdG Qaf Qao QJ Qbw QhH Qqy Qaa QN QdF QG QkT.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YiZF input ctxt s0 k(p:S)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->
sourceBase<=w2n bs ->w2n YG<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p(fun u=>(Ready u/\Step u) /\account_snapshot p u bs tx)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Before After site args Here x b ls rt r y At((Init&Old) &Snap)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yg8)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YXT x y(strlit "run_precompile")args Yg8 ls rt r(w2n hp)C(or_intror(or_introl eq_refl))
Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:Ygd en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yae _ _ _ D)as Base.
assert(Pure:YhI Yg8=true)by(vm_compute;reflexivity).
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)
(Yg8,en)Hit Pure _ _ Run(YY1 r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).

assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below.
destruct Old as(_&item&address&inner& (_&Cache) &_).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
exact(Ygz4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim Above Below Run Flow).
}
split;[|exact(Yci p x y bs tx Snap
(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep))].

split.
- exact(YghB pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child
D Root Ev Fr Low site args Here x Yg8 ls rt r y At Init Enter Run Flow).
- refine(YKo cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr End Align Span Dom Byte _ Before After Keep Old).
+intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(Yap _ _ Cl(Yg8,en)C B _ _ Run).
Qed.
End Prologue.
End TrackCache.
End QRA.

Module QRB.
Import Qux Qdr.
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
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YiZG input ctxt s0 k(x y:S)child floor rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YH child ->YF x child ->scratchStart<=w2n floor ->YgM x child floor ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ready x ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y/\account_snapshot x y bs tx.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgOV x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Low.
refine(YYS input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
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
split;[|exact(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep)].
refine(YKo cacheTag x y hp top bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Align Span Dom Byte _ Before After Keep Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(Yap _ _ C(Yh guestFn_emit_transfer_log,x)(proj1 Mx)B _ _ Run).
Qed.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x/\Step x).
Lemma YiZH(x y:S):
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygh7 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(Yyp cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.

Lemma YiZI input ctxt s0 k(p z:S)child floor lower r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YF p child ->YH child ->scratchStart<=w2n floor ->YgM p child floor ->
(forall w,w2n floor<w2n w ->Ywz p w) ->
Both p ->evaluate(prologue,p)=(r,z) ->Yaf r ->lower<=clock z ->
(forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->Both t/\account_snapshot p t bs tx) ->
(forall site args,YN site(strlit "run_precompile")args ->
YcE prologue p(fun u=>Both u/\account_snapshot p u bs tx)site(strlit "run_precompile")args) ->
Both z/\account_snapshot p z bs tx.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygh6 as Check.
set(Tracked:=fun u=>Both u/\account_snapshot p u bs tx).
assert(Data:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte(Ix&Sx);split;[exact(YiZH x y Eq Dom Byte Ix)|].
exact(Yci p x y bs tx Sx
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y(proj2 Ix)Dom Byte
(fun a _=>f_equal(fun d=>fst d a)Eq))). }
refine(Yup prologue p Tracked Data YGb _ Mp _ Check p r z(reached_root _ _)(conj Init(Yjj p bs tx))Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y3g f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At(Prev&Sx)Enter Body Good.
assert(F:YgM x child floor).
{ apply(Ytv p x child floor Fr Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YP _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcF x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qci.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.

pose proof(YOD pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
destruct(YiZG input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F Before After TablesX
(proj2(YiZH x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body)as(Pin&Snap).
split;[split;[|exact Pin]|].
+exact(Ygh3 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
(set_locals ls(dec_clock x))y child floor rv D M(Yn _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(Yci p x y bs tx Sx(Yci x(set_locals ls(dec_clock x))y bs tx
(YdZ x x(set_locals ls(dec_clock x))bs tx eq_refl(Yjj x bs tx))Snap)).
Qed.
End Prologue.
End TrackCache.
End QRB.

Module QRw.
Import Qux Qdr.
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
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(bs pl rows n bo arr tx log buf msg fence first kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step:=(fun x:S=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Lemma paid_start_frame(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof. exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After). Qed.

Lemma YiZJ(s t:S)ev rec ret:
mapped s ->Ybh s ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->Step z/\account_snapshot en z bs tx) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t/\account_snapshot s t bs tx.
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
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before/\account_snapshot s before bs tx).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
destruct(Keep en z _ Site Entry B Logic.I)as(Pin&Snap).
exact(conj(paid_start_frame z before S0 Pin)
(YdZ s z before bs tx S0(Yci s en z bs tx
(YdZ s s en bs tx Entry(Yjj s bs tx))Snap))).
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
destruct(Keep en z _ Site Entry B eq_refl)as(Pin&Snap).
pose proof(paid_start_frame z st Hst Pin)as Init.
pose proof(proj1 Init)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Hu:Yo u hp)by(unfold Yo;rewrite Keys by(left;reflexivity);exact H).
split.
2:{ refine(YdZ s u before bs tx Res(Yci s st u bs tx
(YdZ s z st bs tx Hst(Yci s en z bs tx
(YdZ s s en bs tx Entry(Yjj s bs tx))Snap))
(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X st u hp Init H D Byte _))).
intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
apply(paid_start_frame u before Res).
refine(YKo cacheTag st u hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
H Hu Al(conj(N.le_refl _)Lim)D Byte _ Before After _ Init).
+intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
4:exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,st)(proj1 Mst)eq_refl _ _ Hand).
4:exact(Keys _(or_intror(or_introl eq_refl))).
4:exact(Keys _(or_intror(or_intror(or_introl eq_refl)))).
all:set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt"));
refine(Yap _ allow _((Yh guestFn_frame_exception),st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Pre as(R&Prev&Snap).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YJD _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
split;[|exact(YdZ s last t bs tx End(Yci s before last bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X before last Prev D Byte Low)))].
apply(paid_start_frame last t End).
apply(Yyp cacheTag before last bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Prev].
exact(conj G(conj D(conj Byte Low))).
Qed.
End Prologue.
End TrackCache.
End QRw.

Module QRC.
Import Qdr Qux.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QEh QeC Qhh QDX QPG Qb6 QKq QgZ QeE Qar QY QT Qah Qau QcR QaJ Qap Qbh QaT QaF Qaj Qa9 Qm5 QaC QxE Qca Qbk QaU QQ QbT Qa8 Qab Qai Qbn Qc8 QdW QdG QzM Qaf Qao Qs5 QJ Qcd QhH Qvu QN8 Qaa QaR QN Qaq QdF QG Qaz Qby QmE QJk.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).


Local Abbreviation move:= (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.

 
Theorem YiZK buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ydp cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Ya9 start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/YiF en bs tx anchor fence first sender) ->
(YcL bs recipient \/YiF en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Y7 t bs tx anchor fence first X ->Step t/\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qs5.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good QeC.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCd input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YHN input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAH start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlF;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yak _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yak _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(rewrite(proj2(Yak _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QPG.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y7U en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Ycf en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcF s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yel en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(YuP en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Yb6 en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcL block key \/YiF en block tx anchor fence first key ->
YcL block key \/YiF m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yqh en m _ _ _ _ _ _ Preserve K)]. }

intro Rt.
assert(Input:Ydp cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(Yyp cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YtM j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(YiYB input ctxt s0 k ws item inner m t v lower buf address(Yse tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient
D At Layout Gap AfterKey(conj Rows Place)Initial U P Run Time Sponge Sender Recipient
(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as((Next&Post) &Snap).
split;[|exact(Yci en m t block tx
(Y1w cacheTag block pl rows n bo arr tx j buf anchor fence first ws kb X en m Old Dom
(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same))Snap)].
split;[exact Rt|].
exists item,address,inner;exact(conj Post(conj Gap0(conj JGap(conj High(conj Next Sep))))).
Qed.

Theorem YiZL buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ydp cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Ya9 start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/Ycb en bs tx anchor fence first sender) ->
(YcL bs recipient \/Ycb en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Y7 t bs tx anchor fence first X ->Step t/\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
exact(YiZK buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To
(YKX _ _ _ _ _ _ _ SR) (YKX _ _ _ _ _ _ _ RR)).
Qed.
Theorem YiZM buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>Ydp cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start prologue en ->
Ya9 start ws ->Step en ->
evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->
Ybu en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient ->
(YcL bs sender \/YiF en bs tx anchor fence first sender) ->
(YcL bs recipient \/YiF en bs tx anchor fence first recipient) ->
forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->
QJ.entry_call s(strlit "move_ether")args body ls rt ->
forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yaf outcome ->
Y7 t bs tx anchor fence first X ->Step t.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT.
exact(proj1(YiZK buf ws X kb input ctxt s0 k lower en r fin ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient
D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT)).
Qed.



End TrackCache.
End QRC.

Module QcXi.
Import Qux Qdr.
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
Import QFa Qhh Qya QOM QRj QPq QON QB2 QQ0 QI0 Qef Qb6 Qtz QeE Qar QY Qgu QT Qah Qda QU QIG Qci QcR Qjt Qan QaJ QZ QbF Qap Qbh QaF Qaj QaC QbI QQ QbT Qab Qai QAU Qaf QAe QJ Qcd Qac QPv QC1 QRz Qni QRA QRB QRw QRC QC7 QhH Qvu Qqy Qaa QN QkE QdF QG QM6 Qad Qbi QaW Qav.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YiZN input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
Ya9 start ws ->w2n YG<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Step entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
Yd7(w2n cr)(globals entry) ->YgM entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Ycv bs tx msg fence first entry recipient ->
Step final/\account_snapshot entry final bs tx.
Proof.
intros D start U P R Work Front Before After Bundle Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YiZJ cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YOD pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(YgK entry p _ _ _ _ _ recipient(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Ygin input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)Key)as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(YhQS input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)Key)as Rel.
pose proof(pinned_frame cacheTag entry p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Bundle)as Initial.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YiZI cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _
(YiZF cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Before After))).
- change(YgM(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbK _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yfva input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(YiZL cacheTag buf ws X kb input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient
D U P Visit Work Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr)
(proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)
(YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A)
Key site s args b ls rt Reach Here Enter outcome t Call Good
(proj1(Rel site s args b ls rt Reach Here Enter outcome t Call Good X(proj1 Initial))))as(Pin&Snap).
split;[split;[|exact Pin]|exact Snap].
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma YiZO ws kb sel input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log buf msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n YG<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached YA a YfE z ->
YWH z ev rec m(n2w 2) ->YiP z(strlit "csnap"::YfD) ->
Y8 z ->Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z ->
Yvu z msg ->evaluate(YfE,z)=(Some(panSem.Return v),last) ->
Ydp cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot z last bs tx.
Proof.
intros D boot builder Work Front Before After U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena((Bank&_&_&Ix&_) &Bundle&Previous)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Reach))as Mz.
destruct(YUH z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(YeV z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiKo YA a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&
Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ynz z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender
(YeL z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(Yn _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At DRun Call)).

assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbD _ _ _ _ At);symmetry;exact(YbD _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Id:Ym1 entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold Yga;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:Ydp cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiZN entry bs pl rows n bo arr tx log buf kb ws sel msg fence first input ctxt s0 k lower entry final child cr m sender ca out
D U P(Yn _ _ _ _ _ _ Site At)Work Front Before After Placed Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Id)Journal Sent To SenderEntry(or_intror Ke))as(Fin&Snap).
assert(Dlast:memaddrs last=memaddrs final)by(now rewrite Dl,Df,De).
assert(Blast:be last=be final)by(now rewrite Bl,Bf,Be0).
assert(Older:forall q,w2n q+8<=scratchStart ->memory last q=memory final q).
{ intros;now rewrite(f_equal fst End:memory last=memory final). }
split.
- exact(Yyp cacheTag final last bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After
(conj(f_equal snd End)(conj Dlast(conj Blast Older)))Fin).
- refine(Yci z entry last bs tx _(Yci entry final last bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel final last Fin Dlast Blast Older))).
refine(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z entry hp Bundle H De Be0 _).
intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(YKo cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al
(conj(N.le_refl _)Lim)De Be0 _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y4U key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia.
Qed.
End TrackCache.
End QcXi.

Module QcXj.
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
Import Qeb QaB Qhh QbkG Qbl5 QDX Qbmy Qw3 Qbep QbmW QEl Qar QY QT QU QcLF QcLE QaJ Qaj QaC QQ Qab QJ Qac Qag QcX8 Qk6 QcUy Qdr Qaa QN Qaq QdF Qas QG Qaz QaQ Qad Qbt QaW Qay.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=YdX 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).

Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.

Theorem YiZP(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->Ycb s bs tx msg fence first addr ->
evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros builder M Before After I A K Run(R&item&address&L& (Placed&Cache) &Gap&J&High&Rows&Sep).
split.
2:{ rename M into Map,I into Ready,A into Addr,K into Safe.
rewrite created_mark_shape in Run.
destruct(YaD created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Ypb in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&
Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybl s tx _ fresh created_row TxRows Member)as(pre&stored&post&TxRowsEq& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yo s hp)in Ptr.
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yx stored=Yx row)
by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yx stored))in Stored;
change(Yj s tx 56=Word(Yx row))in Cell;congruence).
rewrite Val in Slot.
destruct(Yk9 s mid 56 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Mark)
as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yx row))
by(change(Yj(Yl en)tx 56=Word(Yx row));rewrite Entry;exact Cell).
pose proof(Yel s en bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy HostMemory.HostMemory)Entry)(f_equal(@memaddrs 64 HostMemory.HostMemory)Entry)(f_equal(@be 64 HostMemory.HostMemory)Entry)Ready)as LiveE.
refine(YdZ s fin(empty_locals mid)bs tx Exit
(Yci s en fin bs tx(YdZ s s en bs tx Entry(Yjj s bs tx))_)).
exact(YiTh en fin bs pl rows n bo arr tx log builder msg fence first created_row(Yx row)value
(proj1 LiveE)Member Ce Me T(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj K(conj V Body)))))). }
destruct(YSf s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_&Move&_).
split;[exact(Move sel R)|].
destruct(Ygvv s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next&Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(Yk2 s ws bs item(proj1 Cache)Placed))as Base.
apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(Yh0H s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.

Theorem YiZQ input ctxt initial k d(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call boot YA d ->
reached YA d(Yh guestFn_destroy_storage)s ->
w2n(YE bs)+64<=w2n log ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ycb s bs tx msg fence first addr ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Root Path High I K J Run(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Path)as Visit.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(Yi3c input ctxt initial k d s t bs pl rows n bo arr tx log builder msg fence first addr ret
D Root Path M I K J Run)as(_&_& (_&Move) &_).

assert(Gap:YtM log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk2 s ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YVU input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 I)J)
as(Order&Buf&Before&After&Cap).
split;[split;[exact(proj1(Move sel RT))|]|].
2:{ exact(YiY6 bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)boot s t ret inner ws item kb
Map Visit Base Span Gap Order High After I Buf Rows Cache Run). }
destruct(YguS bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)boot s t ret inner ws item kb
Map Visit Base Span Gap Order High After I Buf Rows Cache Run)as(Rend&Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
destruct I as(Rm&Idx&Floors&All).
destruct(YgzG s t bs pl rows n bo arr tx log builder msg fence first ret
M Rm Idx Floors All Order Buf Before After J Cap Run)as(_&_&_&_&_&Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QcXj.

Module QcXk.
Import QcXb QcXj Qdr.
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
Import Qhh Qya Qbep QeE Qar QkY QY QU QcLF QcLE QIG QcLN Qan QaJ QQ QbT Qab Qai QJ Qcd QcUx QcV9 Qni QhH Qaa QN QdF QG Qaz.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiZR sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(Yge,s)=(None,z) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(YVU input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_&_&Before&After&_).
destruct(Yi47 s z m ca(proj1 M)Cm Kind Cell Pre)as
(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&Step&High&DelKeep).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&MarkKeep).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
destruct(YiZQ cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel
D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del
(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&Ab).
destruct(YiZP cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark
(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&Av).
destruct(YiZ4 cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r
D Work HighLog Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia)
(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf&Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(Yci s a b bs tx(YdZ s s a bs tx A(Yjj s bs tx))Ab)as Sb.
pose proof(Yci s c v bs tx(YdZ s b c bs tx B Sb)Av)as Sv.
exact(YdZ s f z bs tx F(Yci s e f bs tx(YdZ s v e bs tx E Sv)Af)).
Qed.
End TrackCache.
End QcXk.

Module QcXl.
Import Qdr Qux.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh Qya Qbew QKx QeE Qar QY Qgu QU QcLE QIG QcLW QyR QaJ QZ Qap Qaj QaC Qsu Quo QQ QcOT Qab Qai QAe QJ Qcd Qac QPv QcR8 QcR9 QC1 Q7G QcXk QcOU Qni QC7 QhH Qvu Qaa QN QkE QG QM6 Qaz Qav.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiZS sel ws kb input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yvu w msg ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
Ydp cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot w last bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YUH w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi4U w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4V msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(Ynz w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
destruct(YiZR cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre
(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin&Snap).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite Bl,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
split.
- exact(Yyp cacheTag z last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj(f_equal snd Data)(conj Dom(conj Byte Older)))Pin).
- exact(Yci w s last bs tx(YdZ w w s bs tx Frame(Yjj w bs tx))
(Yci s z last bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z last Pin Dom Byte Older))).
Qed.

Lemma YiZT sel ws kb input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n(YE bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
Yvu w msg ->evaluate(YhO,w)=(None,mid) ->
exists child z last rv,reached YA a YfE z/\
YWH z ev rec child(n2w 2) /\YiP z(strlit "csnap"::YfD) /\
Y8 z/\Yq9 cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z/\
Yvu z msg/\evaluate(YfE,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last/\account_snapshot w z bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDK w mid ev rec(proj1 Mw)(proj2(YiAV w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
pose proof(Yn _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiDL w s msg Frame Seed Launch)as Start.
destruct(YUH s bs pl rows n bo arr tx log builder msg fence first Start
(Yfo w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi4Q s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi4R input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgV e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YiKE bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YiAW bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeV s ev rec(proj1(proj1(YgV e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(YiK3 a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q&W).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
destruct(YiZR cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre
(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin&Snap).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(YXb input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO(conj Exit(Yci w s z bs tx(YdZ w w s bs tx Frame(Yjj w bs tx))Snap))))))))).
{ pose proof(proj1(YVU input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
split;[|exact(conj Pin(Yci a w z bs tx Previous
(Yci w s z bs tx(YdZ w w s bs tx Frame(Yjj w bs tx))Snap)))].
refine(conj Iz(conj Q(conj W(conj(YiKB z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(Yib a w z _ _ _ _ _ _ Pack
(Yib w s z _ _ _ _ _ _(Yof w s _ _ _ _ _ _ Frame)Step)). }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a YfE z _ D Root Visit(proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yb9 s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End TrackCache.
End QcXl.
