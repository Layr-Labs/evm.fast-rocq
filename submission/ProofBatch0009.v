From Candidate Require Import ProofBatch0008 ProofBatch0000 ProofBatch0003 ProofBatch0005 ProofBatch0001 ProofBatch0007 ProofBatch0004 ProofBatch0006.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Guest Require GasLimit HostMemory Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics Require ast.

Module Qb7R.
Import Base Classical.
Import words byte alignment.
Import lemmas.
Import list rich_list.
Import GasLimit HostMemory.
Import Parameters.
Import panSem.
Import Qcfo Qkx QU.
Import string.
Import mlstring.
Import Qkq.
Open Scope N_scope.

Lemma Yjfm input k j : j<8 ->
get_byte(n2w j) (word_of_bytes false(n2w 0:word 64)
(YaBE input k(COUNT_LIST 8)))false = nthN(k+j)input(n2w 0).
Proof.
intro J;rewrite get_byte_word_of_bytes_le by(change(8<=64 /\ j<8);lia).
assert(cases:j=0 \/ j=1 \/ j=2 \/ j=3 \/ j=4 \/ j=5 \/ j=6 \/ j=7)by lia.
repeat destruct cases as[->|cases];try subst j;reflexivity.
Qed.

Theorem Yh9c {F} (s:state 64 F)input k(dst:word 64)j :
aligned 3 dst=true -> memaddrs s dst -> be s=false -> j<8 ->
memory s dst=Word(word_of_bytes false(n2w 0) (YaBE input k(COUNT_LIST 8))) ->
mem_load_byte(memory s) (memaddrs s) (be s) (dst+n2w j)%w=
Some(nthN(k+j)input(n2w 0)).
Proof.
intros Aligned Mapped Endian J Stored.
assert(Small:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;change(j<18446744073709551616);lia).
assert(Base:byte_align(dst+n2w j)%w=dst).
{ apply(align_add_aligned 3);rewrite Small;auto. }
unfold mem_load_byte;rewrite Base,Stored,Endian.
destruct(classical_dec _)as[|Bad];[|contradiction].
rewrite <- (Yjfm input k j J);f_equal;unfold get_byte;f_equal;f_equal.
unfold byte_index,word_add;rewrite w2n_n2w,Small;change(8*((w2n dst+j)mod 18446744073709551616 mod 8)=8*(j mod 8)).
apply aligned_iff in Aligned;change(w2n dst mod 8=0)in Aligned.
pose proof(w2n_lt dst)as Bound;change(w2n dst<18446744073709551616)in Bound.
assert(Room:w2n dst+j<18446744073709551616)by lia.
rewrite(N.mod_small _ _ Room),N.Div0.add_mod,Aligned,N.add_0_l,N.Div0.mod_mod;reflexivity.
Qed.

Definition YbpB {F} (s:state 64 F)base input bytes :=
forall k,k mod 8=0 -> k<bytes ->
let dst:=(base+n2w k)%w in
aligned 3 dst=true /\ memaddrs s dst /\
memory s dst=Word(word_of_bytes false(n2w 0) (YaBE input k(COUNT_LIST 8))).

Lemma Yh9d {F} (s:state 64 F)base input bytes :
YbpB s base input bytes -> be s=false ->
inputStart+16+bytes<=inputEnd -> Yi7c s base input bytes.
Proof.
intros Words Endian Room i Inside.
set(k:=i/8*8);set(j:=i mod 8).
assert(Split:i=k+j)by(unfold k,j;pose proof(N.div_mod i 8 ltac:(discriminate));lia).
assert(Lane:j<8)by(apply N.mod_lt;discriminate).
destruct(Words k ltac:(unfold k;apply N.Div0.mod_mul)ltac:(lia))as(Aligned & Mapped & Stored).
pose proof(Yh9c s input k(base+n2w k)%w j Aligned Mapped Endian Lane Stored)as Byte.
rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-Split in Byte.
rewrite Byte,Yezo by lia;reflexivity.
Qed.
End Qb7R.

Module QbRk.
Import Base Classical.
Import words byte alignment.
Import rich_list.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ffi.
Import HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qd3 QaeY QU QcSC Qb7R Qcfo Qa7 Qkq Qkx.
Open Scope N_scope.

Definition copy_guard : exp 64 := Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "len")).
Lemma YejF {F} (s:state 64 F)k len :
Ya s(strlit "i") (n2w k) -> Ya s(strlit "len") (n2w len) ->
k<dimword 64 -> len<dimword 64 ->
eval s copy_guard=Some(ValWord(if k<?len then n2w 1 else n2w 0)).
Proof.
intros I L K N;unfold copy_guard;cbn[eval];rewrite I,L;cbn[ValWord word_cmp].
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by assumption;reflexivity.
Qed.

Lemma YejK {F} (s t:state 64 F) : evaluate(copy_step,s)<>(Some panSem.Break,t).
Proof.
unfold copy_step,copy_tail,blob,QT.Yh;cbn[Ast.guestFn_input_blob body].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
match goal with |- context[evaluate(?p,s)]=>rewrite(evaluate_eqn p s)end.
cbn[evaluate_body];unfold sh_mem_load;cbn[nb_op N.eqb].
destruct(eval s _)as[[[addr]| | ]|];try discriminate.
destruct(lookup_kvar _ _ _)as[[[w]| | ]|];try discriminate.
destruct(classical_dec _);try discriminate;destruct(call_FFI _ _ _ _);try discriminate.
apply Qd3.break_free_sound;reflexivity.
Qed.

Lemma YiHf input base k(s t:state 64 HostMemory) :
k mod 8=0 -> k+8<dimword 64 ->
aligned 3(base+n2w k)%w=true -> memaddrs t=memaddrs s ->
YbpB s base input k ->
memory t(base+n2w k)%w=Word(word_of_bytes false(n2w 0) (YaBE input k(rich_list.COUNT_LIST 8))) ->
(forall other,other<>(base+n2w k)%w -> memory t other=memory s other) ->
memaddrs t(base+n2w k)%w -> YbpB t base input(k+8).
Proof.
intros K Size A Dom Prev Written Other Valid j Al LT.
destruct(N.eq_dec j k)as[->|Diff];[repeat split;assumption|].
assert(Before:j<k)by lia.
destruct(Prev j Al Before)as(Align & In & Word).
split;[exact Align|]. split;[rewrite Dom;exact In|].
rewrite Other;[exact Word|]. intro Eq;apply Diff,(proj1(Ydg base j k ltac:(lia)ltac:(lia)));exact Eq.
Qed.

Theorem YfF7 input base len(s t:state 64 HostMemory) :
aligned 3 base=true -> inputStart+16+len<=inputEnd ->
forall k old,k mod 8=0 -> k<=len+7 ->
Ya s(strlit "i") (n2w k) -> Ya s(strlit "len") (n2w len) ->
Ya s(strlit "p")base -> Ya s(strlit "w")old ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain -> YbpB s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
Ya t(strlit "p")base /\ Ya t(strlit "len") (n2w len) /\ YbpB t base input len.
Proof.
intros Align Cap;change(1073741840+len<=1207959552)in Cap;revert s t.
enough(Loop:forall rem k,rem=len+7-k -> forall(s t:state 64 HostMemory)old,
k mod 8=0 -> k<=len+7 ->
Ya s(strlit "i") (n2w k) -> Ya s(strlit "len") (n2w len) ->
Ya s(strlit "p")base -> Ya s(strlit "w")old ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain -> YbpB s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) -> Ya t(strlit "p")base /\ Ya t(strlit "len") (n2w len) /\ YbpB t base input len)
by(intros s t k old;exact(Loop _ k eq_refl s t old)).
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros k -> s t old K Range I L P W Oracle Host Shared Prev Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Small:k+8<dimword 64)by(change(k+8<18446744073709551616);lia).
rewrite(YejF s k len I L ltac:(lia)ltac:(change(len<18446744073709551616);lia))in Run.
destruct(N.ltb_spec k len)as[More|Done].
2:{ change(negb(bool_decide(n2w 0=(n2w 0:word 64))))with false in Run.
injection Run as <-;split;[exact P|split;[exact L|]];intros j Al J;apply Prev;[assumption|lia]. }
change(negb(bool_decide(n2w 1=(n2w 0:word 64))))with true in Run.
destruct(clock s=?0);[discriminate Run|].
destruct(evaluate(copy_step,dec_clock s))as[[r|]mid]eqn:Step.
- destruct r;try discriminate Run.
+ exfalso;exact(YejK _ _ Step).
+ exfalso;pose proof(Yor(strlit "i")copy_step 8 eq_refl(dec_clock s)_ I)as Post.
rewrite Step in Post;exact Post.
- assert(Room:inputStart+16+k+8<=inputEnd)by(change(1073741840+k+8<=1207959552);lia).
assert(Mapped:sh_memaddrs s(n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change((1073741840+k)mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change(1073741824<=1073741840+k<1207959552) ||
change(1073741840+k<18446744073709551616);lia. }
destruct(YgbA input k base old(dec_clock s)mid I P W Oracle Host Mapped Room Step)
as(Written & Others & Valid & Host' & Loc).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & Sh & _ & _ & _ & _ & _ & Oracle').
eapply(IH(len+7-(k+8))ltac:(lia) (k+8)eq_refl mid t
(word_of_bytes false(n2w 0) (YaBE input k(rich_list.COUNT_LIST 8)))).
+ lia.
+ lia.
+ unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Oracle';exact Oracle.
+ exact Host'.
+ rewrite Sh;exact Shared.
+ eapply(YiHf input base k(dec_clock s)mid);try eassumption.
apply(proj1(aligned_add_sub_cor 3 base(n2w k) (conj Align(MOD_0_aligned k 3 K)))).
+ exact Run.
Qed.
End QbRk.

Module Qut.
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

Definition Y2j := Yh guestFn_sha256.
Definition YTQ := Seq(discard "sha256_block" [Var Global(strlit "sha_st");YEy])
(Assign Local(strlit "i") (increment(strlit "i") (n2w 64))).
Definition YbkZ {F} (s:state 64 F) :=
match eval s YEy with Some(Val(Word w))=>heapEnd-w2n w | _=>0 end.
Local Opaque Yi evaluate.
Lemma YlaG {F} (s t:state 64 F) : mapped s -> evaluate(YTQ,s)=(None,t) ->
YbkZ t<YbkZ s.
Proof.
intros M E;pose proof E as Run;unfold YTQ in E;destruct(Ya3 _ _ _ _ E)as(u & C & S).
destruct(YxW _ _ _ _ C)as[_[vs args]];cbn[extra.OPT_MMAP]in args.
destruct(eval s(Var Global(strlit "sha_st"))),(eval s YEy)as[actual|]eqn:ptr;try discriminate args.
cbn[YEy local_arg eval extra.OPT_MMAP]in ptr.
destruct(FLOOKUP(locals s) (strlit "p"))as[[[base]|fs|nm fs]|]eqn:B,
(FLOOKUP(locals s) (strlit "i"))as[[[idx]|gs|nm' gs]|]eqn:I;try discriminate ptr.
pose proof(YaWb s "p" base idx B I)as A.
pose proof(Ye7j s u _ YEy _ M A C)as Valid.
pose proof(Yor(strlit "p")YTQ 0 eq_refl s base B)as K.
pose proof(Yor(strlit "i")YTQ 64 eq_refl s idx I)as Inc.
rewrite Run,(proj1 WORD_ADD_0)in K;rewrite Run in Inc.
unfold YbkZ,YEy;rewrite A,(YaWb _ _ _ _ K Inc),WORD_ADD_ASSOC.
cbn[ValWord];unfold YHs in Valid;unfold word_add at 1;rewrite w2n_n2w;
change(w2n(n2w 64:word 64))with 64;rewrite N.mod_small;
change heapEnd with 33806089704 in *;change(dimword 64)with 18446744073709551616;lia.
Qed.

Definition YdW1 := fold_left YaFd(map strlit
["sha256_state_init";"sha256_block";"bswap64";"st_be32";"st_be64";"sha256_finish"])YaOm.
Lemma Yg6e {F}: @YK0 F YdW1.
Proof. exact(YoB YaFd(@YK0 F) (@YcGV F)_ _(@Ycoy F)). Qed.
Lemma YlaJ {F} : @Ysi F YTQ 1.
Proof. apply(Ybhu YdW1 Yg6e);vm_compute;reflexivity. Qed.

Definition Ye7t := 2*(1+heapEnd).
Lemma Yg6c {F} g : @Ysi F(While g YTQ)Ye7t.
Proof.
intros s r t M E Ok.
set(inv:=fun(st:state 64 F)n=>mapped st /\ n=1+YbkZ st).
assert(Bound:clock s<=2*(1+YbkZ s)+clock t).
{ eapply(YbiZ g YTQ inv 2);[|split;auto|exact E|exact Ok].
intros st n v ret u[T ->]guard nz pos Run Good;split.
- pose proof(YlaJ(dec_clock st)_ _ T Run Good)as Price;cbn[dec_clock clock set_clock]in Price;lia.
- destruct ret as[exit|];[destruct exit|];try lia.
+ exfalso;exact(Ya6A YTQ eq_refl _ _ Run).
+ exists(1+YbkZ u);split;[|split;[exact(YP _ _ _ _ Run T)|reflexivity]].
pose proof(YlaG(dec_clock st)u T Run)as Smaller;change(YbkZ(dec_clock st))with(YbkZ st)in Smaller;lia. }
assert(Cap:YbkZ s<=heapEnd)by
(unfold YbkZ;destruct(eval s YEy)as[[[w]| | ]|];lia).
unfold Ye7t;lia.
Qed.

Definition Yg6j := 18446744181174958418.
Theorem Ylaq {F} : @Y2s F(strlit "sha256")Yg6j.
Proof.
apply(YayY _[(strlit "p",One);(strlit "len",One);(strlit "out",One)]Y2j One);
[vm_compute;reflexivity|].
assert(weaken:forall p n m,@Ysi F p n -> n<=m -> @Ysi F p m)
by(intros p n m P L s r t M E G;pose proof(P s r t M E G);lia).
eapply weaken;[|shelve].
unfold Y2j,Yh;cbn[guestFn_sha256 body].
Ltac sha_quote := match goal with |- @Ysi _ ?p _ =>
let q:=eval vm_compute in(nested_quote YdW1 p)in
lazymatch q with Some ?k=>exact(Ybhu YdW1 Yg6e p k ltac:(vm_compute;reflexivity))end end.
apply YayZ;[sha_quote|];apply Yapv,YayZ;[apply Yg6c|sha_quote].
Unshelve. apply N.le_refl.
Qed.
End Qut.

Module QED.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qwi QpK Qdn QN QT.
Import Ast.
Open Scope N_scope.
Import QaP.
Definition positive_guard key := Cmp Lower(panLang.Const(n2w 0)) (Var Local key) : exp 64.
Lemma YeR7 {F} key(s:state 64 F)v :
eval s(positive_guard key)=Some(ValWord v) -> v<>n2w 0 -> exists w,Ya s key w /\ 0<w2n w.
Proof.
unfold positive_guard;cbn[eval];destruct(FLOOKUP(locals s)key)as[[[w]| | ]|]eqn:W;try discriminate.
cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0.
destruct(N.ltb_spec 0(w2n w));intros[= <-]NZ;[exists w;auto|contradiction].
Qed.
Lemma Ydq6 {F} key rest(s t:state 64 F)w r :
Ya s key w -> framed key rest=true ->
evaluate(Seq(Ywp key)rest,s)=(r,t) -> resumes r -> Ya t key(w-n2w 1)%w.
Proof.
intros V keep E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Ywp key))in E;cbn[Ywp evaluate_body]in E.
assert(A:eval s(Op Sub[Var Local key;panLang.Const(n2w 1)])=Some(ValWord(w-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite V;reflexivity).
rewrite A in E;destruct(is_valid_value _ _ _ _);[|injection E as <- _;contradiction].
change(FLOOKUP(locals t)key=Some(ValWord(w-n2w 1)%w)).
rewrite(Ybl _ _ keep _ _ _ E ok);cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yekd {F} key rest b : framed key rest=true ->
let body:=Seq(Ywp key)rest in @Ycm F YI body b ->
let p:=While(positive_guard key)body in forall(s:state 64 F)r t k,mapped s ->
evaluate(p,s)=(r,t) -> r<>Some TimeOut -> source_work YI p s=Some k ->
k<=YI p+(YI p+b)*Yuf w2n s key.
Proof.
intros keep body paid p s r t k M E good W.
eapply(YnI YI _ _(fun st j=>mapped st /\ j=Yuf w2n st key)b);
[|exact(conj M eq_refl)|exact E|exact good|exact W].
intros st j v res u[Map ->]G nz _ run ok;split.
- intros h H;exact(paid(dec_clock st)res u h Map run ok H).
- destruct(YeR7 _ _ _ G nz)as(w & local & pos).
rewrite(YvB _ _ _ _ local).
assert(pred:w2n(w-n2w 1)%w=w2n w-1)by(rewrite word_sub_w2n;[reflexivity|rewrite word_ls_w2n;change((1<=?w2n w)=true);apply N.leb_le;lia]).
destruct res as[exit|];[destruct exit|];try exact pos.
all:pose proof(Ydq6 key rest(dec_clock st)u w _ local keep run I)as step;
exists(w2n w-1);split;[lia|split;[exact(YP _ _ _ _ run Map)|rewrite(YvB _ _ _ _ step);lia]].
Qed.

Definition YcR7(g:exp 64) :=
match g with Cmp Lower(panLang.Const w) (Var Local k)=>if decide(w=n2w 0)then Some k else None|_=>None end.
Definition YcOV(key:mlstring) (p:prog 64) :=
match p with Assign Local dst(Op Sub[Var Local src;panLang.Const w])=>
bool_decide(dst=key /\ src=key /\ w=n2w 1) | _=>false end.
Lemma YiYn g k : YcR7 g=Some k -> g=positive_guard k.
Proof.
unfold YcR7;repeat match goal with |- context[match ?x with _=>_ end] => destruct x;try discriminate end;intros[= <-];subst;reflexivity.
Qed.
Lemma Yiya k p : YcOV k p=true -> p=Ywp k.
Proof.
unfold YcOV;repeat match goal with |- context[match ?x with _=>_ end] => destruct x;try discriminate end.
intros H;apply bool_decide_spec in H as[-> [-> ->]];reflexivity.
Qed.
Definition YepO callee(g:exp 64) (p:prog 64) : option N :=
match YcR7 g,p with
| Some k,Seq head rest=>if YcOV k head then
if framed k rest then option_map(fun b=>(YI(While g p)+b)*(dimword 64-1)) (YdL callee p)else None else None
| _,_=>None end.
Local Opaque framed YdL YcR7 YcOV.
Lemma Yix9 {F} callee : @Ydk F callee -> forall g p n,
YepO callee g p=Some n -> @Ycm F YI(While g p) (YI(While g p)+n).
Proof.
intros env g p n;unfold YepO;destruct(YcR7 g)as[k|]eqn:G;[|discriminate].
destruct p;try discriminate;destruct(YcOV k p1)eqn:D;[|discriminate].
destruct(framed k p2)eqn:C;[|discriminate].
apply YiYn in G;apply Yiya in D;subst.
destruct(YdL _ _)as[b|]eqn:B;[|discriminate].
intros[= <-]s r t j M E good W.
pose proof(Yekd k p2 b C(Ye7 _ env _ _ B)s r t j M E good W)as Pay.
apply(N.le_trans _ _ _ Pay);apply N.add_le_mono_l,N.mul_le_mono_l;unfold Yuf.
destruct(FLOOKUP _ _)as[[[w]| | ]|];try apply N.le_0_l;pose proof(w2n_lt w)as LT;change(w2n w<18446744073709551616)in LT;lia.
Qed.
Definition YcOW callee := normal_quote_using(YepO callee)callee.
Lemma YfRS {F} callee : @Ydk F callee -> forall p n,YcOW callee p=Some n -> @Ycm F YI p n.
Proof.
intros env p n;apply YAk;[exact env|].
revert p;fix IH 1;intros p;destruct p;cbn[loop_obligations];try exact I;try solve[split;apply IH|apply IH].
- apply Yix9,env.
- destruct o as[[dst[[tag[key h]]|]]|];try exact I;apply IH.
Qed.

Definition YfLE := List.map strlit["fp_pow";"bls_fp_pow";"fp2_pow";"fp12_pow_absx";"g1_mul";"g2_mul";"pair_miller_loop";"fq_mul_small"].
Definition YgKj table name := match FLOOKUP Yi name with Some(_,(p,_))=>YcOW(YaZ table)p | None=>None end.





Definition Ybnc table name := match YgKj table name return Yoa with
|Some n=>table |+ (name,n)|None=>table end.
Local Opaque Yi YcOW.
Lemma YdgL {F} m name : @Ydk F(YaZ m) -> @Ydk F(YaZ(Ybnc m name)).
Proof.
intros env;unfold Ybnc,YgKj;destruct(FLOOKUP Yi name)as[[args[p sh]]|]eqn:L;[|exact env].
destruct(YcOW(YaZ m)p)as[n|]eqn:Q;[|exact env].
intros f ps body ret price D C;unfold YaZ in C;rewrite FLOOKUP_UPDATE in C;destruct(decide _)as[->|diff].
- rewrite L in D;injection D as _ <- _;injection C as <-;exact(YfRS _ env _ _ Q).
- exact(env _ _ _ _ _ D C).
Qed.
Import QbP.
Local Opaque affine_prices Ybnc.
Definition YfLF := List.fold_left Ybnc YfLE(affine_prices 2).
Lemma Yiky {F} : @Ydk F(YaZ YfLF).
Proof.
exact(YoB Ybnc(fun m=>@Ydk F(YaZ m)) (@YdgL F)YfLE(affine_prices 2) (Y7d 2)).
Qed.
End QED.

Module QGy.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Lemma Yb0c {F} dst tag key h f args price handler(s:state 64 F) :
mapped s ->
(forall params p ret ls,FLOOKUP Yi f=Some(params,(p,ret)) ->
YbV(set_locals ls(dec_clock s))p price) ->
@Ycm F YI h handler ->
YbV s(panLang.Call(Some(dst,Some(tag,(key,h))))f args)
(YI(panLang.Call(Some(dst,Some(tag,(key,h))))f args)+(price+handler)).
Proof.
intros M paid catch r t k E good W;rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia];destruct(clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
pose proof(paid ps body ret _ eq_refl res u j R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(bool_decide(m=tag));[destruct(FLOOKUP(eshapes s)m)as[sh|];[destruct(bool_decide(shape_of v=sh) && is_valid_value s Local key v)|]|];try solve[injection W as <-;lia].
match type of W with context[source_work _ h ?entry] =>
destruct(YaQ YI h entry)as[z H];rewrite H in W;
pose proof(catch entry _ _ _ mid E good H)end. injection W as <-;lia.
Qed.

Import Ast.
Import QOO Qrp Qdn.
Definition YbN0(err:mlstring) : prog 64 :=
Seq(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")])
(Raise err(Var Local(strlit "e"))).
Definition Yak0 := YaS5 FEMPTY(strlit "scratch_release").
Lemma Yas8 {F} : @Ydk F(YaZ Yak0).
Proof. apply YbTq;exact YaPI. Qed.
Definition YcsQ := 10.
Lemma Yf5w : YdL(YaZ Yak0) (YbN0(strlit "MptErr"))=Some YcsQ.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdL YcsQ Ydq0.
Definition YcsR := 2+(2+(1+(4+(Ydq0+YcsQ))+2)).
Lemma YjTY {F} (s:state 64 F)hp fp sp :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
YbV s(Yh guestFn__decode_witness_node_mpt)YcsR.
Proof.
intros M P O r t k E ok W;unfold YcsR.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W);intros e V u o h U G H.
refine(Yqr _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z res j Z G' J.
refine(YaA5 _ _ _ _ _ _ _ _ Z G' J).
intros res' z' j';apply Yb0c.
- exact M.
- intros ps p sh ls L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_body")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_witness_node_body,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- YbV ?entry _ _ => exact(YjTK entry hp fp sp M P O)end.
- exact(Ye7(YaZ Yak0)Yas8(YbN0(strlit "MptErr"))YcsQ Yf5w).
Qed.
End QGy.

Module QAi.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Open Scope N_scope.

Import Qaw Qdx Qb6.
Import QGy.
Lemma YGN {F} p q a b(s:state 64 F) :
mapped s -> YbV s p a -> @Ycm F YI q b ->
YbV s(Seq p q) (1+(a+b)).
Proof.
intros M left right r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(left _ _ _ L good J);injection W as <-;change(1+j<=1+(a+b));lia.
- destruct(YaQ YI q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J).
pose proof(right u _ _ _(YP _ _ _ _ L M)E good H).
injection W as <-;change(1+(j+h)<=1+(a+b));lia.
Qed.

Lemma YaNr {F} key sh f args tail a b(s:state 64 F) (post:state 64 F -> Prop) :
mapped s ->
(forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->
let entry:=set_locals ls(dec_clock s)in YbV entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post u) ->
(forall(u:state 64 F)ls,mapped u -> post u -> YbV(set_locals ls u)tail b) ->
YbV s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as <-;lia].
unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi f)as[[ps[body ret]]|]eqn:L;[|injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia];destruct(clock s=?0);[injection W as <-;lia|].
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>
destruct(evaluate(callee_body,entry))as[res u]eqn:R;
assert(ok:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction);
destruct(YaQ YI callee_body entry)as[j J];rewrite J in W;
lazymatch entry with set_locals ?ls _ => destruct(call ps body ret ls eq_refl)as[paid returns]end;
pose proof(paid res u j R ok J)as body_bound;
pose proof(YP _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context[source_work _ tail ?entry] =>
destruct(YaQ YI tail entry)as[z H];rewrite H in W;
destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as <- _;
pose proof(cont u _ mid(returns _ _ R)o final z T good H)end.
injection W as <-;lia.
Qed.

Import Ast.
Import Qdn Qrp.
Definition release_return : prog 64 :=
Seq(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")])
(panLang.Return(Var Local(strlit "nd"))).
Definition Yctk := 1+(2+(2+(2+(1+((5+(YcsR+10))+10))))).
Local Opaque Ydq0 YcsR.
Lemma YjT1 {F} (s:state 64 F) : mapped s -> Y7 s ->
YbV s(Yh guestFn__decode_witness_node)Yctk.
Proof.
intros M A. unfold Yctk.
cbn[Yh guestFn__decode_witness_node body].
match goal with |- YbV _(DecCall ?key ?sh ?f ?args ?q)_ => refine(YaNr key sh f args q 2(2+(2+(1+((5+(YcsR+10))+10))))s(@Y7 F)_ _ _)end;[exact M| |].
- intros ps p ret ls L.
assert(D:FLOOKUP Yi(strlit "scratch_mark")=Some([], (Yh guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;cbn zeta;split.
+ intros r t k;exact(Ye7(YaZ Yak0)Yas8(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
+ intros v u E;rewrite evaluate_eqn in E;cbn[Yh guestFn_scratch_mark body evaluate_body]in E.
destruct(eval _ _);[destruct(_<=?_)|];injection E as _ <-;exact A.
- intros u ls Mu(hp & fp & sp & P & O)r t k E ok W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
refine(Yqr _ _ _ _ _ _ _ _ _ _ U G H);intros nd V' z' o' j Z G' J.
lazymatch type of Z with evaluate(Seq ?p ?q,?entry)=_ => eapply(YGN p q(5+(YcsR+10))10 entry)end;[exact Mu| | |exact Z|exact G'|exact J].
+ apply Yb0c;[exact Mu| |].
* intros ps p sh ls' L.
assert(D:FLOOKUP Yi(strlit "_decode_witness_node_mpt")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(Yh guestFn__decode_witness_node_mpt,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _. match goal with |- YbV ?entry _ _ => exact(YjTY entry hp fp sp Mu P O)end.
* apply(Ye7(YaZ Yak0)Yas8(YbN0(strlit "RlpErr"))10);vm_compute;reflexivity.
+ apply(Ye7(YaZ Yak0)Yas8 release_return 10);vm_compute;reflexivity.
Qed.
End QAi.

Module QbMz.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qwi QpK Qdn QN QT.
Import Ast.
Open Scope N_scope.
Import QED Qrp QAi QaP.
Lemma YeF2 {F} key sh w rest tail b c :
framed key rest=true ->
let body:=Seq(Ywp key)rest in let loop:=While(positive_guard key)body in
@Ycm F YI body b -> @Ycm F YI tail c ->
@Ycm F YI(Dec key sh(panLang.Const w) (Seq loop tail)) (2+(1+((4+(4+b)*w2n w)+c))).
Proof.
intros frame body loop paid after s r t k M E good W.
refine(Yqr key sh(panLang.Const w) (Seq loop tail)s t r k(1+((4+(4+b)*w2n w)+c))_ E good W);intros v[= <-]u o h.
set(entry:=set_var key(ValWord w)s).
apply(YGN loop tail(4+(4+b)*w2n w)c entry M);[|exact after].
intros result final j R nt J.
pose proof(Yekd key rest b frame paid entry result final j M R nt J)as Cost.
assert(local:Ya entry key w)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
rewrite(YvB _ _ _ _ local)in Cost;exact Cost.
Qed.
Definition YfZ2 := match Yh guestFn_fp_pow with
| Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_)))=>b|_=>panLang.Skip end.
Lemma YiPo : YdL(YaZ(affine_prices 2))YfZ2=Some 4189.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdL affine_prices.
Theorem YiPp {F} : @Ycm F YI(Yh guestFn_fp_pow)1073425.
Proof.
intros s r t k M E good W.
change 1073425 with(6+(2+(2+(1+((4+(4+4189)*256)+2))))).
refine(Yqr _ _ _ _ _ _ _ _ _ _ E good W);intros acc Init u o h U ok H.
refine(Yqr _ _ _ _ _ _ _ _ _ _ U ok H);intros start Start z res j Run good' J.
match type of Run with evaluate(Dec ?key ?sh(panLang.Const ?w) (Seq(While _(Seq _ ?rest)) ?tail),?entry)=_ =>
refine(YeF2 key sh w rest tail 4189 2 _ _ _ entry res z j M Run good' J)end.
- vm_compute;reflexivity.
- exact(Ye7(YaZ(affine_prices 2)) (Y7d 2)YfZ2 4189 YiPo).
- apply(Ye7(YaZ(affine_prices 2)) (Y7d 2));vm_compute;reflexivity.
Qed.
End QbMz.

Module QqD.
Import Base.
Import words.
Import lemmas.
Import asm.
Import panLang.
Import panSem.
Import Qdt QU Qdz Qd3 QtJ Qa6m Qa0L Qb3 QQ Qb6 QaH Qay Qoy.
Open Scope N_scope.
Import mlstring.
Import finite_map.
Import string.
Import Qwi QpK Qdn QN QT.
Import Ast.
Open Scope N_scope.
Import QED Qrp QAi QaP.
Import QbMz QbvG QbP.
Local Opaque Yi.
Lemma YmI {F} table f args p sh n :
@Ydk F(YaZ table) -> FLOOKUP Yi f=Some(args,(p,sh)) -> @Ycm F YI p n ->
@Ydk F(YaZ(table |+ (f,n))).
Proof.
intros env found paid g params body ret k D C;unfold YaZ in C;rewrite FLOOKUP_UPDATE in C.
destruct(decide _)as[->|diff];[rewrite found in D;injection D as _ <- _;injection C as <-;exact paid|exact(env _ _ _ _ _ D C)].
Qed.
Definition Ydqd := YfLF |+ (strlit "div64by32",1135) |+ (strlit "fp_pow",1073425).
Lemma Yikz {F} : @Ydk F(YaZ Ydqd).
Proof.
unfold Ydqd;apply(YmI _ _[(strlit "a",Comb[One;One;One;One]);(strlit "e",Comb[One;One;One;One])] (Yh guestFn_fp_pow) (Comb[One;One;One;One])_).
- apply(YmI _ _[(strlit "hi",One);(strlit "lo",One);(strlit "d",One)] (Yh guestFn_div64by32) (Comb[One;One])_);[exact Yiky|vm_compute;reflexivity|].
apply(YdsC(strlit "div64by32") [(strlit "hi",One);(strlit "lo",One);(strlit "d",One)]_(Comb[One;One])1135);vm_compute;reflexivity.
- vm_compute;reflexivity.
- exact YiPp.
Qed.
Definition YfLD := List.map strlit["fp_sqrt";"secp256k1_decompress_r";"fp12_exp_x";"g1_subgroup_check";"g2_subgroup_check"].
Definition Yckp := List.fold_left YtH YfLD Ydqd.
Lemma Yel9 {F} : @Ydk F(YaZ Yckp).
Proof.
exact(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)YfLD Ydqd Yikz).
Qed.
End QqD.

Module QdQ.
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
Local Opaque evaluate Yi.
Lemma Yuw {F} (s t:state 64 F)e v :
evaluate(panLang.Return e,s)=(Some(panSem.Return v),t) -> eval s e=Some v.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e);[destruct(_<=?_)|];intro E;try discriminate E;injection E as -> _;reflexivity.
Qed.
Lemma guard_return {F} (s t:state 64 F)g e p w v :
eval s g=Some(ValWord w) -> evaluate(Seq(If g(panLang.Return e)panLang.Skip)p,s)=(Some(panSem.Return v),t) ->
if bool_decide(w=n2w 0)then evaluate(p,s)=(Some(panSem.Return v),t)else eval s e=Some v.
Proof.
intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E;cbn[ValWord]in E.
destruct(bool_decide _);[rewrite(evaluate_eqn panLang.Skip)in E;exact E|].
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as -> _;reflexivity.
Qed.
Lemma Ybkq {F} (s t:state 64 F)x out : Ya s(strlit "a")x ->
evaluate(Yh guestFn_add_sat,s)=(Some(panSem.Return out),t) ->
exists z,out=ValWord z /\ w2n x<=w2n z.
Proof.
intros X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(sum & u & Val & Run & _).
destruct(YDM _ _ _ _ Val)as(a & b & V & _ & ->).
change(FLOOKUP(locals s) (strlit "a")=Some(ValWord a))in V;rewrite X in V;injection V as <-.
set(st:=set_var(strlit "s") (ValWord(x+b)%w)s)in *.
assert(A:Ya st(strlit "a")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(S:Ya st(strlit "s") (x+b)%w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval st(Cmp Lower(Var Local(strlit "s")) (Var Local(strlit "a")))=
Some(ValWord(if w2n(x+b)%w <? w2n x then n2w 1 else n2w 0)))by
(cbn[eval];rewrite S,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as branch;destruct(N.ltb_spec(w2n(x+b)%w) (w2n x)).
- change(Some(ValWord(n2w 18446744073709551615))=Some out)in branch;injection branch as <-.
eexists;split;[reflexivity|pose proof(w2n_lt x)as Bound;change(w2n x<18446744073709551616)in Bound;change(w2n x<=18446744073709551615);lia].
- change(evaluate(panLang.Return(Var Local(strlit "s")),st)=(Some(panSem.Return out),u))in branch.
apply Yuw in branch;change(FLOOKUP(locals st) (strlit "s")=Some out)in branch;rewrite S in branch;injection branch as <-;eauto.
Qed.

Lemma YegR {F} (s t:state 64 F)x out : code s=Yi -> Ya s(strlit "v")x ->
evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return out),t) ->
exists z,out=ValWord z /\ w2n x<=w2n z.
Proof.
intros C X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(rem & u & Val & Run & _).
cbn[eval extra.OPT_MMAP]in Val;rewrite X in Val;injection Val as <-.
match type of Run with evaluate(_,?entry)=_=>set(st:=entry)in * end.
assert(A:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(R:exists w,Ya st(strlit "r")w)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;eexists;reflexivity).
destruct R as[w R]. assert(G:eval st(Cmp Equal(Var Local(strlit "r")) (panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(w=n2w 0)then n2w 1 else n2w 0)))
by(cbn[eval];rewrite R;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Run)as tail;destruct(bool_decide(w=n2w 0)).
- change(FLOOKUP(locals st) (strlit "v")=Some out)in tail;rewrite A in tail;injection tail as <-;exists x;split;reflexivity.
- cbn[bool_decide]in tail.
destruct(Ya8 _ _ _ _ _ _ _ _ tail)as(args & pc & ls & rt & val & mid & z & Args & L & Call & Return & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,R in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?entry)=_=>destruct(Ybkq entry mid x val ltac:(unfold Ya;vm_compute;reflexivity)Call)as(next & -> & bound)end.
apply Yuw in Return;cbn[eval set_var set_locals locals]in Return;rewrite FLOOKUP_UPDATE in Return;injection Return as <-;eauto.
Qed.
Lemma Yfj8 {F} (s t:state 64 F)x out : code s=Yi -> Ya s(strlit "n")x ->
evaluate(Yh guestFn_words_of,s)=(Some(panSem.Return out),t) ->
exists w,out=ValWord w /\ w2n x<=32*w2n w+31 /\ w2n w<=576460752303423487.
Proof.
intros C X E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & val & mid & z & Args & L & Call & Return & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?entry)=_=>destruct(YegR entry mid x val C ltac:(unfold Ya;vm_compute;reflexivity)Call)as(ceil & -> & bound)end.
apply Yuw in Return;cbn[eval set_var set_locals locals]in Return;rewrite FLOOKUP_UPDATE in Return.
change(Some(ValWord(word_lsr ceil 5))=Some out)in Return;injection Return as <-.
exists(word_lsr ceil 5);split;[reflexivity|];rewrite w2n_lsr;change(2^5)with 32.
pose proof(N.div_mod(w2n ceil)32 ltac:(discriminate));pose proof(N.mod_lt(w2n ceil)32 ltac:(discriminate)).
pose proof(w2n_lt ceil)as top;change(w2n ceil<18446744073709551616)in top;lia.
Qed.
End QdQ.

Module QiG.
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
Local Opaque evaluate.
Lemma Yapq {F} (s:state 64 F)x y a b :
eval s x=Some(ValWord a) -> eval s y=Some(ValWord b) ->
eval s(Op Add[x;y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn[eval extra.OPT_MMAP];rewrite X,Y.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Ltac frame_offsets := let H:=fresh "same_offset" in intro H;lazymatch type of H with(?p+n2w ?x)%w=(?p+n2w ?y)%w=>let B:=fresh "bad" in pose proof(proj1(Ydg p x y ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))H)as B;discriminate B end.
Theorem Yf0e {F} (s t:state 64 F)ev spent left err ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) -> Ya s(strlit "err")err ->
eval s(Ya7(strlit "ev")184)=Some(ValWord spent) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord left) ->
evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->
memory t(ev+n2w 64)%w=panSem.Word(n2w 0) /\
memory t(ev+n2w 184)%w=panSem.Word(spent+left)%w /\
memory t(ev+n2w 160)%w=panSem.Word err.
Proof.
intros Ev Err Spent Left Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Burn & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Clear & Tail').
destruct(YcM _ _ _ _ _ _ Tail')as(z & Flag & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as <- <-|discriminate End].
pose proof(Ydy s _ ev 184 Ev)as A.
destruct(YbE _ _ _ _ _ _ A(Yapq s _ _ _ _ Spent Left)Burn)as(_ & Charged & _).
destruct(Ybi _ _ _ _ Burn)as(Lu & Gu).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
destruct(YbE _ _ _ _ _ _(Ydy u _ ev 64 Eu) (eq_refl:eval u(panLang.Const(n2w 0))=_)Clear)as(_ & Zero & Other).
destruct(Ybi _ _ _ _ Clear)as(Lv & Gv).
assert(Evv:FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Er:eval v(Var Local(strlit "err"))=Some(ValWord err))by(cbn[eval];rewrite Lv,Lu;exact Err).
destruct(YbE _ _ _ _ _ _(Ydy v _ ev 160 Evv)Er Flag)as(_ & Error & Rest).
change(memory z(ev+n2w 64)%w=panSem.Word(n2w 0) /\ memory z(ev+n2w 184)%w=panSem.Word(spent+left)%w /\ memory z(ev+n2w 160)%w=panSem.Word err).
split;[rewrite Rest;[exact Zero|frame_offsets]|split;[rewrite Rest,Other;[exact Charged|frame_offsets|frame_offsets]|exact Error]].
Qed.
End QiG.

Module QoZ.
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
Definition Ykx offset : exp 64 := panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w offset)]).
Lemma Ya0E {F} (s t:state 64 F)e a b addr :
eval s e=Some(ValWord addr) -> evaluate(Store e(Op Add[a;b]),s)=(None,t) ->
forall x,x<>addr -> memory t x=memory s x.
Proof.
intros A E;destruct(Yuk _ _ _ _ E)as(v & V).
destruct(YDM _ _ _ _ V)as(l & r & _ & _ & ->).
exact(proj2(proj2(YbE _ _ _ _ _ _ A V E))).
Qed.
End QoZ.

Module Qhz.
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


Definition Y6r := strlit "rep".
Definition Yf3 := Ya7(strlit "ev").
Definition YaJ7 : exp 64 := Var Local Y6r.
Definition Ydg3 offset op : prog 64 :=
Store(Yfl(strlit "ev")offset) (Op op[Yf3 offset;YaJ7]).
Definition YbxA(tail:prog 64) :=
Seq(Ydg3 64 Add) (Seq(Ydg3 72 Sub) (Seq(Ydg3 192 Sub)tail)).
Definition YbjJ tail : prog 64 :=
Dec Y6r One(Yf3 72)
(Seq(If(Cmp Lower(Yf3 192)YaJ7)
(Assign Local Y6r(Yf3 192))panLang.Skip) (YbxA tail)).
Definition YSV :=
match Yh guestFn_incorporate_child_on_success with
| Seq _(Seq _(Dec _ _ _(Seq _(Seq _(Seq _(Seq _ tail))))))=>tail
| _=>panLang.Skip end.



Lemma Yb5b {F} (s t:state 64 F)ev a e target offset w :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s a=Some(ValWord target) -> eval s(Yf3 offset)=Some(ValWord w) ->
evaluate(Store a e,s)=(None,t) -> (ev+n2w offset)%w<>target ->
(exists v,eval s e=Some(ValWord v)) ->
eval t(Yf3 offset)=Some(ValWord w).
Proof.
intros Ev A ReadSlot Store Dist(v & V).
pose proof(proj2(proj2(YbE _ _ _ _ _ _ A V Store))_ Dist)as Same.
destruct(Ybi _ _ _ _ Store)as(_ & Gl).
assert(Et:FLOOKUP(globals t) (strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
unfold Yf3,Ya7 in *;cbn[eval]in ReadSlot |- *.
rewrite(Ydy s _ _ _ Ev)in ReadSlot;rewrite(Ydy t _ _ _ Et).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite A,V in Store.
cbn[ValWord]in Store;lazymatch type of Store with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)as[m|]end;try discriminate Store;cbn[ValWord]in Store;injection Store as <-.
cbn[set_memory structs memaddrs memory]in Same |- *.
unfold mem_load in ReadSlot |- *;cbn[ValWord mem_load_f set_memory structs memaddrs memory]in ReadSlot |- *;rewrite Same;exact ReadSlot.
Qed.
End Qhz.

Module QY.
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

Definition Yj {F} (s:state 64 F)base offset := memory s(base+n2w offset)%w.
Definition YgoL offset :=
Store(Yfl(strlit "ev")offset) (Op Add[Yf3 offset;Ykx offset]).
Lemma Ym5 {F} (s:state 64 F)addr p w :
eval s addr=Some(ValWord p) -> eval s(panLang.Load One addr)=Some(ValWord w) ->
memory s p=panSem.Word w.
Proof.
intros A E;cbn[eval]in E;rewrite A in E;cbn[ValWord mem_load mem_load_f]in E.
destruct(is_wf_shape _ _)in E;try discriminate E;destruct(classical_dec _)in E;try discriminate E.
injection E;auto.
Qed.
Lemma YcsB {F} (s t:state 64 F)ev child offset :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) -> Ya s(strlit "child")child ->
evaluate(YgoL offset,s)=(None,t) ->
exists a b,Yj s ev offset=panSem.Word a /\ Yj s child offset=panSem.Word b /\
Yj t ev offset=panSem.Word(a+b)%w /\
(forall x,x<>(ev+n2w offset)%w -> memory t x=memory s x).
Proof.
intros Ev Child Run.
pose proof(Ydy s _ ev offset Ev)as P.
pose proof(QU.Ybc s _ _(n2w offset)Child)as Q.
destruct(Yuk _ _ _ _ Run)as(v & V).
destruct(YDM _ _ _ _ V)as(a & b & A & B & ->).
exists a,b;split;[exact(Ym5 _ _ _ _ P A)|].
split;[exact(Ym5 _ _ _ _ Q B)|].
exact(proj2(YbE _ _ _ _ _ _ P V Run)).
Qed.

Definition Ycsz : list N := [64;72;184].
Definition Yali(ev child:word 64) :=
forall i j,List.In i Ycsz -> List.In j Ycsz ->
(child+n2w i)%w<>(ev+n2w j)%w.

Theorem YcLh {F} (s t:state 64 F)ev child ret :
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) -> Ya s(strlit "child")child ->
Yali ev child ->
evaluate(Yh guestFn_incorporate_child_on_error,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\
(forall i,List.In i Ycsz -> exists a b,
Yj s ev i=panSem.Word a /\ Yj s child i=panSem.Word b /\
Yj t ev i=panSem.Word(a+b)%w) /\
(forall x,(forall i,List.In i Ycsz -> x<>(ev+n2w i)%w) -> memory t x=memory s x).
Proof.
intros Ev Child Sep Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & R & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & B & Tail').
destruct(YcM _ _ _ _ _ _ Tail')as(z & A & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_);[injection End as <- <-|discriminate End].
destruct(Ybi _ _ _ _ R)as(Lu & Gu).
destruct(Ybi _ _ _ _ B)as(Lv & Gv).
assert(Eu:FLOOKUP(globals u) (strlit "ev")=Some(ValWord ev))by(rewrite Gu;exact Ev).
assert(Cu:Ya u(strlit "child")child)by(unfold Ya;rewrite Lu;exact Child).
assert(Ev':FLOOKUP(globals v) (strlit "ev")=Some(ValWord ev))by(rewrite Gv;exact Eu).
assert(Cv:Ya v(strlit "child")child)by(unfold Ya;rewrite Lv;exact Cu).
destruct(YcsB _ _ _ _ 64 Ev Child R)as(r & r' & R0 & R1 & R2 & O0).
destruct(YcsB _ _ _ _ 72 Eu Cu B)as(b & b' & B0 & B1 & B2 & O1).
destruct(YcsB _ _ _ _ 184 Ev' Cv A)as(a & a' & A0 & A1 & A2 & O2).
change(memory(empty_locals z))with(memory z).
destruct(Ybi _ _ _ _ A)as(_ & Gz).
split;[change(globals z=globals s);congruence|].
unfold Yj in *;cbn[empty_locals memory set_locals].
split.
- intros i[<-|[<-|[<-|[]]]].
+ exists r,r';rewrite O2,O1 by frame_offsets;auto.
+ exists b,b';rewrite O0 in B0 by frame_offsets;rewrite O0 in B1 by(apply Sep;cbn;auto).
rewrite O2 by frame_offsets;auto.
+ exists a,a';rewrite O1,O0 in A0 by frame_offsets;rewrite O1,O0 in A1 by(apply Sep;cbn;auto);auto.
- intros x Outside;rewrite O2,O1,O0 by(apply Outside;cbn;auto);reflexivity.
Qed.

Definition YS6 : prog 64 :=
Call(Some(None,None)) (strlit "incorporate_child_on_error") [Var Local(strlit "child")].
Example success_merge_site : Yh guestFn_incorporate_child_on_success=
Seq YS6(Seq(YgoL 192) (YbjJ YSV)).
Proof. reflexivity. Qed.
End QY.

Module Qbhp.
Import Base.
Open Scope N_scope.

 
Definition YarE(x:N) := 2*N.log2 x + (if N.odd x then 1 else 0).
Definition Y5J u v := YarE u + YarE v.

Lemma Ykb5 x : 0<x -> N.even x=true ->
YarE(N.div2 x)<YarE x.
Proof.
intros P E;destruct x as[|[p|p|]];try discriminate;try lia.
change(YarE(N.pos p)<YarE(2*N.pos p)).
unfold YarE;rewrite N.log2_double by lia.
destruct(N.odd(N.pos p)),(N.odd(2*N.pos p));lia.
Qed.

Lemma YdIk x y : y<=x -> N.odd x=true -> N.odd y=true ->
YarE(x-y)<YarE x.
Proof.
intros Le X Y. unfold YarE.
rewrite N.odd_sub by exact Le. rewrite X,Y;cbn[xorb].
pose proof(N.log2_le_mono(x-y)x ltac:(lia));lia.
Qed.

Inductive inverse_step : (N*N)%type -> (N*N)%type -> Prop :=
| half_left u v : 0<u -> N.even u=true -> inverse_step(u,v) (N.div2 u,v)
| half_right u v : 0<v -> N.even v=true -> inverse_step(u,v) (u,N.div2 v)
| subtract_left u v : v<=u -> N.odd u=true -> N.odd v=true -> inverse_step(u,v) (u-v,v)
| subtract_right u v : u<v -> N.odd u=true -> N.odd v=true -> inverse_step(u,v) (u,v-u).




Lemma YgcX bits u v : 0<bits -> u<2^bits -> v<2^bits ->
Y5J u v <= 4*bits-2.
Proof.
intros P U V.
assert(B:forall x,x<2^bits -> N.log2 x<bits).
{ intros[|p]H;[exact P|apply N.log2_lt_pow2;lia]. }
pose proof(B u U)as A. assert(C:N.log2 v<bits)by(apply B;exact V).
unfold Y5J,YarE;destruct(N.odd u),(N.odd v);lia.
Qed.

Inductive inverse_trace : (N*N)%type -> N -> (N*N)%type -> Prop :=
| inverse_stop a : inverse_trace a 0 a
| inverse_more a b c n : inverse_step a b -> inverse_trace b n c -> inverse_trace a(N.succ n)c.
End Qbhp.

Module QarD.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.

Lemma Yjkg low high bits : low<2^bits ->
N.lor low(high*2^bits)=low+high*2^bits.
Proof.
intro L;assert(D:N.land low(high*2^bits)=0).
{ apply N.bits_inj;intro i;rewrite N.land_spec,N.bits_0.
destruct(N.lt_ge_cases i bits)as[I|I].
- rewrite N.mul_pow2_bits_low by exact I;apply Bool.andb_false_r.
- rewrite <-(N.mod_small low(2^bits)L)at 1.
rewrite N.mod_pow2_bits_high by exact I;reflexivity. }
rewrite <-N.lxor_lor by exact D;symmetry;apply N.add_nocarry_lxor,D.
Qed.
Definition YQy(lo hi:word 64) := word_or(word_lsr lo 1) (word_lsl hi 63).
Lemma YiZt lo hi : w2n(YQy lo hi)=w2n lo/2 + (w2n hi mod 2)*2^63.
Proof.
unfold YQy,word_or;rewrite w2n_n2w,w2n_lsr.
assert(H:w2n(word_lsl hi 63)=(w2n hi mod 2)*2^63).
{ change(w2n(n2w(w2n hi * 2^63):word 64)=(w2n hi mod 2)*2^63);rewrite w2n_n2w.
change((w2n hi*2^63)mod(2*2^63)=(w2n hi mod 2)*2^63);apply N.mul_mod_distr_r;discriminate. }
rewrite H;change(N.lor(w2n lo/2) ((w2n hi mod 2)*2^63)mod(2^64)=w2n lo/2+(w2n hi mod 2)*2^63).
assert(S:w2n lo/2<2^63)by(apply N.div_lt_upper_bound;[discriminate|exact(w2n_lt lo)]).
rewrite Yjkg by exact S;apply N.mod_small.
pose proof(N.mod_lt(w2n hi)2 ltac:(discriminate)).
change(w2n lo/2<9223372036854775808)in S.
change(w2n lo/2 + w2n hi mod 2 * 9223372036854775808 < 18446744073709551616);lia.
Qed.

Fixpoint limbs_value(xs:list(word 64)) : N :=
match xs with[]=>0 | x::rest=>w2n x+18446744073709551616*limbs_value rest end.
Fixpoint half_limbs(xs:list(word 64)) : list(word 64) :=
match xs with
| []=>[]
| x::rest=>(match rest with[]=>word_lsr x 1 | y::_=>YQy x y end)::half_limbs rest
end.
Lemma Yb0a xs : limbs_value(half_limbs xs)=N.div2(limbs_value xs).
Proof.
rewrite N.div2_div;induction xs as[|x xs IH];[reflexivity|].
destruct xs as[|y ys].
- change(w2n(word_lsr x 1)+0=(w2n x+0)/2);rewrite w2n_lsr,!N.add_0_r;reflexivity.
- change(w2n(YQy x y)+18446744073709551616*limbs_value(half_limbs(y::ys))=
(w2n x+18446744073709551616*limbs_value(y::ys))/2).
rewrite IH,YiZt.
set(z:=limbs_value(y::ys)).
assert(R:z mod 2=w2n y mod 2).
{ unfold z;cbn[limbs_value];replace(18446744073709551616*limbs_value ys)with
((9223372036854775808*limbs_value ys)*2)by ring;apply N.mod_add;discriminate. }
rewrite <-R.
replace(18446744073709551616*z)with((9223372036854775808*z)*2)by ring.
rewrite N.div_add by discriminate. pose proof(N.div_mod z 2 ltac:(discriminate)).
change(w2n x/2 + z mod 2*9223372036854775808 + 18446744073709551616*(z/2)=
w2n x/2+9223372036854775808*z);lia.
Qed.

Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT.
Definition Ydj9 : exp 64 :=
match Yh guestFn_bls_fp_shr1 with panLang.Return e=>e|_=>panLang.Const(n2w 0)end.
Lemma YcZP(w:word 64) : word_or w(n2w 0)=w.
Proof. unfold word_or;change(n2w(N.lor(w2n w)0)=w);rewrite N.lor_0_r,n2w_w2n;reflexivity. Qed.
Lemma Ye7L x y : word_or(word_lsr x 1) (word_or(word_lsl y 63) (n2w 0))=YQy x y.
Proof. rewrite YcZP;reflexivity. Qed.
Lemma Yf4Z {F} (s:state 64 F)a b c d e f :
FLOOKUP(locals s) (strlit "x")=Some(panSem.RStruct(List.map ValWord[a;b;c;d;e;f])) ->
eval s Ydj9=Some(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d;e;f]))).
Proof.
intro X;cbn[Ydj9 Yh guestFn_bls_fp_shr1 body eval extra.OPT_MMAP];rewrite X.
change(Some(panSem.RStruct(List.map ValWord[word_or(word_lsr a 1) (word_or(word_lsl b 63) (n2w 0));word_or(word_lsr b 1) (word_or(word_lsl c 63) (n2w 0));word_or(word_lsr c 1) (word_or(word_lsl d 63) (n2w 0));word_or(word_lsr d 1) (word_or(word_lsl e 63) (n2w 0));word_or(word_lsr e 1) (word_or(word_lsl f 63) (n2w 0));word_lsr f 1]))=Some(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d;e;f])))).
rewrite !Ye7L;reflexivity.
Qed.

Import Qbhp.
End QarD.

Module QaER.
Import Base.
Import words.
Import backend_common.
Import QarD Qbhp.
Open Scope N_scope.
Definition radix : N := 18446744073709551616.
Definition Yci8(y:word 64) := word_xor y(word_sub(n2w 0) (n2w 1)).
Lemma Yh7s y : w2n(Yci8 y)=radix-1-w2n y.
Proof.
unfold Yci8,word_xor;rewrite w2n_n2w.
change((N.lnot(w2n y)64)mod radix=radix-1-w2n y).
assert(L:N.log2(w2n y)<64).
{ destruct(N.eq_dec(w2n y)0)as[->|P];[reflexivity|].
apply N.log2_lt_pow2;[lia|exact(w2n_lt y)]. }
rewrite N.lnot_sub_low by exact L.
change((radix-1-w2n y)mod radix=radix-1-w2n y);apply N.mod_small;unfold radix;lia.
Qed.
Definition YayP(a b c:word 64) :=word_add_carry a(Yci8 b)c.
Lemma Ylqo a b c r k : w2n c<=1 -> YayP a b c=(r,k) ->
w2n k<=1 /\ w2n r+radix*w2n k+w2n b+1=w2n a+radix+w2n c.
Proof.
intros small;unfold YayP,word_add_carry;rewrite Yh7s.
assert(cin:(if decide(c=n2w 0)then 0 else 1)=w2n c).
{ destruct(decide(c=n2w 0))as[->|D];[reflexivity|].
assert(w2n c<>0)by(intro Z;apply D;apply word_eq_w2n;exact Z);lia. }
rewrite cin. set(s:=w2n a+(radix-1-w2n b)+w2n c).
assert(A:w2n a<radix)by exact(w2n_lt a).
assert(B:w2n b<radix)by exact(w2n_lt b).
change(dimword 64)with radix.
destruct(radix<=?s)eqn:D;intros[= <- <-].
- apply N.leb_le in D;change(1<=1 /\ w2n(n2w s:word 64)+radix*1+w2n b+1=w2n a+radix+w2n c).
rewrite w2n_n2w;change(dimword 64)with radix.
replace(s mod radix)with(s-radix).
+ unfold s in *;split;lia.
+ apply N.mod_unique with(q:=1);unfold s,radix in *;lia.
- apply N.leb_gt in D;change(0<=1 /\ w2n(n2w s:word 64)+radix*0+w2n b+1=w2n a+radix+w2n c).
rewrite w2n_n2w,N.mod_small by exact D;unfold s in *;split;lia.
Qed.

Inductive subtraction_chain : list(word 64) -> list(word 64) -> word 64 ->
list(word 64) -> word 64 -> Prop :=
| chain_end c : subtraction_chain[] []c[]c
| chain_limb a b c r k xs ys rs final :
YayP a b c=(r,k) -> subtraction_chain xs ys k rs final ->
subtraction_chain(a::xs) (b::ys)c(r::rs)final.
Fixpoint limb_modulus(xs:list(word 64)) := match xs with[]=>1 | _::rest=>radix*limb_modulus rest end.
Lemma Yaj6 xs : limbs_value xs<limb_modulus xs.
Proof.
induction xs as[|x xs IH];[reflexivity|].
change(w2n x+radix*limbs_value xs<radix*limb_modulus xs).
pose proof(w2n_lt x)as X;change(w2n x<radix)in X;unfold radix in *;lia.
Qed.
Lemma YegZ xs ys c rs f : subtraction_chain xs ys c rs f -> w2n c<=1 ->
w2n f<=1 /\ limb_modulus rs=limb_modulus xs /\
limbs_value rs+limb_modulus xs*w2n f+limbs_value ys+1=limbs_value xs+limb_modulus xs+w2n c.
Proof.
intro run;induction run;intro C.
- cbn[limbs_value limb_modulus];repeat split;lia.
- destruct(Ylqo _ _ _ _ _ C H)as[K L].
destruct(IHrun K)as[F[M T]];split;[exact F|];split;[cbn[limb_modulus];rewrite M;reflexivity|].
cbn[limbs_value limb_modulus];change 18446744073709551616 with radix.
pose proof(f_equal(N.mul radix)T)as S;rewrite !N.mul_add_distr_l in S.
rewrite N.mul_assoc in S;lia.
Qed.
Theorem Ygvk xs ys rs f :
subtraction_chain xs ys(n2w 1)rs f -> limbs_value ys<=limbs_value xs ->
limbs_value rs=limbs_value xs-limbs_value ys /\ w2n f=1.
Proof.
intros Run Le;destruct(YegZ _ _ _ _ _ Run ltac:(reflexivity))as[F[M Eq]].
change(w2n(n2w 1:word 64))with 1 in Eq.
pose proof(Yaj6 rs);rewrite M in H.
destruct(N.eq_dec(w2n f)0)as[Z|Z];[rewrite Z,N.mul_0_r in Eq;lia|].
assert(w2n f=1)as O by lia;rewrite O,N.mul_1_r in Eq;split;lia.
Qed.
End QaER.

Module QaST.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

 
Fixpoint row_result {F} (p:prog 64) (s:state 64 F) : option(v 64) :=
match p with
| Dec x _ initial(Seq(Primitive y op es)rest) =>
match eval s initial with
| None=>None
| Some init=>
let entry:=set_var x init s in
match extra.OPT_MMAP(eval entry)es with
| None=>None
| Some args=>match pan_primop op args with
| None=>None | Some out=>row_result rest(set_var y out entry)end
end
end
| panLang.Return e=>eval s e
| _=>None
end.
 
Fixpoint row_program(p:prog 64) := match p with
| Dec _ _ _(Seq(Primitive _ _ _)rest)=>row_program rest
| panLang.Return _=>true | _=>false end.
Lemma Yc7n {F} p : row_program p=true ->
forall(s t:state 64 F)w,evaluate(p,s)=(Some(panSem.Return w),t) ->
row_result p s=Some w.
Proof.
revert p;fix IH 1;intro p;destruct p;try discriminate;intros Rows st t w E.
- destruct p;try discriminate Rows;destruct p1;try discriminate Rows.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[init|]eqn:I;[|discriminate E].
destruct(bool_decide _)eqn:Sh;[|discriminate E].
set(entry:=set_var m init st).
change(set_locals(locals st |+ (m,init))st)with entry in E.
destruct(evaluate(Seq(Primitive m0 p l)p2,entry))as[r u]eqn:R in E;injection E as Rw _;subst r.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Primitive _ _ _))in R;cbn[evaluate_body]in R.
destruct(extra.OPT_MMAP(eval entry)_)as[args|]eqn:A;[|discriminate R].
destruct(pan_primop _ args)as[out|]eqn:O;[|discriminate R].
destruct(is_valid_value _ _ _ _)eqn:Valid;[|discriminate R].
cbn[row_result];rewrite I;fold entry;rewrite A,O.
exact(IH p2 Rows _ _ _ R).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[v0|]eqn:V;[|discriminate E].
destruct(_<=?_)in E;[injection E as <- _;exact V|discriminate E].
Qed.

Import asm.
Definition YaE5 : exp 64 :=panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition word_pair(a b:word 64) :=panSem.RStruct[ValWord a;ValWord b].
Definition Yayb {F} (s:state 64 F)key r k :=
set_var key(word_pair r k) (set_var key(word_pair(n2w 0) (n2w 0))s).
Definition YaN0(e:exp 64) := Op Xor[e;Op Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]].
Lemma YlTP(w:word 64) : word_xor w(n2w 0)=w.
Proof. unfold word_xor;change(n2w(N.lxor(w2n w)0)=w);rewrite N.lxor_0_r,n2w_w2n;reflexivity. Qed.
Lemma YiDK {F} (s:state 64 F)e w : eval s e=Some(ValWord w) ->
eval s(YaN0 e)=Some(ValWord(Yci8 w)).
Proof.
intro W;cbn[YaN0 eval extra.OPT_MMAP];rewrite W.
change(Some(ValWord(word_xor w(word_xor(word_sub(n2w 0) (n2w 1)) (n2w 0))))=Some(ValWord(Yci8 w))).
rewrite YlTP;reflexivity.
Qed.
Lemma YbjB {F} (s:state 64 F)key a b ci rest x y c r k :
let entry:=set_var key(word_pair(n2w 0) (n2w 0))s in
eval entry a=Some(ValWord x) -> eval entry b=Some(ValWord y) ->
eval entry ci=Some(ValWord c) -> YayP x y c=(r,k) ->
row_result(Dec key(Comb[One;One])YaE5
(Seq(Primitive key panLang.AddCarry[a;YaN0 b;ci])rest))s=
row_result rest(Yayb s key r k).
Proof.
intros entry A B C D;cbn[row_result].
change(eval s YaE5)with(Some(word_pair(n2w 0) (n2w 0))).
cbn iota;fold entry;cbn[extra.OPT_MMAP];rewrite A,(YiDK _ _ _ B),C.
destruct(YayP x y c)as[u v]eqn:V;injection D as <- <-.
unfold YayP in V.
change(match(let '(lo,hi):=word_add_carry x(Yci8 y)c in Some(word_pair lo hi))with
| Some z=>row_result rest(set_var key z entry)|None=>None end=row_result rest(Yayb s key u v)).
rewrite V;reflexivity.
Qed.

Ltac YkF :=
cbn[eval Yayb set_var set_locals locals];
rewrite ?FLOOKUP_UPDATE;repeat match goal with
| H:FLOOKUP(locals _)_=Some _ |- _=>progress rewrite ?H
end;reflexivity.

Theorem Yfgm {F} (s t:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3 w :
FLOOKUP(locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord[a0;a1;a2;a3])) ->
FLOOKUP(locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord[b0;b1;b2;b3])) ->
evaluate(Yh guestFn_u256_sub,s)=(Some(panSem.Return w),t) ->
exists rs k,subtraction_chain[a0;a1;a2;a3] [b0;b1;b2;b3] (n2w 1)rs k /\
w=panSem.RStruct(List.map ValWord rs).
Proof.
intros A B E;pose proof(Yc7n(Yh guestFn_u256_sub)eq_refl s t w E)as Q.
destruct(YayP a0 b0(n2w 1))as[r0 k0]eqn:L0.
destruct(YayP a1 b1 k0)as[r1 k1]eqn:L1.
destruct(YayP a2 b2 k1)as[r2 k2]eqn:L2.
destruct(YayP a3 b3 k2)as[r3 k3]eqn:L3.
exists[r0;r1;r2;r3],k3;split.
- repeat first[apply chain_end|eapply chain_limb;[eassumption|]].
- cbn[Yh guestFn_u256_sub body]in Q;fold YaE5 in Q.
fold(YaN0(RField 0(Var Local(strlit "b"))))in Q.
fold(YaN0(RField 1(Var Local(strlit "b"))))in Q.
fold(YaN0(RField 2(Var Local(strlit "b"))))in Q.
fold(YaN0(RField 3(Var Local(strlit "b"))))in Q.
erewrite(YbjB _ _ _ _ _ _ a0 b0(n2w 1)r0 k0)in Q;[|YkF|YkF|YkF|exact L0].
erewrite(YbjB _ _ _ _ _ _ a1 b1 k0 r1 k1)in Q;[|YkF|YkF|YkF|exact L1].
erewrite(YbjB _ _ _ _ _ _ a2 b2 k1 r2 k2)in Q;[|YkF|YkF|YkF|exact L2].
erewrite(YbjB _ _ _ _ _ _ a3 b3 k2 r3 k3)in Q;[|YkF|YkF|YkF|exact L3].
cbn[row_result eval extra.OPT_MMAP Yayb set_var set_locals locals]in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;reflexivity.
Qed.

Theorem YhMC {F} (s t:state 64 F)a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 w :
FLOOKUP(locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord[a0;a1;a2;a3;a4;a5])) ->
FLOOKUP(locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord[b0;b1;b2;b3;b4;b5])) ->
evaluate(Yh guestFn_bls_fp_sub_raw,s)=(Some(panSem.Return w),t) ->
exists rs k,subtraction_chain[a0;a1;a2;a3;a4;a5] [b0;b1;b2;b3;b4;b5] (n2w 1)rs k /\
w=panSem.RStruct(List.map ValWord(rs++[k])).
Proof.
intros A B E;pose proof(Yc7n(Yh guestFn_bls_fp_sub_raw)eq_refl s t w E)as Q.
destruct(YayP a0 b0(n2w 1))as[r0 k0]eqn:L0.
destruct(YayP a1 b1 k0)as[r1 k1]eqn:L1.
destruct(YayP a2 b2 k1)as[r2 k2]eqn:L2.
destruct(YayP a3 b3 k2)as[r3 k3]eqn:L3.
destruct(YayP a4 b4 k3)as[r4 k4]eqn:L4.
destruct(YayP a5 b5 k4)as[r5 k5]eqn:L5.
exists[r0;r1;r2;r3;r4;r5],k5;split.
- repeat first[apply chain_end|eapply chain_limb;[eassumption|]].
- cbn[Yh guestFn_bls_fp_sub_raw body]in Q;fold YaE5 in Q.
fold(YaN0(RField 0(Var Local(strlit "b"))))in Q.
fold(YaN0(RField 1(Var Local(strlit "b"))))in Q.
fold(YaN0(RField 2(Var Local(strlit "b"))))in Q.
fold(YaN0(RField 3(Var Local(strlit "b"))))in Q.
fold(YaN0(RField 4(Var Local(strlit "b"))))in Q.
fold(YaN0(RField 5(Var Local(strlit "b"))))in Q.
erewrite(YbjB _ _ _ _ _ _ a0 b0(n2w 1)r0 k0)in Q;[|YkF|YkF|YkF|exact L0].
erewrite(YbjB _ _ _ _ _ _ a1 b1 k0 r1 k1)in Q;[|YkF|YkF|YkF|exact L1].
erewrite(YbjB _ _ _ _ _ _ a2 b2 k1 r2 k2)in Q;[|YkF|YkF|YkF|exact L2].
erewrite(YbjB _ _ _ _ _ _ a3 b3 k2 r3 k3)in Q;[|YkF|YkF|YkF|exact L3].
erewrite(YbjB _ _ _ _ _ _ a4 b4 k3 r4 k4)in Q;[|YkF|YkF|YkF|exact L4].
erewrite(YbjB _ _ _ _ _ _ a5 b5 k4 r5 k5)in Q;[|YkF|YkF|YkF|exact L5].
cbn[row_result eval extra.OPT_MMAP Yayb set_var set_locals locals]in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;reflexivity.
Qed.

Theorem YlEV {F} (s t:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3 w :
let xs:=[a0;a1;a2;a3]in let ys:=[b0;b1;b2;b3]in
FLOOKUP(locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord xs)) ->
FLOOKUP(locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord ys)) ->
evaluate(Yh guestFn_u256_sub,s)=(Some(panSem.Return w),t) ->
limbs_value ys<=limbs_value xs -> exists rs,
w=panSem.RStruct(List.map ValWord rs) /\ limbs_value rs=limbs_value xs-limbs_value ys.
Proof.
intros xs ys A B E order;destruct(Yfgm s t a0 a1 a2 a3 b0 b1 b2 b3 w A B E)
as(rs & k & chain & out).
destruct(Ygvk _ _ _ _ chain order)as[diff carry].

exists rs;split;assumption.
Qed.
End QaST.

Module QazW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.


Import asm.
Import Qbhp Qb3 QaH Qay QQ QaY QbP Qex Qkn Qb6 Qdn Qdx.
Definition YO3 key n : exp 64 :=RField n(Var Local key).
Definition Yc9D key n : exp 64 :=panLang.Shift ast.Lsr(YO3 key n) (panLang.Const(n2w 1)).
Definition Ya6r key n : exp 64 := Op Or[Yc9D key n;
panLang.Shift ast.Lsl(YO3 key(N.succ n)) (panLang.Const(n2w 63))].
Definition YcBo key :=panLang.RStruct[Ya6r key 0;Ya6r key 1;Ya6r key 2;Yc9D key 3].
Definition Yaf7 key : exp 64 :=Cmp Equal(Op And[YO3 key 0;panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition YaBv key aux :=Seq(Assign Local key(YcBo key))
(panLang.Call(Some(Some(Local,aux),None)) (strlit "mod_half") [Var Local aux;Var Local(strlit "m")]).




Definition YhX {F} (s:state 64 F)key xs := FLOOKUP(locals s)key=Some(panSem.RStruct(List.map ValWord xs)).
Lemma YcBp {F} (s:state 64 F)key a b c d :
YhX s key[a;b;c;d] ->
eval s(YcBo key)=Some(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d]))).
Proof.
unfold YhX;intro H;cbn[YcBo Ya6r Yc9D YO3 eval extra.OPT_MMAP];rewrite H.
change(Some(panSem.RStruct(List.map ValWord[word_or(word_lsr a 1) (word_or(word_lsl b 63) (n2w 0));
word_or(word_lsr b 1) (word_or(word_lsl c 63) (n2w 0));word_or(word_lsr c 1) (word_or(word_lsl d 63) (n2w 0));word_lsr d 1]))=
Some(panSem.RStruct(List.map ValWord(half_limbs[a;b;c;d])))).
rewrite !Ye7L;reflexivity.
Qed.
Lemma YhwA {F} (s:state 64 F)key a b c d w :
YhX s key[a;b;c;d] -> eval s(Yaf7 key)=Some(ValWord w) -> w<>n2w 0 ->
limbs_value[a;b;c;d]<>1.
Proof.
intros H G NZ One;change(w2n a+radix*limbs_value[b;c;d]=1)in One.
assert(U:w2n a=1)by(unfold radix in One;lia).
assert(a=n2w 1)as -> by(apply word_eq_w2n;exact U).
unfold YhX in H;cbn[Yaf7 YO3 eval extra.OPT_MMAP]in G;rewrite H in G.
change(Some(ValWord(n2w 0))=Some(ValWord w))in G;injection G as Eq;apply NZ;symmetry;exact Eq.
Qed.
Local Opaque evaluate.
Lemma YhTu {F} (s t:state 64 F)key dst xs fn es r : key<>dst ->
YhX s key xs -> evaluate(panLang.Call(Some(Some(Local,dst),None))fn es,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> YhX t key xs /\ r=None.
Proof.
intros D H E[->| ->];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(extra.OPT_MMAP _ _);try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|];try discriminate E;
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E;
destruct(evaluate(p,_))as[[r|]u];try destruct r;try discriminate E;
destruct(negb _)eqn:Check;try discriminate E;destruct(is_valid_value _ _ _ _)eqn:Valid;try discriminate E.
injection E as <-;split;[|reflexivity];unfold YhX;cbn[set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact H.
Qed.
Lemma YiZl {F} (s t:state 64 F)key aux a b c d r :
key<>aux -> YhX s key[a;b;c;d] -> evaluate(YaBv key aux,s)=(r,t) ->
r=None \/ r=Some panSem.Continue -> YhX t key(half_limbs[a;b;c;d]).
Proof.
intros D H E back;unfold YaBv in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E.
rewrite(YcBp _ _ _ _ _ _ H)in E.
destruct(is_valid_value _ _ _ _)eqn:V;[|destruct back as[->| ->];discriminate E].
eapply(fun K=>proj1(YhTu _ _ _ _ _ _ _ _ D K E back)).
unfold YhX;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yf5b x : 1<x -> 0<N.div2 x /\ N.log2(N.div2 x)<N.log2 x.
Proof.
destruct x as[|[p|p|]];intros P;try solve[inversion P].
- change(0<N.pos p /\ N.log2(N.pos p)<N.log2(2*N.pos p+1)).
rewrite N.log2_succ_double by lia;lia.
- change(0<N.pos p /\ N.log2(N.pos p)<N.log2(2*N.pos p)).
rewrite N.log2_double by lia;lia.
Qed.
Definition Ye7G {F} key(s:state 64 F)n := mapped s /\
exists a b c d,YhX s key[a;b;c;d] /\ 0<limbs_value[a;b;c;d] /\
n=N.log2(limbs_value[a;b;c;d]).
Definition YacX key aux :=While(Yaf7 key) (YaBv key aux).
Lemma Ylbk {F} key aux price : key<>aux ->
@Ycm F YI(YaBv key aux)price ->
forall(s:state 64 F)r t k n,Ye7G key s n -> evaluate(YacX key aux,s)=(r,t) -> r<>Some TimeOut ->
source_work YI(YacX key aux)s=Some k ->
k<=YI(YacX key aux)+(YI(YacX key aux)+price)*n.
Proof.
intros D Cost s r t k n I E nt W.
apply(YnI YI(Yaf7 key) (YaBv key aux) (@Ye7G F key)price)
with(s:=s)(r:=r)(t:=t);try assumption.
intros st z v o u(M & a & b & c & d & A & P & ->)G NZ Clock B ok.
split;[intros j J;exact(Cost(dec_clock st)_ _ _ M B ok J)|].
pose proof(YhwA _ _ _ _ _ _ _ A G NZ)as NotOne.
destruct(Yf5b(limbs_value[a;b;c;d])ltac:(lia))as[Pos Less].
assert(step:o=None \/ o=Some panSem.Continue ->
exists n,n<N.log2(limbs_value[a;b;c;d]) /\ Ye7G key u n).
{ intro back;pose proof(YiZl(dec_clock st)u key aux a b c d o D A B back)as post.
exists(N.log2(N.div2(limbs_value[a;b;c;d])));split;[lia|].
split;[exact(YP _ _ _ _ B M)|].
exists(YQy a b),(YQy b c),(YQy c d),(word_lsr d 1).
split;[exact post|].
change(0<limbs_value(half_limbs[a;b;c;d]) /\
N.log2(N.div2(limbs_value[a;b;c;d]))=N.log2(limbs_value(half_limbs[a;b;c;d]))).
rewrite Yb0a;auto. }
destruct o as[o|];[destruct o|];try(apply step;auto);lia.
Qed.

Import QpK.
Definition YiZo := [strlit "u256_add_carry";strlit "mod_half"].
Definition YcSh := List.fold_left YtH YiZo FEMPTY.
Lemma Yf5g {F} : @Ydk F(YaZ YcSh).
Proof.
apply(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)).
intros f args p ret n L Q;unfold YaZ in Q;rewrite FLOOKUP_EMPTY in Q;exact(@YaPI F _ _ _ _ _ L Q).
Qed.
Local Opaque YcSh.
Definition Yb0b key aux :=
option_map(fun body=>let g:=YI(YacX key aux)in g+(g+body)*255)
(YdL(YaZ YcSh) (YaBv key aux)).
Theorem YiZp {F} key aux price : key<>aux -> Yb0b key aux=Some price ->
forall(s:state 64 F)a b c d,mapped s -> YhX s key[a;b;c;d] ->
0<limbs_value[a;b;c;d] -> YbV s(YacX key aux)price.
Proof.
intros D Q s a b c d M A P r t k E nt W;unfold Yb0b in Q.
destruct(YdL _ _)as[cost|]eqn:C;[|discriminate Q];injection Q as <-.
pose proof(Yaj6[a;b;c;d])as V;change(limbs_value[a;b;c;d]<2^256)in V.
apply(proj1(N.log2_lt_pow2 _ _ P))in V.
apply N.le_trans with(m:=YI(YacX key aux)+
(YI(YacX key aux)+cost)*(N.log2(limbs_value[a;b;c;d]))).
- eapply(@Ylbk F _ _ _ D(@Ye7 F _ Yf5g _ _ C)s r t k);try assumption.
split;[exact M|];exists a,b,c,d;auto.
- set(g:=YI(YacX key aux)).
change(g+(g+cost)*(N.log2(limbs_value[a;b;c;d]))<=g+(g+cost)*255).
apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End QazW.

Module QazA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import QaST QazW.
Definition packed(xs:list(word 64)) :=panSem.RStruct(List.map ValWord xs).
Local Opaque evaluate.
Lemma YalV {F} (s:state 64 F)key a b ci rest x y c r k :
let entry:=set_var key(word_pair(n2w 0) (n2w 0))s in
eval entry a=Some(ValWord x) -> eval entry b=Some(ValWord y) -> eval entry ci=Some(ValWord c) ->
word_add_carry x y c=(r,k) ->
fst(evaluate(Dec key(Comb[One;One])YaE5
(Seq(Primitive key panLang.AddCarry[a;b;ci])rest),s))=
fst(evaluate(rest,Yayb s key r k)).
Proof.
intros entry A B C D;rewrite evaluate_eqn;cbn[evaluate_body].
change(eval s YaE5)with(Some(word_pair(n2w 0) (n2w 0))).
cbn iota;match goal with |- context[bool_decide ?P]=>assert(Sh:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite Sh end.
change(set_locals(locals s |+ (key,word_pair(n2w 0)(n2w 0)))s)with entry.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(Primitive _ _ _));cbn[evaluate_body extra.OPT_MMAP];rewrite A,B,C;cbn[option.OPTION_BIND].
change(pan_primop panLang.AddCarry[ValWord x;ValWord y;ValWord c])with
(let '(lo,hi):=word_add_carry x y c in Some(word_pair lo hi));rewrite D.
assert(V:is_valid_value entry Local key(word_pair r k)=true).
{ unfold entry,is_valid_value;cbn[lookup_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;destruct(decide _);[apply bool_decide_spec;reflexivity|contradiction]. }
rewrite V;change(set_var key(word_pair r k)entry)with(Yayb s key r k).
destruct(evaluate(rest,Yayb s key r k));reflexivity.
Qed.
Theorem Yhw9 {F} (s:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3 :
YhX s(strlit "a") [a0;a1;a2;a3] -> YhX s(strlit "b") [b0;b1;b2;b3] ->
exists r0 r1 r2 r3 k,fst(evaluate(Yh guestFn_u256_add_carry,s))=
Some(panSem.Return(packed[r0;r1;r2;r3;k])).
Proof.
unfold YhX;intros A B.
destruct(word_add_carry a0 b0(n2w 0))as[r0 k0]eqn:L0.
destruct(word_add_carry a1 b1 k0)as[r1 k1]eqn:L1.
destruct(word_add_carry a2 b2 k1)as[r2 k2]eqn:L2.
destruct(word_add_carry a3 b3 k2)as[r3 k3]eqn:L3.
exists r0,r1,r2,r3,k3;cbn[Yh guestFn_u256_add_carry body];fold YaE5.
erewrite(YalV _ _ _ _ _ _ a0 b0(n2w 0)r0 k0);[|YkF|YkF|YkF|exact L0].
erewrite(YalV _ _ _ _ _ _ a1 b1 k0 r1 k1);[|YkF|YkF|YkF|exact L1].
erewrite(YalV _ _ _ _ _ _ a2 b2 k1 r2 k2);[|YkF|YkF|YkF|exact L2].
erewrite(YalV _ _ _ _ _ _ a3 b3 k2 r3 k3);[|YkF|YkF|YkF|exact L3].
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP Yayb set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QazA.

Module QeT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Definition quad a b c d:=packed[a;b;c;d].
Definition YgM :=Comb[One;One;One;One].
Definition YbrL :=Comb[One;One;One;One;One].
Definition pair_args(x y:mlstring) (a b:v 64) := FEMPTY |+ (x,a) |+ (y,b).
Local Opaque Yi evaluate.
Lemma YcrU progname x y p sh a b c d e f g h : x<>y ->
FLOOKUP Yi progname=Some([(x,YgM);(y,YgM)],(p,sh)) ->
lookup_code Yi progname[quad a b c d;quad e f g h]=
Some(p,(pair_args x y(quad a b c d)(quad e f g h),sh)).
Proof.
intros D L;unfold lookup_code;rewrite L.
match goal with |- context[bool_decide ?P]=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite Q end.
destruct(list.ALL_DISTINCT _)eqn:T;[reflexivity|].
exfalso;cbn[list.ALL_DISTINCT list.MAP List.map fst list.MEM]in T.
assert(Q0:bool_decide(x=y)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite Q0 in T;discriminate.
Qed.
Definition YcQI key :=panLang.RStruct[Ya6r key 0;Ya6r key 1;Ya6r key 2;Ya6r key 3].
Lemma YfZf {F} (s:state 64 F)key a b c d k :
YhX s key[a;b;c;d;k] -> eval s(YcQI key)=
Some(quad(YQy a b)(YQy b c)(YQy c d)(YQy d k)).
Proof.
unfold YhX;intro H;cbn[YcQI Ya6r Yc9D YO3 eval extra.OPT_MMAP];rewrite H.
change(Some(quad(word_or(word_lsr a 1)(word_or(word_lsl b 63)(n2w 0)))
(word_or(word_lsr b 1)(word_or(word_lsl c 63)(n2w 0)))
(word_or(word_lsr c 1)(word_or(word_lsl d 63)(n2w 0)))
(word_or(word_lsr d 1)(word_or(word_lsl k 63)(n2w 0))))=
Some(quad(YQy a b)(YQy b c)(YQy c d)(YQy d k))).
rewrite !Ye7L;reflexivity.
Qed.
Definition YeUR(res:option(result 64)) :=
res=Some TimeOut \/ exists a b c d,res=Some(panSem.Return(quad a b c d)).
Definition Ycom:=match Yh guestFn_mod_half with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma Yd8G : FLOOKUP Yi(strlit "u256_add_carry")=
Some([(strlit "a",YgM);(strlit "b",YgM)],(Yh guestFn_u256_add_carry,YbrL)).
Proof. vm_compute;reflexivity. Qed.

Lemma YiZq {F} (s:state 64 F)a b c d e f g h :
code s=Yi -> YhX s(strlit "x") [a;b;c;d] ->
YhX s(strlit "m") [e;f;g;h] ->
YeUR(fst(evaluate(Ycom,s))).
Proof.
intros C X M;unfold YhX in X,M.
change(FLOOKUP(locals s) (strlit "x")=Some(quad a b c d))in X;
change(FLOOKUP(locals s) (strlit "m")=Some(quad e f g h))in M.
unfold Ycom;cbn[Yh guestFn_mod_half body];fold(YcQI(strlit "s")).
rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP];rewrite X,M,C.
cbn[option.OPTION_BIND];rewrite(YcrU(strlit "u256_add_carry") (strlit "a") (strlit "b") (Yh guestFn_u256_add_carry)YbrL a b c d e f g h ltac:(discriminate)Yd8G).
destruct(clock s=?0);[left;reflexivity|];rewrite fix_clock_evaluate.
set(entry:=set_locals(pair_args(strlit "a") (strlit "b") (quad a b c d) (quad e f g h)) (dec_clock s)).
assert(A:YhX entry(strlit "a") [a;b;c;d])by
(unfold entry,YhX,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:YhX entry(strlit "b") [e;f;g;h])by
(unfold entry,YhX,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yhw9 entry _ _ _ _ _ _ _ _ A B)as(r0 & r1 & r2 & r3 & k & R).
destruct(evaluate(Yh guestFn_u256_add_carry,entry))as[ret u];cbn[fst]in R;subst ret.
match goal with |- context[andb ?x ?y]=>change x with(bool_decide(YbrL=YbrL));
change y with(bool_decide(YbrL=YbrL))end.
assert(Shape:bool_decide(YbrL=YbrL)=true)by(apply bool_decide_spec;reflexivity).
rewrite Shape;cbn[andb].
set(st:=set_var(strlit "s") (packed[r0;r1;r2;r3;k]) (set_locals(locals s)u)).
assert(S:YhX st(strlit "s") [r0;r1;r2;r3;k])by
(unfold YhX,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];match goal with |- context[eval st ?body]=>change body with(YcQI(strlit "s"))end;
rewrite(YfZf _ _ _ _ _ _ _ S).
right;eexists _,_,_,_;reflexivity.
Qed.

Theorem YjIY {F} (s:state 64 F)a b c d e f g h :
code s=Yi -> YhX s(strlit "x") [a;b;c;d] ->
YhX s(strlit "m") [e;f;g;h] ->
YeUR(fst(evaluate(Yh guestFn_mod_half,s))).
Proof.
intros C X M.
change(YeUR(fst(evaluate(Seq
(If(Yaf7(strlit "x")) (panLang.Return(YcBo(strlit "x")))panLang.Skip)Ycom,s)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
assert(G:exists w,eval s(Yaf7(strlit "x"))=Some(ValWord w)).
{ unfold YhX in X;cbn[Yaf7 YO3 eval extra.OPT_MMAP];rewrite X;eexists;reflexivity. }
destruct G as[w G];rewrite G;cbn[ValWord].
destruct(negb _)eqn:T.
- rewrite(evaluate_eqn(panLang.Return _));cbn[evaluate_body];rewrite(YcBp _ _ _ _ _ _ X).
right;eexists _,_,_,_;reflexivity.
- rewrite(evaluate_eqn panLang.Skip);exact(YiZq s _ _ _ _ _ _ _ _ C X M).
Qed.
End QeT.

Module QaJ6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT Qdx.
Definition YKF {F} (s:state 64 F)k:=exists a b c d,YhX s k[a;b;c;d].
Definition YaE6:list(word 64) := [n2w 0;n2w 0;n2w 0;n2w 0].
Definition YfkV {F} (s:state 64 F)key aux := code s=Yi /\ YhX s key YaE6 /\
YKF s aux /\ YKF s(strlit "m").
Definition Ye6A aux : prog 64 := panLang.Call(Some(Some(Local,aux),None)) (strlit "mod_half")
[Var Local aux;Var Local(strlit "m")].
Lemma Yf5a : FLOOKUP Yi(strlit "mod_half")=Some([(strlit "x",YgM);(strlit "m",YgM)],
(Yh guestFn_mod_half,YgM)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma Yg4U {F} (s:state 64 F)aux r t :
code s=Yi -> YKF s aux -> YKF s(strlit "m") ->
evaluate(Ye6A aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ YKF t aux /\ (forall name,name<>aux -> FLOOKUP(locals t)name=FLOOKUP(locals s)name).
Proof.
intros C(a & b & c & d & A) (e & f & g & h & M)E ok.
unfold YhX in A,M;change(FLOOKUP(locals s)aux=Some(quad a b c d))in A;
change(FLOOKUP(locals s)(strlit "m")=Some(quad e f g h))in M.
unfold Ye6A in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite A,M,C in E.
cbn[option.OPTION_BIND]in E;rewrite(YcrU(strlit "mod_half") (strlit "x") (strlit "m")
(Yh guestFn_mod_half)YgM a b c d e f g h ltac:(discriminate)Yf5a)in E.
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals(pair_args(strlit "x") (strlit "m") (quad a b c d) (quad e f g h)) (dec_clock s))in *.
assert(X:YhX entry(strlit "x") [a;b;c;d])by
(unfold entry,YhX,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Y:YhX entry(strlit "m") [e;f;g;h])by
(unfold entry,YhX,pair_args;cbn[locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YjIY entry _ _ _ _ _ _ _ _ C X Y)as T.
destruct(evaluate(Yh guestFn_mod_half,entry))as[out u];cbn[fst]in T.
destruct T as[->|(i & j & k & l & ->)];[injection E as <- <-;contradiction|].
assert(Sh:bool_decide(shape_of(quad i j k l)=YgM)=true)by(apply bool_decide_spec;reflexivity).
assert(V:is_valid_value s Local aux(quad i j k l)=true).
{ unfold is_valid_value;cbn[lookup_kvar];rewrite A;apply bool_decide_spec;reflexivity. }
rewrite Sh,V in E;injection E as <- <-;split;[reflexivity|];split.
- exists i,j,k,l;unfold YhX;cbn[locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros name D;cbn[locals set_kvar set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.

Lemma zero_guard {F} (s:state 64 F)key : YhX s key YaE6 ->
eval s(Yaf7 key)=Some(ValWord(n2w 1)).
Proof. unfold YhX;intro Z;cbn[Yaf7 YO3 eval extra.OPT_MMAP];rewrite Z;reflexivity. Qed.
Lemma YlUp {F} (s:state 64 F)key : YhX s key YaE6 ->
evaluate(Assign Local key(YcBo key),s)=(None,s).
Proof.
intro Z;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(YcBp _ _ _ _ _ _ Z).
change(half_limbs YaE6)with YaE6.
assert(V:is_valid_value s Local key(packed YaE6)=true).
{ unfold is_valid_value;cbn[lookup_kvar];unfold YhX in Z;rewrite Z;apply bool_decide_spec;reflexivity. }
change((if is_valid_value s Local key(packed YaE6)then(None,set_var key(packed YaE6)s)
else(Some(@Error 64),s))=(None,s)).
rewrite V;unfold set_var.
assert(L:locals s |+ (key,packed YaE6)=locals s).
{ apply fmap_ext;intro x;rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|D];[symmetry;exact Z|reflexivity]. }
rewrite L;destruct s;reflexivity.
Qed.
Lemma YlTV {F} (s t:state 64 F)key aux r : key<>aux -> strlit "m"<>aux ->
YfkV s key aux -> evaluate(YaBv key aux,s)=(r,t) -> r<>Some TimeOut ->
r=None /\ YfkV t key aux.
Proof.
intros D DM(C & Z & A & M)E nt;pose proof(evaluate_code_invariant _ _ _ _ E)as Code.
unfold YaBv in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(YlUp _ _ Z)in E.
destruct(Yg4U s aux r t C A M E nt)as[-> [A' Keep]].
split;[reflexivity|];split;[congruence|];split.
- unfold YhX;rewrite Keep by exact D;exact Z.
- split;[exact A'|];destruct M as(a & b & c & d & M);exists a,b,c,d;unfold YhX;rewrite Keep by exact DM;exact M.
Qed.
Theorem YlUc {F} key aux(s:state 64 F) : key<>aux -> strlit "m"<>aux ->
YfkV s key aux -> fst(evaluate(YacX key aux,s))=Some TimeOut.
Proof.
intros D DM;remember(clock s)as n eqn:N;revert s N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s Eq I.
unfold YacX;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(zero_guard _ _(proj1(proj2 I))).
cbn[ValWord bool_decide negb];destruct(clock s=?0)eqn:Clock;[reflexivity|].
apply N.eqb_neq in Clock;rewrite fix_clock_evaluate.
destruct(evaluate(YaBv key aux,dec_clock s))as[r u]eqn:Body.
destruct(classical_dec(r=Some TimeOut))as[->|nt];[reflexivity|].
destruct(YlTV(dec_clock s)u _ _ r D DM I Body nt)as[-> J].
pose proof(evaluate_clock _ _ _ _ Body)as Bound;cbn[dec_clock set_clock clock]in Bound.
apply(IH(clock u)ltac:(lia)u eq_refl J).
Qed.

Lemma Yd6F(a b c d:word 64) : limbs_value[a;b;c;d]=0 -> [a;b;c;d]=YaE6.
Proof.
cbn[limbs_value];intro Z;unfold YaE6;repeat f_equal;apply word_eq_w2n;match goal with |- w2n ?w = _ => change(w2n w=0);lia end.
Qed.
Theorem Yhle {F} key aux price : key<>aux -> strlit "m"<>aux ->
Yb0b key aux=Some price -> forall(s:state 64 F),mapped s -> YKF s key ->
YKF s aux -> YKF s(strlit "m") -> YbV s(YacX key aux)price.
Proof.
intros D DM Q s M(a & b & c & d & H)A Mod.
destruct(N.eq_dec(limbs_value[a;b;c;d])0)as[Z|P].
- rewrite(Yd6F _ _ _ _ Z)in H.
pose proof(YlUc key aux s D DM(conj(proj1 M) (conj H(conj A Mod))))as Timeout.
intros r t k E nt _;rewrite E in Timeout;contradiction.
- exact(@YiZp F key aux price D Q s a b c d M H ltac:(lia)).
Qed.
End QaJ6.

Module QhI.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import SourceSemantics.
Import QT QarD QaER.
Open Scope N_scope.

Import asm.
Import QaST QazW QazA QN QQ.
Import QeT QaJ6.
Definition Ycp2(v0:v 64):=exists a b c d,v0=quad a b c d.
Local Opaque evaluate Yi.
Lemma Ye1F {F} (s:state 64 F)name es rest w :
row_result(Dec name(Comb[One;One])YaE5(Seq(Primitive name panLang.AddCarry es)rest))s=Some w ->
exists lo hi,row_result rest(Yayb s name lo hi)=Some w.
Proof.
cbn[row_result];change(eval s YaE5)with(Some(word_pair(n2w 0)(n2w 0)));cbn iota.
destruct(extra.OPT_MMAP _ es)as[args|];[|discriminate].
cbn[pan_primop];destruct(_ && _)%bool;[|discriminate].
destruct(word_add_carry _ _ _)as[lo hi];intros R;exists lo,hi;exact R.
Qed.
Ltac quad_rows d s t w E :=
let Q:=fresh "Q" in pose proof(Yc7n(Yh d)eq_refl s t w E)as Q;
cbn[Yh d body]in Q;fold YaE5 in Q;
do 4(let lo:=fresh "lo" in let hi:=fresh "hi" in apply Ye1F in Q;destruct Q as(lo & hi & Q));
cbn[row_result eval extra.OPT_MMAP Yayb set_var set_locals locals]in Q;
rewrite !FLOOKUP_UPDATE in Q;injection Q as <-;eexists _,_,_,_;reflexivity.
Lemma Yhxn {F} (s t:state 64 F)w : evaluate(Yh guestFn_u256_add,s)=(Some(panSem.Return w),t) -> Ycp2 w.
Proof. intro E;quad_rows guestFn_u256_add s t w E. Qed.
Lemma Yd0t {F} (s t:state 64 F)w : evaluate(Yh guestFn_u256_sub,s)=(Some(panSem.Return w),t) -> Ycp2 w.
Proof. intro E;quad_rows guestFn_u256_sub s t w E. Qed.

Definition Yc6I {F} fn :=forall(args:list(v 64))p ls sh,
lookup_code Yi fn args=Some(p,(ls,sh)) ->
forall(s t:state 64 F)w,code s=Yi ->
evaluate(p,s)=(Some(panSem.Return w),t) -> Ycp2 w.
Lemma YeGA {F} fn params p sh : FLOOKUP Yi fn=Some(params,(p,sh)) ->
(forall(s t:state 64 F)w,code s=Yi -> evaluate(p,s)=(Some(panSem.Return w),t) -> Ycp2 w) ->
@Yc6I F fn.
Proof.
intros D P args q ls ret L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ <-;exact P|discriminate L].
Qed.
Lemma Yhxk {F} : @Yc6I F(strlit "u256_add").
Proof.
eapply YeGA with(p:=Yh guestFn_u256_add)(params:=[(strlit "a",YgM);(strlit "b",YgM)])(sh:=YgM);
[vm_compute;reflexivity|intros;eapply Yhxn;eassumption].
Qed.
Lemma Yhd2 {F} : @Yc6I F(strlit "u256_sub").
Proof.
eapply YeGA with(p:=Yh guestFn_u256_sub)(params:=[(strlit "a",YgM);(strlit "b",YgM)])(sh:=YgM);
[vm_compute;reflexivity|intros;eapply Yd0t;eassumption].
Qed.

Lemma Yauf {F} (s t:state 64 F)key f es :
evaluate(panLang.Call(Some(Some(Local,key),None))f es,s)=(None,t) ->
exists args p ls sh ret u,extra.OPT_MMAP(eval s)es=Some args /\
lookup_code(code s)f args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\
locals t=(locals s |+ (key,ret)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ es)as[args|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;do 6 eexists;repeat split;eassumption || reflexivity.
Qed.
Lemma YeUQ {F} (s t:state 64 F)key fn es : @Yc6I F fn -> code s=Yi ->
evaluate(panLang.Call(Some(Some(Local,key),None))fn es,s)=(None,t) -> YKF t key.
Proof.
intros P C E;destruct(Yauf _ _ _ _ _ E)as(args & p & ls & sh & ret & u & A & L & B & Loc).
rewrite C in L;destruct(P _ _ _ _ L(set_locals ls(dec_clock s))u ret C B)as(a & b & c & d & ->).
exists a,b,c,d;unfold YhX;rewrite Loc,FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
Qed.
Lemma YOC {F} (s t:state 64 F)key shape f es tail r :
r=None \/ (exists w,r=Some(panSem.Return w)) ->
evaluate(DecCall key shape f es tail,s)=(r,t) ->
exists args p ls sh ret u v,extra.OPT_MMAP(eval s)es=Some args /\
lookup_code(code s)f args=Some(p,(ls,sh)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\
evaluate(tail,set_var key ret(set_locals(locals s)u))=(r,v) /\
locals t=res_var(locals v) (key,FLOOKUP(locals s)key).
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
Ltac wrong R E := destruct R as[->|[? ->]];discriminate E.
destruct(extra.OPT_MMAP _ es)as[args|]eqn:A;[|wrong R E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L;[|wrong R E].
destruct(clock s=?0);[wrong R E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[res|]u]eqn:B;[destruct res|];try solve[wrong R E].
destruct(_ && _)%bool;[|wrong R E];destruct(evaluate(tail,_))as[out last]eqn:T;
injection E as -> <-;do 7 eexists;repeat split;eassumption || reflexivity.
Qed.

Lemma Yeba {F} (s t:state 64 F)dst fn es r :
evaluate(panLang.Call(Some(Some(Local,dst),None))fn es,s)=(Some r,t) ->
match r with panSem.Return _|panSem.Break|panSem.Continue=>False|_=>True end.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[destruct(lookup_code _ _ _)as[[p[ls sh]]|]|];
try(intros[= <- _];exact I).
destruct(clock s=?0);[intros[= <- _];exact I|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[out|]u];try destruct out;try(intros[= <- _];exact I).
destruct(negb _);[intros[= <- _];exact I|];destruct(is_valid_value _ _ _ _);[discriminate|intros[= <- _];exact I].
Qed.
Lemma YjI0 {F} : @Yc6I F(strlit "mod_sub").
Proof.
eapply YeGA with(p:=Yh guestFn_mod_sub)
(params:=[(strlit "x",YgM);(strlit "y",YgM);(strlit "m",YgM)])(sh:=YgM).
{ vm_compute;reflexivity. }
intros s t w Code Run;cbn[Yh guestFn_mod_sub body]in Run.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ w eq_refl))Run)
as(args & cmp & ls & sh & lt0 & u & end0 & A & L & Compare & Tail & Loc).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Code)as Cu.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ w eq_refl))Tail)
as(args2 & subp & ls2 & sh2 & diff & v0 & end2 & A2 & L2 & Sub & Finish & Loc2).
match type of Sub with evaluate(?p,set_locals ?ls(dec_clock ?st))=_ =>
match goal with L:lookup_code(code st) (strlit "u256_sub")_=Some(p,_) |- _ =>
change(code st)with(code u)in L;rewrite Cu in L;
destruct(@Yhd2 F _ _ _ _ L(set_locals ls(dec_clock st))_ _ Cu Sub)
as(a & b & c & d & ->)end end.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sub)Cu)as Cv.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish;rewrite fix_clock_evaluate in Finish.
match type of Finish with context[evaluate(If _ _ _,?st)]=>set(entry:=st)in * end.
assert(D:YKF entry(strlit "d"))by
(exists a,b,c,d;unfold YhX,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(If _ _ _))in Finish;cbn[evaluate_body]in Finish.
destruct(eval entry _)as[[[z]|vs|nm vs]|];try discriminate Finish.
assert(Ret:forall st:state 64 F,YKF st(strlit "d") ->
forall t,evaluate(panLang.Return(Var Local(strlit "d")),st)=(Some(panSem.Return w),t) -> Ycp2 w).
{ intros st(i & j & k & l & H)last E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;
unfold YhX in H;rewrite H in E;destruct(_<=?_)in E;[injection E as <- _;eexists _,_,_,_;reflexivity|discriminate E]. }
destruct(negb _)eqn:G in Finish.
- destruct(evaluate(panLang.Call _ _ _,entry))as[[r|]last]eqn:C.
+ injection Finish as -> _;exact(False_rect _(Yeba _ _ _ _ _ _ C)).
+ exact(Ret _(YeUQ entry last _ _ _ Yhxk Cv C)_ Finish).
- rewrite(evaluate_eqn panLang.Skip)in Finish;exact(Ret entry D _ Finish).
Qed.
End QhI.

Module Qap.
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

 
Definition YcRi(p:prog 64) :=
match p with Assign Global _ _ | Store _ _ | Call(Some(_,None))_ _=>true | _=>false end.
Fixpoint returns_binding key(p:prog 64) :=
match p with
| panLang.Return(Var Local x)=>bool_decide(x=key)
| Seq a b=>YcRi a && framed key a && returns_binding key b
| DecCall x _ _ _ b=>negb(bool_decide(x=key)) && returns_binding key b
| _=>false end.
Lemma YlT {F} p : YcRi p=true -> forall(s t:state 64 F)v,
evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
destruct p;intros C st t ret E;try discriminate C.
- destruct v;try discriminate C;exact(Yaod(Assign _ _ _)eq_refl _ _ _ E).
- exact(Yaod(Store _ _)eq_refl _ _ _ E).
- destruct o as[[dst handler]|];try discriminate C.
destruct handler;try discriminate C.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)in E;try discriminate E;destruct(lookup_code _ _ _)as[[q[ls sh]]|]in E;try discriminate E.
destruct(clock st=?0)in E;try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(q,_))as[[r|]z]in E;try discriminate E;destruct r;try discriminate E;destruct(negb _)in E;try discriminate E.
destruct dst as[[k name]|];try discriminate E;destruct(is_valid_value _ _ _ _)in E;discriminate E.
Qed.
Lemma YWH {F} key p : returns_binding key p=true -> forall(s t:state 64 F)w ret,
Ya s key w -> evaluate(p,s)=(Some(panSem.Return ret),t) -> ret=ValWord w.
Proof.
induction p;cbn[returns_binding];intros Check st t w ret K E;try discriminate Check.
- apply Bool.andb_true_iff in Check as[C Tail];apply Bool.andb_true_iff in C as[A Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]u]eqn:First.
+ injection E as -> ->;exfalso;exact(YlT _ A _ _ _ First).
+ eapply IHp2;[exact Tail| |exact E];unfold Ya;rewrite(Ybl _ _ Fr _ _ _ First Logic.I);exact K.
- apply Bool.andb_true_iff in Check as[Diff T].
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ ret eq_refl))E)
as(vs & pc & ls & sh & val & u & z & _ & _ & _ & Body & _).
eapply IHp;[exact T| |exact Body];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|];[subst;match type of Diff with context[bool_decide ?P]=>assert(Yes:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite Yes in Diff end;discriminate|exact K].
- destruct e;try discriminate Check;destruct v;try discriminate Check.
apply bool_decide_spec in Check;subst;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite K in E.
destruct(_<=?_)in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition YaHk :=
match Yh guestFn_frame_new with DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ tail))=>tail
| _=>panLang.Skip end.
Example frame_constructor_returns_allocation : returns_binding(strlit "e")YaHk=true.
Proof. vm_compute;reflexivity. Qed.

Definition YG(p:word 64) :=
scratchStart<=w2n p /\ w2n p+280<=scratchEnd /\ aligned 3 p=true.
Lemma YkAk parent child : YG parent -> YG child ->
w2n child+280<=w2n parent -> Yali parent child.
Proof.
intros(_ & Hi & _) (_ & Hc & _)Gap i j I J;intro Eq.
assert(i<280 /\ j<280)by(destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];split;lia).
change(w2n parent+280<=2965299200)in Hi;change(w2n child+280<=2965299200)in Hc.
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yar1 {F} name global pc ls sh(s t:state 64 F)ptr v :
FLOOKUP(code s)name=Some([],(panLang.Return(Var Global global),One)) ->
FLOOKUP(globals s)global=Some(ValWord ptr) ->
lookup_code(code s)name[]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s /\ code t=code s /\ v=ValWord ptr.
Proof.
intros Fn G L E;unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in E;rewrite G in E.
destruct(_<=?_)in E;[injection E as <- <-;auto|discriminate E].
Qed.
Theorem YcQ8 {F} (s t:state 64 F)fp sp ret :
code s=Yi ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp -> w2n fp<=w2n sp -> w2n sp<=scratchEnd ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ YG child /\ w2n child+280<=w2n sp.
Proof.
intros C Fp Sp Low Order Hi E.
assert(SM:FLOOKUP Yi(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(vm_compute;reflexivity).
assert(FM:FLOOKUP Yi(strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(vm_compute;reflexivity).
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ ret eq_refl))E)as
(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & _).
injection Args as <-;rewrite <-C in SM.
destruct(Yar1 _ _ _ _ _ _ _ _ _ SM Sp Look M)as(Gu & Cu & ->).
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ ret eq_refl))Tail)as
(vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & _).
injection Args as <-.

rewrite <-C,<-Cu in FM;rewrite <-Gu in Fp.
destruct(Yar1 _ _ _ _ _ _ _ _ _ FM Fp Look' M')as(Gv & Cv & ->).
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ ret eq_refl))Tail')as
(vs & pc'' & ls'' & sh'' & e & z & last'' & Args & Look'' & Alloc & Rest & _).
injection Args as <-.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YyY in Look''.
destruct(_ && _)%bool in Look'';[|discriminate Look''];injection Look'' as <- <- <-.
apply(Yya(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(p & low & S0 & F0 & Above & Room & -> & _).
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu in S0;rewrite Gv in F0;rewrite Sp in S0;rewrite Fp in F0;injection S0 as <-;injection F0 as <-.
specialize(Room Order);change(w2n(Ypx(n2w 280)sp)+280<=w2n sp)in Room.
exists(Ypx(n2w 280)sp);split.
- eapply(YWH _ _ frame_constructor_returns_allocation);[|exact Rest].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[|exact Room];split;[lia|split;[lia|]].
unfold Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64) << 3)%w;rewrite <-align_bitwise_and;apply aligned_align.
Qed.


Lemma YcQ1 {F} (s:state 64 F)parent :
mapped s -> YG parent ->
forall i,List.In i[64;72;192] -> memaddrs s(parent+n2w i)%w.
Proof.
intros[_ D] (Low & Hi & Al)i I;rewrite D.
assert(Bounds:i<=192 /\ i mod 8=0)by(destruct I as[<-|[<-|[<-|[]]]];split;vm_compute;congruence).
change(2952790016<=w2n parent)in Low;change(w2n parent+280<=2965299200)in Hi.
apply aligned_iff in Al;change(w2n parent mod 8=0)in Al.
pose proof(Yq parent i ltac:(change(dimword 64)with 18446744073709551616;lia))as Addr.
unfold ordinaryDomain;apply pan_globalsProof.in_addresses;exists((w2n parent+i-sourceBase)/8);split.
- change((parent+n2w i)%w=(n2w sourceBase+n2w((w2n parent+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n(parent+n2w i)%w)at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change((w2n parent+i-2701131776)/8<3888119741);lia.
Qed.

Definition YaBd:=match Yh guestFn_frame_open with
| Dec _ _ _(DecCall _ _ _ _ tail)=>tail | _=>panLang.Skip end.
Example checked_open_return:returns_binding(strlit "child")YaBd=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y3q {F} (s t:state 64 F)parent fp sp ret :
code s=Yi -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp -> w2n fp<=w2n sp -> w2n sp<=w2n parent ->
YG parent -> evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ YG child /\ w2n child+280<=w2n sp /\ Yali parent child.
Proof.
intros C Ev Fp Sp Low Order Live Parent E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & P & Body & _).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in P;rewrite Ev in P;injection P as <-.
destruct(YOC _ _ _ _ _ _ _ _(or_intror(ex_intro _ ret eq_refl))Body)
as(vs & p & ls & sh & value & u & z & Args & Look & New & Tail & _).
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
assert(Hi:w2n sp<=scratchEnd)by(destruct Parent as(_ & Cap & _);lia).
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YcQ8 entry u fp sp value C Fp Sp Low Order Hi New)as(child & -> & Record & Gap).
exists child;split.
- eapply(YWH _ _ checked_open_return);[|exact Tail];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact Record|split;[exact Gap|apply YkAk;try assumption;lia]].
Qed.
End Qap.

Module Qhj.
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
Import QU QT QN QdQ Qat QaX.
Import Qap.
Open Scope N_scope.

 
Fixpoint all_returns(test:exp 64->bool) (p:prog 64) :=
match p with
| panLang.Return e=>test e
| Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>all_returns test b
| If _ a b|Seq a b=>all_returns test a && all_returns test b
| Assign _ _ _|Store _ _|Call(Some(_,None))_ _|Raise _ _|Skip=>true
| _=>false end.
Definition Yabt {F} (post:panSem.v 64->Prop) (p:prog 64) :=
forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) -> post v.
Lemma YaSJ {F} post g b : @Yabt F post b -> @Yabt F post(While g b).
Proof.
intros Body st;remember(clock st)as fuel;revert st Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[r u]eqn:B.
pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K.
destruct r as[[]|];try discriminate E;
first[exact(IH(clock u)ltac:(lia)u eq_refl t v E)|injection E as -> ->;eapply Body;exact B].
Qed.
Lemma YK8 {F} test post :
(forall e,test e=true -> forall(s:state 64 F)v,eval s e=Some v -> post v) ->
forall p,all_returns test p=true -> @Yabt F post p.
Proof.
intros Good p;induction p;cbn[all_returns];intros Q;try discriminate Q;
try solve[apply YaSJ,IHp,Q].
all:intros st t ret E.
- rewrite evaluate_eqn in E;discriminate.
- destruct(returned_decl _ _ _ _ _ _ _ E)as(val & u & _ & Body & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval _ _)in E;try discriminate;destruct(is_valid_value _ _ _ _)in E;discriminate.
- exfalso;exact(YlT(Store _ _)eq_refl _ _ _ E).
- apply Bool.andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]u]eqn:L;[injection E as -> ->;eapply IHp1|eapply IHp2];eassumption.
- apply Bool.andb_true_iff in Q as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try discriminate;destruct(negb _)in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dest[handler|]]|];try discriminate Q;exfalso;exact(YlT(Call(Some(dest,None))_ _)eq_refl _ _ _ E).
- destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & u & _ & _ & _ & Body & _);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP _ _),(eval st e);try discriminate;destruct(_ && _)%bool;discriminate.
- apply(Good _ Q st);apply Yuw in E;exact E.
Qed.

Definition YhsY e :=
match e:exp 64 with panLang.RStruct[_;Const w;_]=>bool_decide(w=n2w 0) | _=>false end.
Theorem Yjij {F} : @Yabt F
(fun v=>exists a b,v=panSem.RStruct[a;ValWord(n2w 0);b]) (Yh guestFn_calculate_intrinsic_cost).
Proof.
eapply(YK8 YhsY);[|reflexivity].
intros e Q s v E;destruct e;try discriminate Q.
destruct l as[|a l];[discriminate|];destruct l as[|m l];[discriminate|].
destruct m;try discriminate Q.
destruct l as[|b[|c rest]];try discriminate Q.
cbn[YhsY]in Q;apply bool_decide_spec in Q;subst.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a),(eval s b);try discriminate;injection E as <-;eauto.
Qed.

Import Qak QnN Qfb QoF QbP Qcv Qag.
Definition Yb1J := fold_left YaJG(map strlit
["count_tokens_in_data";"u256_is_zero";"memeq";"calculate_intrinsic_cost"])no_reads.
Lemma Yjii {F} : @Y8A F(strlit "calculate_intrinsic_cost").
Proof.
assert(Env:@read_env F Yb1J)by
(exact(YoB YaJG(@read_env F) (@Ya7O F)_ _(@YgZ F))).
apply Env;vm_compute;reflexivity.
Qed.
Lemma YjSr {F} test g tag arg q(s t:state 64 F)v :
evaluate(Seq(If test(If g(Raise tag arg)Skip)Skip)q,s)=(Some(panSem.Return v),t) ->
evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If test _ _));
cbn[evaluate_body];destruct(eval s test)as[[[x]| | ]|];try discriminate.
destruct(negb _);[|rewrite(evaluate_eqn Skip);auto].
rewrite(evaluate_eqn(If g _ _));cbn[evaluate_body];destruct(eval s g)as[[[y]| | ]|];try discriminate.
destruct(negb _);[|rewrite(evaluate_eqn Skip);auto].
rewrite(evaluate_eqn(Raise _ _));cbn[evaluate_body];destruct(FLOOKUP _ _),(eval s arg);try discriminate;destruct(_ && _)%bool;discriminate.
Qed.

Definition YeBP(regular floor:word 64) :=
panSem.RStruct[ValWord regular;ValWord(n2w 0);ValWord floor].
Theorem Yhmr {F} (s t:state 64 F)ret :
code s=Yi ->
evaluate(Yh guestFn_validate_transaction,s)=(Some(panSem.Return ret),t) ->
exists gas regular floor,
eval s(panLang.Load One(increment(strlit "tx") (n2w 144)))=Some(ValWord gas) /\
ret=YeBP regular floor /\ w2n gas<=4294967295 /\
w2n regular<=N.min(w2n gas)16777216 /\ w2n floor<=N.min(w2n gas)16777216.
Proof.
intros C E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & p & ls & sh & ic & z & last & _ & L & Call & Body & _).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some
([(strlit "tx",One);(strlit "sender",One)],(Yh guestFn_calculate_intrinsic_cost,Comb[One;One;One])))
by(vm_compute;reflexivity).
rewrite C in L;pose proof(Yjii _ _ _ _ L(set_locals ls(dec_clock s))_ _ C Call)as Frame;
unfold Yx in Frame;injection Frame as M _.
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom.
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
destruct(Yjij _ _ _ Call)as(a & b & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(gv & last1 & Read & Guards & _).
destruct(YK6 _ _ _ _ _ _ _ Guards)as(Gas & I).
destruct(YK6 _ _ _ _ _ _ _ I)as(Intrinsic & J).
destruct(YK6 _ _ _ _ _ _ _ J)as(Floor & K).
apply YjSr in K.
destruct(YK6 _ _ _ _ _ _ _ K)as(LimitI & K1).
destruct(YK6 _ _ _ _ _ _ _ K1)as(LimitF & K2).
destruct(YMW _ _ _ Gas)as(maxgas & gas & [= <-] & G & Bg).
destruct(YMW _ _ _ LimitI)as(mi & regular & [= <-] & Reg & Br).
destruct(YMW _ _ _ LimitF)as(mf & floor & [= <-] & Fl & Bf).
cbn[eval set_var set_locals locals]in G,Reg,Fl;rewrite !FLOOKUP_UPDATE in G,Reg,Fl.
injection G as ->;injection Reg as ->;injection Fl as ->.
destruct(YMW _ _ _ Intrinsic)as(g1 & sum & G1 & Sum & SI).
destruct(YMW _ _ _ Floor)as(g2 & fl & G2 & F2 & FI).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in G1,Sum,G2,F2;
rewrite !FLOOKUP_UPDATE in G1,Sum,G2,F2;injection G1 as <-;injection G2 as <-;injection F2 as <-.
change(Some(ValWord(regular+(n2w 0+n2w 0))%w)=Some(ValWord sum))in Sum.
rewrite !(proj1 WORD_ADD_0)in Sum;injection Sum as <-.
destruct(returned_decl _ _ _ _ _ _ _ K2)as(nonce & u & _ & N & _).
destruct(Ya8 _ _ _ _ _ _ _ _ N)as(vs & pc & lc & rt & fits & uz & endst & _ & _ & _ & Checks & _).
destruct(YK6 _ _ _ _ _ _ _ Checks)as(_ & N1).
destruct(YK6 _ _ _ _ _ _ _ N1)as(_ & End).
apply Yuw in End;cbn[eval locals set_var set_locals]in End;rewrite !FLOOKUP_UPDATE in End;injection End as <-.
exists gas,regular,floor;split.
{ unfold increment;cbn[eval extra.OPT_MMAP set_var set_locals locals memory memaddrs structs mem_load mem_load_f is_wf_shape]in Read|-*.
rewrite FLOOKUP_UPDATE in Read;change(memaddrs z=memaddrs s)in Dom;rewrite Dom,M in Read;exact Read. }
change(w2n gas<=4294967295)in Bg;change(w2n regular<=16777216)in Br;change(w2n floor<=16777216)in Bf.
split;[reflexivity|lia].
Qed.
End Qhj.

Module Qb1m.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import QbMy QbRk QaeY Qb7R QU QaX Qav Qhj Qf2 Qae QT QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Definition YaUb:N:=inputEnd-(inputStart+16).
Lemma Yh9G:~sharedDomain(n2w inputEnd).
Proof. intros[_[A|B]];change(1073741824<=1207959552<1207959552)in A || change(2688614400<=1207959552<outputEnd)in B;lia. Qed.
Lemma YfG2 {F} (s t:state 64 F):
sh_memaddrs s=sharedDomain ->Ya s(strlit "i")(n2w YaUb) ->
evaluate(copy_step,s)<>(None,t).
Proof.
intros Domain I E;destruct(Ya3 _ _ _ _ E)as(u & Read & _).
rewrite evaluate_eqn in Read;cbn[evaluate_body eval extra.OPT_MMAP lookup_kvar]in Read;rewrite I in Read.
destruct(FLOOKUP(locals s)(strlit "w"))as[[[w]| |]|];try discriminate Read.
change(sh_mem_load Local(strlit "w")(n2w inputEnd)0 s=(None,u))in Read.
unfold sh_mem_load in Read;cbn[N.eqb]in Read;destruct(classical_dec _)as[In|];[|discriminate Read].
apply Yh9G;rewrite <-Domain;exact In.
Qed.
Theorem YfF6 {F} (s t:state 64 F)len:
sh_memaddrs s=sharedDomain ->Ya s(strlit "len")len ->Ya s(strlit "i")(n2w 0) ->
evaluate(While copy_guard copy_step,s)=(None,t) ->w2n len<=YaUb.
Proof.
intros D L I Run;destruct(N.le_gt_cases(w2n len)YaUb)as[Fit|Big];[exact Fit|exfalso].
assert(Impossible:forall fuel k(a b:state 64 F),clock a=fuel ->k mod 8=0 ->k<=YaUb ->
sh_memaddrs a=sharedDomain ->Ya a(strlit "len")len ->Ya a(strlit "i")(n2w k) ->
evaluate(While copy_guard copy_step,a)<>(None,b)).
{ intro fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros k a b <- Al Range Dom Len Id Loop.
assert(Small:k<dimword 64)by(change(k<=134217712)in Range;change(k<18446744073709551616);lia).
assert(Lw:Ya a(strlit "len")(n2w(w2n len)))by(rewrite n2w_w2n;exact Len).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate,
(YejF _ _ _ Id Lw Small(w2n_lt len))in Loop.
destruct(N.ltb_spec k(w2n len));[|lia];change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Loop.
destruct(clock a=?0)eqn:F0;[discriminate Loop|apply N.eqb_neq in F0].
destruct(evaluate(copy_step,dec_clock a))as[[r|]mid]eqn:Step.
- destruct r;try discriminate Loop;[exact(YejK _ _ Step)|].
pose proof(Yor(strlit "i")copy_step 8 eq_refl(dec_clock a)_ Id)as P;rewrite Step in P;exact P.
- destruct(N.eq_dec k YaUb)as[->|Ne];[exact(YfG2(dec_clock a)mid Dom Id Step)|].
pose proof(Yor(strlit "i")copy_step 8 eq_refl(dec_clock a)_ Id)as Next.
pose proof(Yor(strlit "len")copy_step 0 eq_refl(dec_clock a)_ Len)as Same.
rewrite Step,word_add_n2w in Next;rewrite Step,(proj1 WORD_ADD_0)in Same.
pose proof(evaluate_clock _ _ _ _ Step)as Fuel;cbn[dec_clock set_clock clock]in Fuel.
destruct(evaluate_invariants _ _ _ _ Step)as(_ & Sh & _).
refine(IH(clock mid)ltac:(lia) (k+8)mid b eq_refl ltac:(lia)_(eq_trans Sh Dom)Same Next Loop).
change(k<=134217712)in Range;change(k<>134217712)in Ne;change(k+8<=134217712);lia. }
exact(Impossible(clock s)0 s t eq_refl eq_refl(N.le_0_l _)D L I Run).
Qed.
End Qb1m.

Module Qi1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qb1m QbMy QbRk QaeY Qb7R QU QaX Qav Qhj Qf2 Qae QT QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yc9u {F} vk key e(s t:state 64 F)ret:
evaluate(ShMemLoad OpW vk key e,s)<>(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[[[addr]| |]|];try discriminate.
destruct(lookup_kvar vk key s)as[[[w]| |]|];try discriminate.
unfold sh_mem_load;cbn[nb_op N.eqb];destruct(classical_dec _);[destruct(call_FFI _ _ _ _)|];discriminate.
Qed.
Lemma YfHp {F} (s t:state 64 F)ret:evaluate(copy_step,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;destruct(Ydl _ _ s t ret(Yc9u _ _ _)E)as(z & _ & Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>exact(Yaod p eq_refl z t _ Tail)end.
Qed.
Definition Yyj(input:InputBlob):=w2n(n2w(LENGTH input):word64).
Lemma YjfA input base(s t:state 64 HostMemory)ret:
aligned 3 base=true ->
Ya s(strlit "len")(n2w(LENGTH input)) ->Ya s(strlit "p")base ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\Yyj input<=YaUb /\ YbpB t base input(Yyj input).
Proof.
intros Al Len Ptr Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i & ti & [= <-] & Ei & ->).
destruct(returned_decl _ _ _ _ _ _ _ Ei)as(w & tw & [= <-] & Ew & ->).
lazymatch type of Ew with evaluate(_,?a)=_=>set(entry:=a)in * end.
assert(No:@Yabt HostMemory(fun _=>False) (While copy_guard copy_step))by(apply YaSJ;exact YfHp).
destruct(Ydl(While copy_guard copy_step)copy_ret entry tw ret No Ew)as(z & Loop & End).
assert(I:Ya entry(strlit "i")(n2w 0) /\Ya entry(strlit "w")(n2w 0) /\
Ya entry(strlit "len")(n2w(LENGTH input)) /\Ya entry(strlit "p")base).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
destruct I as(I & W & L & P).
pose proof(YfF6 entry z _ Domain L I Loop)as Fit.
assert(Cap:inputStart+16+Yyj input<=inputEnd)by(change(Yyj input<=134217712)in Fit;change(1073741840+Yyj input<=1207959552);lia).
assert(Length:Ya entry(strlit "len")(n2w(Yyj input)))by(unfold Yyj;rewrite n2w_w2n;exact L).
destruct(YfF7 input base _ entry z Al Cap 0 _ eq_refl ltac:(lia)I Length P W Oracle Host Domain ltac:(intros j _ J;lia)Loop)as(Pz & Lz & Copy).
rewrite evaluate_eqn in End;cbn[evaluate_body copy_ret copy_tail blob Yh guestFn_input_blob body eval extra.OPT_MMAP]in End.
unfold Yyj in Lz;rewrite n2w_w2n in Lz;rewrite Pz,Lz in End;cbn[option.OPTION_BIND Basics.compose]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[reflexivity|split;assumption].
Qed.
Lemma YdhH {F} (s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return ret),t) ->panSem.ffi t=panSem.ffi s.
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(p & u & _ & A & ->).
apply Y0H in A;[destruct A as[_ D]|exact C].
destruct(returned_decl _ _ _ _ _ _ _ D)as(q & last & _ & B & ->).
apply Y0H in B;[destruct B as[_ End]|exact C].
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate in End.
rewrite(evaluate_eqn(Assign _ _ _))in End;cbn[evaluate_body]in End;destruct(eval _ _)in End;[|discriminate End].
destruct(is_valid_value _ _ _ _)in End;[|discriminate End];rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
destruct(eval _ _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-;reflexivity|discriminate End].
Qed.

Lemma YcV4:sharedDomain(n2w(inputStart+8)).
Proof. split;[reflexivity|left;change(1073741824<=1073741832<1207959552);lia]. Qed.
Theorem YgVW input base(s t:state 64 HostMemory)ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\ Yyj input<=YaUb /\ YbpB t base input(Yyj input).
Proof.
intros C Hp Align Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(len & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a)in * end.
destruct(Ydl _ _ start fin ret(Yc9u _ _ _)Main)as(u & LengthRead & Guard).
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YcV4).
destruct(YcTH input Local(strlit "len")start Oracle Host D)as(read & Read & ->).
rewrite evaluate_eqn in LengthRead;cbn[evaluate_body eval lookup_kvar]in LengthRead.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,u))in LengthRead;rewrite Read in LengthRead;injection LengthRead as <-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a)in * end.
apply Y0H in Guard;[destruct Guard as[_ Bind]|exact C].
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & pc & ls & sh & val & mid & last & Args & L & Run & Tail & ->).
assert(Len:Ya after(strlit "len")(n2w(LENGTH input)))by(unfold after,Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybc after _ _(n2w 8)Len)in Args;injection Args as <-.
unfold lookup_code in L;rewrite(C:code after=Yi),Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in * end.
assert(Narg:Ya entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK entry mid _ _ C Narg Run)as(p & At & _ & _ & -> & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as <-.
pose proof(YdhH entry mid _ C Run)as Ffi.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & Shared & _).
lazymatch type of Tail with evaluate(_,?a)=_=>set(cont:=a)in * end.
refine(YjfA input base cont last ret Align _ _ _ _ _ Tail).
- unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(panSem.ffi cont)with(panSem.ffi mid);rewrite Ffi;reflexivity.
- change(panSem.ffi cont)with(panSem.ffi mid);rewrite Ffi;reflexivity.
- change(sh_memaddrs cont)with(sh_memaddrs mid);rewrite Shared;exact Domain.
Qed.

Import Qcfo Qkx.
Corollary YgVX input base(s t:state 64 HostMemory)ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
aligned 3 base=true ->be s=false ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(blob,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\YaBS t base input 0(Yyj input).
Proof.
intros C Hp Al BE Oracle Host Dom Run;destruct(YgVW input base s t ret C Hp Al Oracle Host Dom Run)as(Result & Size & Words).
assert(Cap:inputStart+16+Yyj input<=inputEnd)by(change(Yyj input<=134217712)in Size;change(1073741840+Yyj input<=1207959552);lia).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Endian & _).
pose proof(Yh9d t base input _ Words(eq_trans Endian BE)Cap)as Bytes.
split;[exact Result|intros k K;rewrite Bytes by exact K;apply Yezo;lia].
Qed.
End Qi1.

Module Qr7.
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

Lemma YbpH {F} (s t:state 64 F)a p addr :
eval s a=Some(ValWord addr) -> evaluate(Store a(panLang.Load One p),s)=(None,t) ->
forall x,x<>addr -> memory t x=memory s x.
Proof.
intros A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
cbn[eval]in E;destruct(eval s p)as[[[src]|fs|nm fs]|];try discriminate E.
unfold mem_load in E;cbn[mem_load_f]in E;destruct(classical_dec _)in E;try discriminate E.
destruct(is_wf_shape(structs s)One)in E;try discriminate E;cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;try discriminate E.
injection E as <-;intros x diff;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
End Qr7.

Module QnG.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaNd k:exp 64:=Op Add([Var Local(strlit "dst");Var Local(strlit "i")]++
if k=?0 then[]else[Const(n2w k)]).
Lemma YbcY {F} (s:state 64 F)dst x k :
Ya s(strlit "dst")dst -> Ya s(strlit "i") (n2w x) ->
eval s(YaNd k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold YaNd;destruct(N.eqb_spec k 0)as[->|Nz];cbn[eval extra.OPT_MMAP app];rewrite D,X.
- change(Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Definition copy_store byte k src:prog 64:=if byte:bool then StoreByte(YaNd k)src else Store(YaNd k) (panLang.Load One src).
Inductive copy_block(d:N):prog 64->Prop:=
| copy_advance:copy_block d(Assign Local(strlit "i") (increment(strlit "i") (n2w d)))
| copy_write byte k src tail:k<d -> copy_block d tail -> copy_block d(Seq(copy_store byte k src)tail).
Lemma Yh9j {F} d p:copy_block d p -> forall(s t:state 64 F)dst x size,
Ya s(strlit "dst")dst -> Ya s(strlit "i") (n2w x) -> x+d<=size ->
w2n dst+size<=dimword 64 -> evaluate(p,s)=(None,t) -> YdA s t(w2n dst)size.
Proof.
induction 1;intros s t dst x size D X Bound Fit E.
- destruct(YcU _ _ _ _ E)as(? & _ & ->);intros a R;reflexivity.
- destruct(Ya3 _ _ _ _ E)as(u & Put & Tail).
pose proof(YbcY s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
assert(Post:locals u=locals s /\ YdA s u(w2n dst)size).
{ destruct byte;cbn[copy_store]in Put.
- destruct(YDQ _ _ _ _ _ _ _ A Inside Put)as(L & _ & O);auto.
- split;[exact(proj1(Ybi _ _ _ _ Put))|intros a R].
apply(YbpH _ _ _ _ _ A Put);intros ->;lia. }
destruct Post as(L & O);assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite L;exact D).
assert(Xu:Ya u(strlit "i") (n2w x))by(unfold Ya;rewrite L;exact X).
intros a Range;rewrite(IHcopy_block _ _ _ _ _ Du Xu Bound Fit Tail a Range);exact(O a Range).
Qed.
Ltac check_copy_block:=first[apply copy_advance|
lazymatch goal with |-copy_block _(Seq(StoreByte(Op _[_;_;Const(n2w ?k)])_)_)=>apply(copy_write _ true k)
| |-copy_block _(Seq(StoreByte _ _)_)=>apply(copy_write _ true 0)
| |-copy_block _(Seq(Store(Op _[_;_;Const(n2w ?k)])_)_)=>apply(copy_write _ false k)
| |-copy_block _(Seq(Store _ _)_)=>apply(copy_write _ false 0)end;[lia|check_copy_block]].
Definition Y2Y {F} (s:state 64 F)dst size:=exists x,x<=size /\ cursor s(strlit "i") (strlit "n")x size /\ Ya s(strlit "dst")dst.
Definition YejI {F} dst size(p:prog 64):=forall s t:state 64 F,Y2Y s dst size ->
evaluate(p,s)=(None,t) -> Y2Y t dst size /\ YdA s t(w2n dst)size.
Lemma Ycjp {F} dst size full d p :
copy_block d p -> store_body p=true -> counter_effect(strlit "i")p=Some d ->
counter_effect(strlit "dst")p=Some 0 -> counter_effect(strlit "n")p=Some 0 ->
0<d -> (full=false -> d=1) -> size+d<dimword 64 -> w2n dst+size<=dimword 64 ->
@YejI F dst size(While(chunk_guard(strlit "i") (strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Cap s t(x & Bound & Cur & D).
remember(size-x)as rem;revert x Heqrem s t Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros x -> s t Bound Cur D E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YXf _ _ _ _ full x size Cur Bound Fits Unit)in E.
destruct(N.leb_spec(x+d)size)as[Go|Done].
2:{ injection E as <-;split;[exists x;auto|intros a R;reflexivity]. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(Yapp p(dec_clock s)Ordinary)as R;rewrite B in R;destruct r;contradiction || discriminate E. }
destruct Cur as[I Narg];pose proof(Yh9j d p Shape(dec_clock s)u dst x size D I Go Cap B)as Mem.
pose proof(Yor _ _ _ Step(dec_clock s)_ I)as I';rewrite B in I';cbn[Yuo]in I';rewrite word_add_n2w in I'.
pose proof(Yor _ _ _ Out(dec_clock s)_ D)as D';rewrite B in D';cbn[Yuo]in D';rewrite(proj1 WORD_ADD_0)in D'.
pose proof(Yor _ _ _ Len(dec_clock s)_ Narg)as N';rewrite B in N';cbn[Yuo]in N';rewrite(proj1 WORD_ADD_0)in N'.
destruct(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u t Go(conj I' N')D' E)as(C & M).
split;[exact C|intros a R;rewrite M by exact R;exact(Mem a R)].
Qed.
Definition YboH {F} p:=forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Lemma YaUc {F} g p:store_body p=true -> @YboH F(While g p).
Proof.
intros Shape s t value;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
- pose proof(Yapp p(dec_clock s)Shape)as R;rewrite B in R;destruct r;contradiction || discriminate E.
- pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Definition copy_prefix {F} dst size p:=@YboH F p /\ @YejI F dst size p.
Lemma Ydor {F} dst size p q:@copy_prefix F dst size p -> @copy_prefix F dst size q ->
@copy_prefix F dst size(Seq p q).
Proof.
intros(Np & P) (Nq & Q);split.
- intros s t v E;destruct(Ydl _ _ _ _ _ Np E)as(u & _ & R);exact(Nq _ _ _ R).
- intros s t C E;destruct(Ya3 _ _ _ _ E)as(u & A & B).
destruct(P _ _ C A)as(Cu & O);destruct(Q _ _ Cu B)as(Ct & O');split;[exact Ct|intros a R;rewrite O',O by exact R;reflexivity].
Qed.
Lemma Ydoq {F} dst size e p:@copy_prefix F dst size p -> @copy_prefix F dst size(If e p panLang.Skip).
Proof.
intros(N & P);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(N _ _ _ E)|rewrite evaluate_eqn in E;discriminate E].
- intros s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[exact(P _ _ C E)|rewrite evaluate_eqn in E;injection E as <-;split;[exact C|intros a R;reflexivity]].
Qed.
Lemma Ycjr {F} dst size p q:@copy_prefix F dst size p ->
(forall(s t:state 64 F)v,Y2Y s dst size -> evaluate(q,s)=(Some(panSem.Return v),t) -> YdA s t(w2n dst)size) ->
forall(s t:state 64 F)v,Y2Y s dst size -> evaluate(Seq p q,s)=(Some(panSem.Return v),t) -> YdA s t(w2n dst)size.
Proof.
intros(N & P)Q s t v C E;destruct(Ydl _ _ _ _ _ N E)as(u & A & B).
destruct(P _ _ C A)as(Cu & O);intros a R;rewrite(Q _ _ _ Cu B a R);exact(O a R).
Qed.
Lemma YVH {F} (s t:state 64 F)dst size ret :
Ya s(strlit "dst")dst -> Ya s(strlit "n") (n2w size) ->
size+32<dimword 64 -> w2n dst+size<=dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
YdA s t(w2n dst)size.
Proof.
intros D Len Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & last & [= <-] & Run & ->).
set(start:=set_var(strlit "i") (ValWord(n2w 0))s)in Run.
assert(C:Y2Y start dst size)by(exists 0;split;[lia|];unfold cursor,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(YdA start last(w2n dst)size).
eapply(Ycjr dst size);[| |exact C|exact Run].
2:{ apply Ycjr;[|apply Ycjr;[|intros st en v _ R;rewrite(YoG _ _ _ R);intros a H;reflexivity]].
all:split;[apply YaUc;reflexivity|].
all:first[apply(Ycjp dst size true 8)|apply(Ycjp dst size false 1)];
[check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate || reflexivity|lia|exact Room]. }
apply Ydoq,Ydor.
all:split;[apply YaUc;reflexivity|].
all:first[apply(Ycjp dst size true 32)|apply(Ycjp dst size true 8)];
[check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room].
Qed.
End QnG.

Module Qas5.
Import Base.
Import words.
Import string.
Import mlstring.
Import asm.
Import ast.
Import panLang.
Import Ast.
Import QT.
Open Scope N_scope.
Definition base32:N:=2^32.
Definition YbUS:list N:=[3632069959;1008765974;1752287885;2541841041;2172737629;3092268470;3778125865;811880050].
Definition YgS :N:=List.fold_right(fun x r=>x+base32*r)0 YbUS.
Definition Ya3d:N:=3834012553.


Definition reg(name:string):exp 64:=Var Local(strlit name).
Definition literal n:exp 64:=panLang.Const(n2w n).
Definition low32 x:=Op And[x;literal(base32-1)].
Definition high32 x:=panLang.Shift Lsr x(literal 32).
Definition product32 x y:=Panop Mul[x;y]:exp 64.
Definition assign(name:string)e:=Assign Local(strlit name)e:prog 64.
Definition input_a:=["a0";"a1";"a2";"a3";"a4";"a5";"a6";"a7"].
Definition input_b:=["b0";"b1";"b2";"b3";"b4";"b5";"b6";"b7"].
Definition factors:=["m0";"m1";"m2";"m3";"m4";"m5";"m6";"m7"].
Definition outputs:=["u0";"u1";"u2";"u3";"u4";"u5";"u6"].
Definition YG3(xs:list string)i:=List.nth i xs "".
Definition YcGX x y: list(prog 64):=
[assign "pr" (product32 x y);assign "L" (Op Add[reg "L";low32(reg "pr")]);
assign "H" (Op Add[reg "H";high32(reg "pr")])].
Definition diagonal(col:nat) (eligible:nat->nat->bool) (term:nat->nat->list(prog 64)):=
List.flat_map(fun i=>let j:=(col-i)%nat in if(Nat.leb i col && Nat.ltb j 8 && eligible i j)%bool then term i j else[]) (List.seq 0 8).
Definition YeTD col:=diagonal col(fun _ _=>true)
(fun i j=>YcGX(reg(YG3 input_a i)) (reg(YG3 input_b j))).
Definition YejR col:=diagonal col(fun _ j=>negb(Nat.eqb j 0))
(fun i j=>YcGX(reg(YG3 factors i)) (literal(List.nth j YbUS 0))).
Definition YcQo col:=let m:=YG3 factors col in
[assign "dg" (low32(reg "col"));assign m(low32(product32(reg "dg") (literal Ya3d)));
assign "pr" (product32(reg m) (literal 3632069959));assign "col2" (Op Add[reg "dg";low32(reg "pr")]);
assign "c" (Op Add[high32(reg "col");reg "H";high32(reg "col2");high32(reg "pr")])].
Definition YcQn col:=
[assign(YG3 outputs(col-8)%nat) (low32(reg "col"));assign "c" (Op Add[high32(reg "col");reg "H"])].
Definition YciP col:=YeTD col ++ YejR col ++ [assign "col" (Op Add[reg "L";reg "c"])] ++
(if Nat.ltb col 8 then YcQo col else YcQn col) ++ [assign "L" (literal 0);assign "H" (literal 0)].
Fixpoint assignment_tail(p:prog 64):prog 64:=match p with Seq(Assign Local _ _)tail=>assignment_tail tail|_=>p end.
Fixpoint after_inputs(p:prog 64):prog 64:=match p with Dec _ _ _ tail=>after_inputs tail|_=>p end.
Definition accumulator:=after_inputs(Yh guestFn_fq_mul).
Definition YeNW:=assignment_tail accumulator.
Theorem Yf45 :
accumulator=List.fold_right(@Seq 64)YeNW(List.flat_map YciP(List.seq 0 15)).
Proof. vm_compute;reflexivity. Qed.
End Qas5.

Module QaMc.
Import Base.
Import Qas5.
Import panLang.
Open Scope N_scope.
Definition YCe x:=x mod base32.
Definition YXK x:=x/base32.
Definition YaTI x:=YCe(YCe x*Ya3d).
Definition YaGh x:=YaTI x*3632069959.
Lemma Ycbn x : x=YCe x+base32*YXK x.
Proof. unfold YCe,YXK;pose proof(N.div_mod x base32 ltac:(discriminate));lia. Qed.
Lemma Ya56 x : YCe x<base32.
Proof. apply N.mod_lt;discriminate. Qed.
Lemma YiaO x : YCe(YCe x+YCe(YaGh x))=0.
Proof.
unfold YCe,YaGh,YaTI,YCe.
set(d:=x mod base32).
rewrite(N.Div0.mul_mod_idemp_l(d*Ya3d)3632069959 base32).
rewrite N.Div0.add_mod_idemp_r.
replace(d+d*Ya3d*3632069959)with(d*(1+3632069959*Ya3d))by ring.
rewrite(N.Div0.mul_mod d(1+3632069959*Ya3d)base32).
change((1+3632069959*Ya3d)mod base32)with 0;rewrite N.mul_0_r;reflexivity.
Qed.
Definition Ya2P l h carry:=
let col:=l+carry in let pr:=YaGh col in
YXK col+h+YXK(YCe col+YCe pr)+YXK pr.
Definition Ya2O l h carry:=YXK(l+carry)+h.
Lemma YjzL l h carry :
l+base32*h+carry+YaGh(l+carry)=base32*Ya2P l h carry.
Proof.
set(col:=l+carry);pose proof(Ycbn col);pose proof(Ycbn(YaGh col));
pose proof(Ycbn(YCe col+YCe(YaGh col)))as S.
rewrite YiaO in S;unfold Ya2P;fold col;unfold base32 in *;lia.
Qed.
Lemma Yi3U l h carry :
l+base32*h+carry=YCe(l+carry)+base32*Ya2O l h carry.
Proof. pose proof(Ycbn(l+carry));unfold Ya2O,base32 in *;lia. Qed.
Fixpoint column_parts(products:list N):N*N:=
match products with[]=>(0,0)|p::ps=>let '(l,h):=column_parts ps in(YCe p+l,YXK p+h)end.
Lemma Yh6o ps : let '(l,h):=column_parts ps in
List.fold_right N.add 0 ps=l+base32*h.
Proof.
induction ps as[|p ps IH];[reflexivity|];cbn[column_parts List.fold_right];destruct(column_parts ps)as[l h].
pose proof(Ycbn p);unfold base32 in *;lia.
Qed.
Lemma Yh6p ps : List.Forall(fun x=>x<base32*base32)ps ->
let '(l,h):=column_parts ps in let n:=N.of_nat(List.length ps)in l<=n*(base32-1) /\ h<=n*(base32-1).
Proof.
intro H;induction H as[|p ps P _ IH];[split;reflexivity|];cbn[column_parts List.length];destruct(column_parts ps)as[l h].
rewrite Nat2N.inj_succ;destruct IH;pose proof(Ya56 p).
assert(YXK p<base32)by(apply N.div_lt_upper_bound;[discriminate|exact P]).
unfold base32 in *;lia.
Qed.
 
Lemma Yegm l h carry :
l<=15*(base32-1) -> h<=15*(base32-1) -> carry<32*base32 ->
let col:=l+carry in let pr:=YaGh col in
col<base32*base32 /\ pr<base32*base32 /\ YCe col+YCe pr<base32*base32 /\
Ya2P l h carry<32*base32 /\ Ya2O l h carry<32*base32.
Proof.
intros L H C col pr.
assert(P:pr<base32*base32).
{ unfold pr,YaGh,YaTI;pose proof(Ya56(YCe col*Ya3d));unfold base32 in *;lia. }
pose proof(Ya56 col)as D;pose proof(Ya56 pr)as R.
assert(Col:col<47*base32)by(unfold col,base32 in *;lia).
assert(Ch:YXK col<47)by(apply N.div_lt_upper_bound;[discriminate|rewrite N.mul_comm;exact Col]).
assert(Ph:YXK pr<base32)by(apply N.div_lt_upper_bound;[discriminate|exact P]).
assert(Dh:YXK(YCe col+YCe pr)<2)by(apply N.div_lt_upper_bound;[discriminate|unfold base32 in *;lia]).
unfold Ya2P,Ya2O;fold col pr;unfold base32 in *;repeat split;lia.
Qed.
End QaMc.

Module QaI4.
Import Base.
Open Scope N_scope.

 
Definition YaS6 m p r := if r <? m-p then 1 else 0.
Definition Ya0B p r := if r <? p then 0 else 1.

Lemma Yhxb m p r r' carry debt :
0<p -> p<m -> m<=2*p -> r<m -> r'<m -> carry<=1 -> 0<debt ->
r+p=r'+carry*m ->
2*(debt-carry)+YaS6 m p r' < 2*debt+YaS6 m p r.
Proof.
intros P M Half R R' C D Eqn.
destruct carry as[|[x|x|]];try lia.
- change(r+p=r'+0)in Eqn;unfold YaS6.
destruct(N.ltb_spec r(m-p)),(N.ltb_spec r' (m-p));lia.
- unfold YaS6;destruct(r <? m-p),(r' <? m-p);lia.
Qed.

Lemma Ylp9 m p r r' borrow excess :
0<p -> p<m -> m<=2*p -> r<m -> r'<m -> borrow<=1 -> 0<excess ->
r+borrow*m=r'+p ->
2*(excess-borrow)+Ya0B p r' < 2*excess+Ya0B p r.
Proof.
intros P M Half R R' B E Eqn.
destruct borrow as[|[x|x|]];try lia.
- change(r+0=r'+p)in Eqn;unfold Ya0B.
destruct(N.ltb_spec r p),(N.ltb_spec r' p);lia.
- unfold Ya0B;destruct(r <? p),(r' <? p);lia.
Qed.

Import words.
Import string.
Import mlstring.
Import QazW.
Import panSem.
Import Ast.
Import QarD QaER QaST QazA QT.
Definition Yc0E : list(word 64) :=
[n2w 18446744073709551615;n2w 4294967295;n2w 0;n2w 18446744069414584321].
Definition Yaoi:=limbs_value Yc0E.
Definition YSn:=2^256.
Lemma Ygyb : 0<Yaoi /\ Yaoi<YSn /\ YSn<=2*Yaoi.
Proof. vm_compute;intuition congruence. Qed.
Theorem Yj0s {F} (s t:state 64 F)a b c d ret excess :
let xs:=[a;b;c;d]in
YhX s(strlit "a")xs -> YhX s(strlit "b")Yc0E ->
evaluate(Yh guestFn_u256_sub,s)=(Some(panSem.Return ret),t) ->
0<excess -> exists rs,ret=packed rs /\
let r:=limbs_value xs in let next:=limbs_value rs in
let borrow:=if r <? Yaoi then 1 else 0 in
2*(excess-borrow)+Ya0B Yaoi next < 2*excess+Ya0B Yaoi r.
Proof.
intros xs A B Run E;unfold Yc0E in B.
destruct(Yfgm s t a b c d _ _ _ _ ret A B Run)as(rs & k & chain & out).
exists rs;split;[exact out|].
destruct(YegZ _ _ _ _ _ chain ltac:(reflexivity))as(K & Mod & Bal).
change(limb_modulus rs=YSn)in Mod.
change(limbs_value rs+YSn*w2n k+Yaoi+1=limbs_value xs+YSn+1)in Bal.
pose proof(Yaj6 rs)as Next;rewrite Mod in Next.
assert(Start:limbs_value xs<YSn)by exact(Yaj6 xs).
destruct Ygyb as(P & M & Half).
apply Ylp9 with(m:=YSn);try assumption.
- destruct(_ <? _);lia.
- destruct(N.ltb_spec(limbs_value xs)Yaoi);destruct(N.eq_dec(w2n k)0)as[Z|Z];
first[rewrite Z,N.mul_0_r in Bal;lia|assert(One:w2n k=1)by lia;rewrite One,N.mul_1_r in Bal;lia].
Qed.
End QaI4.

Module QaDe.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import backend_common.
Import Ast.
Import QT QarD QaER.
Open Scope N_scope.

Import lemmas.
Import asm.
Definition YOY(b:bool):word 64 := if b then n2w 1 else n2w 0.
Definition bit_return(b:bool) : prog 64 :=panLang.Return(panLang.Const(YOY b)).
Definition YeHQ(a b:exp 64) := Seq(If(Cmp Lower a b) (bit_return true)panLang.Skip) (bit_return false).
Definition Yeyq(a b:exp 64)rest :=Seq(If(Cmp NotEqual a b) (YeHQ a b)panLang.Skip)rest.
Local Opaque evaluate.
Lemma YeHX {F} (s:state 64 F)a b x y :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(YeHQ a b,s)=(Some(panSem.Return(ValWord(YOY(w2n x<?w2n y)))),empty_locals s).
Proof.
intros A B;unfold YeHQ;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite A,B.
cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n x<?w2n y);
cbn[bool_decide negb];unfold bit_return;rewrite ?(evaluate_eqn panLang.Skip),!(evaluate_eqn(panLang.Return _));reflexivity.
Qed.
Lemma Yi34 {F} (s:state 64 F)a b rest x y :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(Yeyq a b rest,s)=if decide(x=y)then evaluate(rest,s)
else(Some(panSem.Return(ValWord(YOY(w2n x<?w2n y)))),empty_locals s).
Proof.
intros A B;unfold Yeyq;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite A,B.
cbn[word_cmp ValWord];unfold bool_decide;destruct(decide(x=y));
cbn[bool_decide negb];[rewrite(evaluate_eqn panLang.Skip)|rewrite(YeHX _ _ _ _ _ A B)];reflexivity.
Qed.
Definition YdnX(x y:word 64) (low:bool) := if decide(x=y)then low else w2n x<?w2n y.
Lemma YbEr {F} (s:state 64 F)a b rest x y low :
eval s a=Some(ValWord x) -> eval s b=Some(ValWord y) ->
evaluate(rest,s)=(Some(panSem.Return(ValWord(YOY low))),empty_locals s) ->
evaluate(Yeyq a b rest,s)=(Some(panSem.Return(ValWord(YOY(YdnX x y low)))),empty_locals s).
Proof. intros A B R;rewrite(Yi34 _ _ _ _ _ _ A B);unfold YdnX;destruct(decide _);assumption || reflexivity. Qed.
Lemma YlHZ xs x : limbs_value(xs++[x])=limbs_value xs+limb_modulus xs*w2n x.
Proof.
induction xs;cbn[List.app limbs_value limb_modulus];[lia|rewrite IHxs;unfold radix;ring].
Qed.
Lemma Ygqa xs ys : List.length xs=List.length ys -> limb_modulus xs=limb_modulus ys.
Proof. revert ys;induction xs;intros[|y ys]L;try discriminate;[reflexivity|cbn[limb_modulus];rewrite(IHxs ys);congruence || now injection L]. Qed.
Lemma YbQq xs ys x y : List.length xs=List.length ys ->
(limbs_value(xs++[x])<?limbs_value(ys++[y]))=
YdnX x y(limbs_value xs<?limbs_value ys).
Proof.
intro len;rewrite !YlHZ,<- (Ygqa _ _ len).
pose proof(Yaj6 xs)as X;pose proof(Yaj6 ys)as Y.
rewrite <- (Ygqa _ _ len)in Y;unfold YdnX.
destruct(decide(x=y))as[->|D];[apply Bool.eq_true_iff_eq;rewrite !N.ltb_lt;lia|].
assert(w2n x<>w2n y)by(intro Eq;apply D,word_eq_w2n,Eq).
apply Bool.eq_true_iff_eq;rewrite !N.ltb_lt.
set(m:=limb_modulus xs)in *.
destruct(N.lt_ge_cases(w2n x) (w2n y)).
- assert(Hle:w2n x+1<=w2n y)by lia;pose proof(N.mul_le_mono_l _ _ m Hle);nia.
- assert(Hle:w2n y+1<=w2n x)by lia;pose proof(N.mul_le_mono_l _ _ m Hle);nia.
Qed.

Lemma Yg7x(x y:word 64) :
(limbs_value[x]<?limbs_value[y])=(w2n x<?w2n y).
Proof. cbn[limbs_value];rewrite !N.add_0_r;reflexivity. Qed.
Ltac read_compare_field A B := cbn[eval];rewrite ?A,?B;reflexivity.

Theorem Yhlk {F} (s:state 64 F)a0 a1 a2 a3 b0 b1 b2 b3 :
FLOOKUP(locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord[a0;a1;a2;a3])) ->
FLOOKUP(locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord[b0;b1;b2;b3])) ->
evaluate(Yh guestFn_u256_lt,s)=
(Some(panSem.Return(ValWord(YOY(limbs_value[a0;a1;a2;a3]<?limbs_value[b0;b1;b2;b3])))),empty_locals s).
Proof.
intros A B;cbn[Yh guestFn_u256_lt body].
pose proof(YbQq[a0;a1;a2] [b0;b1;b2]a3 b3 eq_refl)as H;cbn[List.app]in H;rewrite H;clear H.
apply YbEr;[read_compare_field A B|read_compare_field A B|].
pose proof(YbQq[a0;a1] [b0;b1]a2 b2 eq_refl)as H;cbn[List.app]in H;rewrite H;clear H.
apply YbEr;[read_compare_field A B|read_compare_field A B|].
pose proof(YbQq[a0] [b0]a1 b1 eq_refl)as H;cbn[List.app]in H;rewrite H;clear H.
apply YbEr;[read_compare_field A B|read_compare_field A B|].
rewrite Yg7x;apply YeHX;read_compare_field A B.
Qed.

Theorem YhMB {F} (s:state 64 F)a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 :
FLOOKUP(locals s) (strlit "a")=Some(panSem.RStruct(List.map ValWord[a0;a1;a2;a3;a4;a5])) ->
FLOOKUP(locals s) (strlit "b")=Some(panSem.RStruct(List.map ValWord[b0;b1;b2;b3;b4;b5])) ->
evaluate(Yh guestFn_bls_fp_lt_raw,s)=
(Some(panSem.Return(ValWord(YOY(limbs_value[a0;a1;a2;a3;a4;a5]<?limbs_value[b0;b1;b2;b3;b4;b5])))),empty_locals s).
Proof.
intros A B;cbn[Yh guestFn_bls_fp_lt_raw body].
pose proof(YbQq[a0;a1;a2;a3;a4] [b0;b1;b2;b3;b4]a5 b5 eq_refl)as H;cbn[List.app]in H;rewrite H;clear H.
apply YbEr;[read_compare_field A B|read_compare_field A B|].
pose proof(YbQq[a0;a1;a2;a3] [b0;b1;b2;b3]a4 b4 eq_refl)as H;cbn[List.app]in H;rewrite H;clear H.
apply YbEr;[read_compare_field A B|read_compare_field A B|].
pose proof(YbQq[a0;a1;a2] [b0;b1;b2]a3 b3 eq_refl)as H;cbn[List.app]in H;rewrite H;clear H.
apply YbEr;[read_compare_field A B|read_compare_field A B|].
pose proof(YbQq[a0;a1] [b0;b1]a2 b2 eq_refl)as H;cbn[List.app]in H;rewrite H;clear H.
apply YbEr;[read_compare_field A B|read_compare_field A B|].
pose proof(YbQq[a0] [b0]a1 b1 eq_refl)as H;cbn[List.app]in H;rewrite H;clear H.
apply YbEr;[read_compare_field A B|read_compare_field A B|].
rewrite Yg7x;apply YeHX;read_compare_field A B.
Qed.
End QaDe.
