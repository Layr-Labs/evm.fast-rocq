From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0004 ProofBatch0005 ProofBatch0006 ProofBatch0009 ProofBatch0014 ProofBatch0015 ProofBatch0016 ProofBatch0011 ProofBatch0019 ProofBatch0018 ProofBatch0007 ProofBatch0020 ProofBatch0010 ProofBatch0008 ProofBatch0021 ProofBatch0012 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.

Module QO4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import string.
Import mlstring.
Import QN QT QhQ.
Import Ast.

Import Qwi Qa0 Qwm QkY Qmq QZn Qdt.
Import QaP Qzp Qex.
Import QzV QaY QaC.
Import Qae Qat Qbta QaX Qfx.
Import Qdr.
Lemma YlUB {F} origin base size(s:state 64 F) :
size+32<dimword 64 -> YzR(YzR 0 size 32)size 8=size -> YbjD origin base size 0 s -> w2n base+size<=dimword 64 ->
YGg(Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts))
(chunk(strlit "i") (strlit "n")8(word_block zero_parts)))s(YbjD origin base size size).
Proof.
intros Fit End[C R]room;apply Ycic;eapply YbV5.
- exact(Ybo9 _ _ 32(wide_block zero_parts)size(YaeX origin base size) (fun st H=>H)ltac:(lia)ltac:(lia)
(fun x st more cur region=>Yfk5 origin base size st x cur region more room)0 s ltac:(lia)C R).
- intros u[Cur Region];change(cursor u(strlit "i") (strlit "n") (YzR 0 size 32)size)in Cur.
pose proof(Ybo9 _ _ 8(word_block zero_parts)size(YaeX origin base size) (fun st H=>H)ltac:(lia)ltac:(lia)
(fun x st more cur region=>Yfk6 origin base size st x cur region more room) (YzR 0 size 32)u ltac:(apply YaM0;lia)Cur Region)as Done.
rewrite End in Done;exact Done.
Qed.
Lemma Yh4v {F} (s t:state 64 F)size base value :
size+32<dimword 64 -> YzR(YzR 0 size 32)size 8=size ->
Ya s(strlit "dst")base -> Ya s(strlit "n") (n2w size) ->
aligned 3 base -> w2n base+size<=dimword 64 ->
evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return value),t) ->
value=ValWord(n2w 0) /\ globals t=globals s /\ forall a,YwE base size a -> memory t a=memory s a.
Proof.
intros Fit End D N A room E;change(Yh guestFn_memzero)with(Y2b(strlit "i") (strlit "n")zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & u & [= <-] & B & ->).
set(entry:=set_var(strlit "i") (ValWord(n2w 0))s)in B.
assert(start:YbjD s base size 0 entry)by
(unfold YbjD,cursor,YaeX,entry,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity).
pose proof(YlUB s base size entry Fit End start room)as passes.
destruct(YcG8(If(alignment_test zero_parts) (Seq(chunk(strlit "i") (strlit "n")32(wide_block zero_parts)) (chunk(strlit "i") (strlit "n")8(word_block zero_parts)))panLang.Skip)_ entry _ _(YbjD s base size size)ltac:(unfold YGg;rewrite Yrz;[exact passes|apply Yd9Q with(base:=base);[exact(proj1(proj2 start))|exact A]])B)
as(mid & [cur[dst[glob same]]] & tail).
unfold scan_suffix in tail;do 2(rewrite(evaluate_eqn(Seq _ _))in tail;cbn[evaluate_body]in tail;rewrite fix_clock_evaluate in tail;
match type of tail with context[evaluate(?lp,mid)] =>
let skip:=fresh in assert(skip:evaluate(lp,mid)=(None,mid))by
(apply YbQf;first[rewrite(YXf mid _ _ 8 true size size cur ltac:(lia)ltac:(lia)ltac:(discriminate))|rewrite(YXf mid _ _ 1 false size size cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with |- context[?a <=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite skip in tail end).
rewrite evaluate_eqn in tail;cbn[result_expr zero_parts Y1U guestFn_memzero body evaluate_body eval]in tail;
destruct(_<=?_)in tail;[injection tail as <- <-;repeat split;assumption|discriminate].
Qed.


Lemma Y2T {F} (s z:state 64 F)size base pc ls sh value :
size+32<dimword 64 -> YzR(YzR 0 size 32)size 8=size ->
code s=Yi -> lookup_code(code s) (strlit "memzero") [ValWord base;ValWord(n2w size)]=Some(pc,(ls,sh)) ->
aligned 3 base -> w2n base+size<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
globals z=globals s /\ forall a,YwE base size a -> memory z a=memory s a.
Proof.
intros Fit End C L A room E;unfold lookup_code in L;rewrite C,YX1 in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
apply(Yh4v _ _ size base _)in E;[exact(proj2 E)|exact Fit|exact End| | |exact A|exact room].
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w size)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QO4.

Module QaES.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbta QO4 QaJ QaF QaY QbN QaC.
Open Scope N_scope.
Local Opaque evaluate.
Definition YalQ {F} (s:state 64 F) (base:word 64)count:=
forall j,j<count ->memory s(base+n2w(8*j))%w=panSem.Word(n2w 0).
Definition YfkR offset :exp 64:=Op Add
([Var Local(strlit "dst");Var Local(strlit "i")]++if offset=?0 then[]else[Const(n2w offset)]).
Definition Ya1A offset:prog 64:=Store(YfkR offset)(Const(n2w 0)).
Lemma YlTT {F} (s:state 64 F)base x off:
Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w x) ->
eval s(YfkR off)=Some(ValWord(base+n2w(x+off))%w).
Proof.
intros D I;unfold YfkR;destruct(N.eqb_spec off 0)as[->|NZ];cbn[app eval extra.OPT_MMAP];rewrite D,I.
- rewrite N.add_0_r;change(Some(ValWord(base+(n2w x+n2w 0))%w)=Some(ValWord(base+n2w x)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- change(Some(ValWord(base+(n2w x+(n2w off+n2w 0)))%w)=Some(ValWord(base+n2w(x+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma YhsZ {F} (s t:state 64 F)base j off:
Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->
YalQ s base(j+off) ->evaluate(Ya1A(8*off),s)=(None,t) ->
Ya t(strlit "dst")base /\Ya t(strlit "i")(n2w(8*j)) /\ YalQ t base(j+off+1).
Proof.
intros D I Z E;pose proof(YlTT s base(8*j)(8*off)D I)as Addr.
rewrite <-N.mul_add_distr_l in Addr.
destruct(YbE s t _(Const(n2w 0))_(n2w 0)Addr eq_refl E)as(_ & New & Old).
pose proof(proj1(Ybi _ _ _ _ E))as L;split;[unfold Ya;rewrite L;exact D|split;[unfold Ya;rewrite L;exact I|]].
intros k K;destruct(decide((base+n2w(8*k))%w=(base+n2w(8*(j+off)))%w))as[Eq|Diff];[rewrite Eq;exact New|].
rewrite Old by exact Diff;apply Z;destruct(N.eq_dec k(j+off));[subst;contradiction|lia].
Qed.
Definition YfiL:prog 64:=Seq(Ya1A 0)(Seq(Ya1A 8)(Seq(Ya1A 16)(Seq(Ya1A 24)
(Assign Local(strlit "i")(increment(strlit "i")(n2w 32)))))).
Example reflected_wide_zero:wide_block Qbta.zero_parts=YfiL.
Proof. reflexivity. Qed.
Lemma YlMw {F} (s t:state 64 F)base j:
Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YalQ s base j ->
evaluate(YfiL,s)=(None,t) ->YalQ t base(j+4).
Proof.
intros D I Z E;unfold YfiL in E.
replace j with(j+0)in Z at 1 by lia.
let rec stores n := lazymatch type of E with evaluate(Seq(Ya1A ?offset)_,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(Ya3 _ _ _ _ E)as(mid & Step & More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:YalQ st base(j+n))by(replace(j+n)with ltac:(lazymatch type of Z with YalQ _ _ ?k=>exact k end)by lia;exact Z);
pose proof(YhsZ st mid base j n D I Next Step)as[D' [I' Z']];clear D I Z Next Step;rename D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in(n+1)in stores m | _=>idtac end in stores 0.
destruct(YcU _ _ _ _ E)as(v & _ & ->);replace(j+4)with(j+3+1)by lia;exact Z.
Qed.

Import Qa0 Qwm QaX Qdr QZ Qfx.
End QaES.

Module QaDg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbta QO4 QaJ QaF QaY QbN QaC.
Open Scope N_scope.
Local Opaque evaluate.
Import QaES Qa0 Qwm QaX Qdr QZ Qfx.
Definition YbD9 {F} origin base size(s:state 64 F):=
YaeX origin base size s /\ exists j,8*j<=size /\Ya s(strlit "i")(n2w(8*j)) /\YalQ s base j.
Lemma YfEt {F} origin base size x width(s:state 64 F)body:
0<width ->size+32<dimword 64 ->x+8*width<=size ->cursor s(strlit "i")(strlit "n")x size ->
YbD9 origin base size s ->
YGg body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size /\YaeX origin base size u) ->
(forall j u,Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YalQ s base j ->
evaluate(body,s)=(None,u) ->YalQ u base(j+width)) ->
YGg body s(fun u=>cursor u(strlit "i")(strlit "n")(x+8*width)size /\YbD9 origin base size u).
Proof.
intros Width Fits More Cur(Region & j & Small & Index & Z)Step Values.
assert(Eq:x=8*j).
{ pose proof(proj1 Cur)as I;unfold Ya in Index,I;rewrite Index in I;injection I as G.
change((8*j)mod dimword 64=x mod dimword 64)in G;rewrite !N.mod_small in G by lia;lia. }
unfold YGg in *;destruct(evaluate(body,s))as[[res|]u]eqn:E;[destruct res;exact Step|].
destruct Step as(C & R);split;[exact C|split;[exact R|exists(j+width);split;[lia|split]]].
- replace(8*(j+width))with(x+8*width)by lia;exact(proj1 C).
- exact(Values j u(proj1 Region)Index Z eq_refl).
Qed.
Lemma YjLa {F} (s t:state 64 F)base j:
Ya s(strlit "dst")base ->Ya s(strlit "i")(n2w(8*j)) ->YalQ s base j ->
evaluate(word_block zero_parts,s)=(None,t) ->YalQ t base(j+1).
Proof.
intros D I Z E;change(evaluate(Seq(Ya1A 0)(Assign Local(strlit "i") (increment(strlit "i")(n2w 8))),s)=(None,t))in E.
destruct(Ya3 _ _ _ _ E)as(u & Store & Assign).
replace j with(j+0)in Z at 1 by lia.
destruct(YhsZ s u base j 0 D I Z Store)as(_ & _ & More).
destruct(YcU _ _ _ _ Assign)as(v & _ & ->);rewrite N.add_0_r in More;exact More.
Qed.
Lemma Yh4w {F} origin base size(s:state 64 F):
size+32<dimword 64 ->YzR(YzR 0 size 32)size 8=size ->
cursor s(strlit "i")(strlit "n")0 size ->YbD9 origin base size s ->w2n base+size<=dimword 64 ->
YGg(Seq(chunk(strlit "i")(strlit "n")32(wide_block zero_parts))(chunk(strlit "i")(strlit "n")8(word_block zero_parts)))s
(fun u=>cursor u(strlit "i")(strlit "n")size size /\YbD9 origin base size u).
Proof.
intros Fit End C Before Room;apply Ycic;eapply YbV5.
- refine(Ybo9 _ _ 32 _ size(YbD9 origin base size) (fun st H=>H)ltac:(lia)Fit _ 0 s ltac:(lia)C Before).
intros x st Cap Cur Z;eapply(YfEt _ _ _ _ 4);[lia|exact Fit|exact Cap|exact Cur|exact Z| |].
+ exact(Yfk5 origin base size st x Cur(proj1 Z)Cap Room).
+ intros;rewrite reflected_wide_zero in *;eapply YlMw;eassumption.
- intros u[Cur Z];pose proof(Ybo9 _ _ 8(word_block zero_parts)size(YbD9 origin base size) (fun st H=>H)
ltac:(lia)ltac:(lia)ltac:(intros x st Cap Cx Out;eapply(YfEt _ _ _ _ 1);
[lia|exact Fit|exact Cap|exact Cx|exact Out|exact(Yfk6 origin base size st x Cx(proj1 Out)Cap Room)|exact(fun j u=>YjLa st u base j)])
(YzR 0 size 32)u ltac:(apply YaM0;lia)Cur Z)as Done;rewrite End in Done;exact Done.
Qed.

Theorem YbBu {F} size(s t:state 64 F)base v:
size+32<dimword 64 ->YzR(YzR 0 size 32)size 8=size ->
Ya s(strlit "dst")base ->Ya s(strlit "n")(n2w size) ->
aligned 3 base ->w2n base+size<=dimword 64 ->
evaluate(Yh guestFn_memzero,s)=(Some(panSem.Return v),t) ->YalQ t base(size/8).
Proof.
intros Fit End D N A Room E;change(Yh guestFn_memzero)with(Y2b(strlit "i")(strlit "n")Qbta.zero_parts)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0 & u & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in Body.
assert(C:cursor entry(strlit "i")(strlit "n")0 size)by(unfold cursor,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:Ya entry(strlit "dst")base)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Zero:YbD9 s base size entry).
{ split;[split;[exact Dst|split;reflexivity]|exists 0;split;[lia|split;[exact(proj1 C)|intros j J;lia]]]. }
pose proof(Yh4w s base size entry Fit End C Zero Room)as Pass.
destruct(YcG8(If(alignment_test Qbta.zero_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block Qbta.zero_parts))(chunk(strlit "i")(strlit "n")8(word_block Qbta.zero_parts)))panLang.Skip)
_ entry _ _(fun u=>cursor u(strlit "i")(strlit "n")size size /\YbD9 s base size u)
ltac:(unfold YGg;rewrite Yrz;[exact Pass|apply Yd9Q with(base:=base);assumption])Body)as(mid & [Cur Data] & Tail).
unfold scan_suffix in Tail;do 2(rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid))by
(apply YbQf;first[rewrite(YXf mid _ _ 8 true size size Cur ltac:(lia)ltac:(lia)ltac:(discriminate))|
rewrite(YXf mid _ _ 1 false size size Cur ltac:(lia)ltac:(lia)ltac:(reflexivity))];match goal with |-context[?a <=? ?b]=>destruct(N.leb_spec a b);[lia|reflexivity]end);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn[result_expr Qbta.zero_parts Y1U guestFn_memzero body evaluate_body eval]in Tail.
destruct(_<=?_)in Tail;[injection Tail as <- <-|discriminate Tail].
destruct Data as(_ & j & Small & Index & Z);pose proof(proj1 Cur)as I.
unfold Ya in I;rewrite Index in I;injection I as Eq;change((8*j)mod dimword 64=size mod dimword 64)in Eq.
rewrite !N.mod_small in Eq by lia;replace(size/8)with j by lia;exact Z.
Qed.
End QaDg.

Module QbR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaDg QaES QhD Qaw QT QN QQ Qav Qdr QO4 QU QY QJ QaM Qam Qb0 QcE Qa8.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YtI:prog 64:=Call(Some(Some(Global,strlit "bo"),None))(strlit "alloc")[Const(n2w 88)].
Definition YpV:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Global(strlit "bo");Const(n2w 88)].
Definition YrY:=match Yjd with Dec _ _ _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>Skip end.
Definition Yaq:=Seq YtI(Seq YpV YrY).
Definition Yid(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None))f _)_=>
bool_decide(k=strlit "bo" /\ f=strlit "alloc")|_=>false end.
End QbR.

Module QPi.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast GasLimit.
Import QU Q4S Qak QnN QY Qat QT QN QcN Qag QbFl.
Open Scope N_scope.

Definition YkL key off : exp 64 := panLang.Load One(increment key(n2w off)).









Lemma YlFt {F} (s:state 64 F)a b left :
eval s a=Some(ValWord left) -> eval s(Cmp NotEqual a b)=Some(ValWord(n2w 0)) ->
eval s b=Some(ValWord left).
Proof.
intros A;cbn[eval];rewrite A;destruct(eval s b)as[[[right]| | ]|];try discriminate.
cbn[word_cmp];destruct(decide(left=right))as[->|D];[reflexivity|].
cbn[ValWord];destruct(bool_decide(left=right))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|discriminate].
Qed.



 
End QPi.

Module QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast GasLimit.
Import Qav QcE QbR Qa8 QPi Qb0 QaM Qam QY QJ QU QT Q4S Qak QN Qat Qhj Qfb Qaa QnN.
Open Scope N_scope.
Local Opaque Yi evaluate.



Lemma YjYe {F} (s:state 64 F)off v:
eval s(Ya7(strlit "bo")off)=Some(ValWord v) ->
exists bo,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\Yj s bo off=panSem.Word v.
Proof.
intro L;pose proof L as E;unfold Ya7 in E;cbn[eval]in E.
destruct(eval s(Yfl(strlit "bo")off))as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(YDM _ _ _ _ A)as(bo & k & B & K & _).
exists bo;split;[exact B|eapply Ym5;[apply Ydy;exact B|exact L]].
Qed.
Lemma Yhm {F} (s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[p]| |]|];try discriminate.
cbn[ValWord mem_load mem_load_f];destruct(is_wf_shape _ _);try discriminate;
destruct(classical_dec _);try discriminate;destruct(memory s p)as[w];intros[= <-];exists w;reflexivity.
Qed.








Lemma Yam5 {F} k f es(s t:state 64 F):
evaluate(Call(Some(Some(Global,k),None))f es,s)=(None,t) ->locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _);try discriminate;
destruct(lookup_code _ _ _)as[[pc[ls sh]]|];try discriminate;
destruct(clock s=?0);try discriminate;rewrite fix_clock_evaluate;
destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate;
destruct(negb _);try discriminate;destruct(is_valid_value _ _ _ _);[intros[= <-];reflexivity|discriminate].
Qed.
End QcJ.

Module QaB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaa Qc2 QcJ QPi Qb0 Qam QaM QJ Qa8 QN QU QcE Qav QT.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition Ylj name(p:prog 64):=match p with
|Seq(panLang.Call(Some(None,None))f _)_=>bool_decide(f=strlit name)|_=>false end.
Definition YbD5 name p:=match prefix_target(Ylj name) []p with Some q=>q|_=>panLang.Skip end.
Definition YnQ:=YbD5 "validate_header" attempt_body.
Definition Yo0:=match YnQ with Seq _ q=>q|_=>panLang.Skip end.
Definition YK1:prog 64:=panLang.Call(Some(None,None))(strlit "validate_header")[loc "parent";loc "hdr"].
Example attempt_validation:prefix_target(Ylj "validate_header") []attempt_body=Some(Seq YK1 Yo0).
Proof. reflexivity. Qed.
Definition Yall:=match Yo0 with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YafQ:prog 64:=panLang.Call(Some(Some(Global,strlit "be"),None))(strlit "alloc")[Const(n2w 120)].
Example YdWW:Yo0=Seq panLang.Skip(Seq YafQ Yall).
Proof. reflexivity. Qed.
Definition YoP:prog 64:=panLang.Call(Some(None,None))(strlit "execute_block")[loc "si";loc "hdr"].
Definition YamO:=match YbD5 "execute_block" Yall with Seq _ q=>q|_=>panLang.Skip end.



Import asm.
Import QnN Qak QY.


Definition Yxo:=Yh guestFn_validate_header.








Lemma YaB {F} p q(s t:state 64 F)ret:
falls_through p=true ->evaluate(Seq p q,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Fall E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[out|]u]eqn:B;[injection E as -> _;exact(False_rect _(Yih p Fall _ _ _ B))|eauto].
Qed.




Import Q4S QY.









Import GasLimit.
End QaB.

Module QbvI.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QaFd QahO Qar1 QajO Qek Qa1 Qca QaK Qdi Qbj QQ Qay QaH QT Qak Qbp Qrd QU Qac Qbu QaM.
Open Scope N_scope.

Import QbRt QG2 QgZ QN QJ Qhj Qv6 QkZ.
Import Qqs Qri Qbu Qb6 QPo QqD Qdn QdG.
Import QKj Ql4 QcBv Qaa Qa8 Qbl.
Import QaUY QUz.
Definition Yji5 op f:=(op=244 /\ f=guestFn_op_delegatecall \/ op=250 /\ f=guestFn_op_staticcall).
Definition YhTv cap:=Yggx+Yh1h+cap.
Local Opaque YchS Yh.







 
Definition YiTV {F} pre(s:state 64 F)e:=match e with
|opcode_returned b _=>forall pc f,eval s(Ya7(strlit "ev")0)=Some pc ->
let at_call:=Ybj(Ya2 s)pc in eval at_call Yan=Some(ValWord(w2w b)) ->
Yji5(w2n b)f ->
Ycj(Yh f)(set_locals FEMPTY(dec_clock(YaY at_call(w2w b))))(Yh guestFn_run_precompile)pre
| _=>True end.
Inductive funded_sites {F} pre:state 64 F->state 64 F->list frame_event->Prop:=
| funded_end s:funded_sites pre s s[]
| funded_next s u t e es:YiTV pre(dec_clock s)e -> Ysm(dec_clock s)u e ->
evaluate(YU,dec_clock s)=(None,u) -> funded_sites pre u t es -> funded_sites pre s t(e::es).
End QbvI.

Module Qbyu.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import QaFd QahO Qar1 QajO Qek Qa1 Qca QaK Qdi Qbj QQ Qay QaH QT Qak Qbp Qrd QU Qac Qbu QaM.
Open Scope N_scope.

Import QbRt QG2 QgZ QN QJ Qhj Qv6 QkZ.
Import Qqs Qri Qbu Qb6 QPo QqD Qdn QdG.
Import QKj Ql4 QcBv Qaa Qa8 Qbl.
Import QaUY QUz.
Import QbvI.
Record frame_cost_row := { row_work:N;Ye3s:N;row_uncounted:N;row_calls:N }.


Local Opaque YchS YhTv.
End Qbyu.

Module QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QcJ QaM QJ Qa8 QT QN Qc2 Qay QaH QdG Qbu Qbl QQ Qbyu Qbj QbvI Qaa Qav Qam.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Definition Ycl:=Yh guestFn_process_message.
Definition YgFI(p:prog 64):=match p with Seq(If _(DecCall k _ _ _ _)_)_=>bool_decide(k=strlit "prep_snapshot")|_=>false end.
Definition YgFw:=match prefix_target YgFI[]Ycl with Some p=>p|_=>Skip end.
Definition preparation:=match YgFw with Seq p _=>p|_=>Skip end.
Definition prepared:=match YgFw with Seq _ q=>q|_=>Skip end.


Definition drive:prog 64:=Call(Some(None,None))(strlit "run_frames")[].
Definition YDi:=Seq drive(panLang.Return(loc "child")).


Definition driver:=Yh guestFn_run_frames.
Theorem Yiyq {F} (s t:state 64 F)ret k:
mapped s ->evaluate(YDi,s)=(Some(panSem.Return ret),t) ->source_work YI YDi s=Some k ->
exists entry mid rv j,reached YDi s driver entry /\mapped entry /\evaluate(driver,entry)=(Some(panSem.Return rv),mid) /\
source_work YI driver entry=Some j /\k=4+j /\memory mid=memory t /\
FLOOKUP(locals s)(strlit "child")=Some ret /\memory entry=memory s /\globals entry=globals s.
Proof.
intros M E W;destruct(YaB drive _ _ _ _ eq_refl E)as(u & Call & End).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
injection A as <-;assert(D:FLOOKUP Yi(strlit "run_frames")=Some([], (driver,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->.
assert(Clock:clock s<>0)by(intro Z;pose proof Call as X;unfold drive in X;rewrite evaluate_eqn in X;cbn[evaluate_body extra.OPT_MMAP option.OPTION_BIND]in X;rewrite L,Z in X;discriminate X).
assert(Ent:entry_call s(strlit "run_frames") []driver ls sh)by(exists[];auto).
set(entry:=set_locals ls(dec_clock s))in *.
assert(R:reached YDi s driver entry)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
destruct(YaQ YI driver entry)as(j & J).
unfold YDi in W;rewrite Ybn in W;cbn[work_layer]in W;rewrite Call in W;unfold drive in W;cbn[work_layer]in W.
unfold Yi4 in W;change(extra.OPT_MMAP(eval s) [])with(@Some(list(panSem.v 64)) [])in W;cbn[option.OPTION_BIND]in W;rewrite L in W.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|];fold entry in W;rewrite Run,J in W.
rewrite evaluate_eqn in End;cbn[evaluate_body eval loc set_locals locals]in End.
destruct(FLOOKUP(locals s)(strlit "child"))as[child|]eqn:Child;[|discriminate End].
destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
exists entry,mid,rv,j;split;[exact R|];split;[exact M|];split;[exact Run|];split;[exact J|split;[injection W as <-;change(1+((1+(j+0))+2)=4+j);lia|auto]].
Qed.




Definition YgGW:=before_mark YgFI Ycl.
Definition driver_prefix:=before_mark(Ylj "run_frames")prepared.
Inductive process_driver_split {F} (s:state 64 F) (k:N):option(state 64 F*N)->N->Prop:=
| prepared_return pre prep paid x last ret:
source_work YI YgGW s=Some pre ->reached Ycl s preparation x ->
evaluate(preparation,x)=(Some(panSem.Return ret),last) ->source_work YI preparation x=Some prep ->
paid=pre+prep ->k=paid ->process_driver_split s k None paid
| executed_driver pre prep setup x y entry mid out j paid:
source_work YI YgGW s=Some pre ->reached Ycl s preparation x ->
evaluate(preparation,x)=(None,y) ->source_work YI preparation x=Some prep ->
source_work YI driver_prefix y=Some setup ->reached Ycl s driver entry ->mapped entry ->
evaluate(driver,entry)=(Some(panSem.Return out),mid) ->source_work YI driver entry=Some j ->
paid=pre+prep+setup+3 ->k=paid+j ->process_driver_split s k(Some(entry,j))paid.
End QaQ.

Module Q4G.
Import Base.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QcSR QbbC QcBw QcBx QT QN Qay QaH Qb3 Qdn Qb6 QqD Qdt QbP QpK QaQ.
Open Scope N_scope.
Definition YfOw:=Ybby |+ (strlit "set_delegation",Yenf) |+ (strlit "prepare_dispatch",Yepn) |+ (strlit "state_restore",YcXw).
Definition YfOt:=List.map strlit["frame_state_gas_used";"depth0_prepare";"state_snapshot";"scratch_release";"frame_mem_release";"refill_frame_state_gas";"frame_halt"].
Definition Yajo:=List.fold_left YtH YfOt YfOw.







Local Opaque YaZ Ybby YcxX YtH.
Lemma YcN6 {F}:@Ydk F(YaZ Yajo).
Proof.
assert(D:FLOOKUP Yi(strlit "set_delegation")=Some([],(Yh guestFn_set_delegation,One)))by(vm_compute;reflexivity).
assert(P:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(Yh guestFn_prepare_dispatch,One)))by(vm_compute;reflexivity).
assert(R:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(@YmI F _ _ _ _ _ _ Yebi D YioT)as Sd.
pose proof(@YmI F _ _ _ _ _ _ Sd P Yiww)as Sp.
pose proof(@YmI F _ _ _ _ _ _ Sp R YgmV)as Sr.
exact(YoB YtH(fun t=>@Ydk F(YaZ t)) (@YIh F)YfOt YfOw Sr).
Qed.
End Q4G.

Module Qmo.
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
Import QN QU QaX QhP Qat Qgk QaF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition scratch_key:=strlit "scratch_ptr".
Definition Yzw:=strlit "frame_mem_ptr".
Definition YaRy {F} (s:state 64 F)orig fp sp:=
globals s=orig |+ (scratch_key,ValWord sp) /\ FLOOKUP orig Yzw=Some(ValWord fp) /\ w2n fp<=w2n sp.
Definition YcFY(e:exp 64):=match e with panLang.Const _|Op _ _|Panop _ _=>true|_=>false end.
Lemma Yfj1 {F} e(s:state 64 F)v : YcFY e=true -> eval s e=Some v -> exists w,v=ValWord w.
Proof.
destruct e;try discriminate;cbn[YcFY];intros _ E.
- injection E as <-;eauto.
- exact(Yxb _ _ _ _ E).
- cbn[eval]in E;destruct(extra.OPT_MMAP _ _)in E;try discriminate E;destruct(list.EVERY _ _)in E;try discriminate E.
lazymatch type of E with context[option_map _ ?o]=>destruct o in E end;try discriminate E;injection E as <-;eauto.
Qed.
Lemma YcAK {F} name expr tail(s t:state 64 F)fp sp ret :
code s=Yi -> FLOOKUP(globals s)Yzw=Some(ValWord fp) ->
FLOOKUP(globals s)scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> YcFY expr=true ->
evaluate(DecCall name One(strlit "scratch_alloc") [expr]tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)ptr bytes,eval s expr=Some(ValWord bytes) /\
locals u=locals s |+ (name,ValWord ptr) /\ memory u=memory s /\ code u=Yi /\
globals u=globals s |+ (scratch_key,ValWord ptr) /\ w2n fp<=w2n ptr /\ w2n ptr+w2n bytes<=w2n sp /\
memory t=memory last /\ globals t=globals last /\ evaluate(tail,u)=(Some(panSem.Return ret),last).
Proof.
intros C Fp Sp Order Arg E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & A & L & Alloc & Run & ->).
cbn[extra.OPT_MMAP]in A;destruct(eval s expr)as[v|]eqn:V in A;try discriminate A;injection A as <-.
destruct(Yfj1 _ _ _ Arg V)as[bytes ->];unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yya bytes _ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)scratch_key=Some(ValWord p))in S0;rewrite Sp in S0;injection S0 as <-.
change(FLOOKUP(globals s)Yzw=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
lazymatch type of Run with evaluate(_,?st)=_=>exists st,last,(Ypx bytes sp),bytes end.
repeat split;try assumption;try reflexivity;[exact(eq_trans Cz C)|apply Room,Order].
Qed.
Definition scratch_field key size names(a rhs:exp 64):=match a with
|Op Add[Var Local k;panLang.Const off]=>bool_decide(k=key) && (w2n off+8<=?size) && scalar_field names rhs
|_=>false end.
Fixpoint scratch_fields key size names(p:prog 64):bool:=
match p with
| Seq(Store a e)q=>scratch_field key size names a e && scratch_fields key size names q
| DecCall k One f[e]q=>bool_decide(k<>key) && bool_decide(f=strlit "scratch_alloc") && YcFY e && scratch_fields key size(k::names)q
| panLang.Return(Var Local k)=>bool_decide(k=key)
|_=>false end.
Lemma Yk3K {F} key size names a rhs tail(s t:state 64 F)base ret :
scratch_field key size names a rhs=true -> Ya s key base -> YBo names s -> w2n base+size<=dimword 64 ->
evaluate(Seq(Store a rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\ code u=code s /\
(forall x,YwE base size x -> memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
destruct a;try discriminate;destruct b;try discriminate;destruct l as[|ea[|eb[|ec rest]]];try discriminate;destruct ea;try discriminate;destruct v;try discriminate;destruct eb;try discriminate.
cbn[scratch_field];intros Check W S Room E;repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[K Off]Scalar];apply bool_decide_spec in K;subst;apply N.leb_le in Off.
destruct(Yc7S _ _ _ Scalar S)as(val & V).
destruct(YdXv _ _ _ _ _ _ _ _(Ybc s key base w W)V E)as(u & Lu & Gu & Other & Run).
exists u;repeat split;try assumption.
- pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(evaluate_code_invariant _ _ _ _ Run)as Cu;congruence.
- intros x Outside;apply Other;intro Eq;subst x;unfold YwE in Outside;unfold word_add in Outside;rewrite w2n_n2w,N.mod_small in Outside by lia;lia.
Qed.
Definition Yf6z {F} (s t:state 64 F)orig(fp sp base:word 64)size ret:=
ret=ValWord base /\ (exists low,YaRy t orig fp low /\ w2n low<=w2n sp) /\
forall a,YwE base size a -> memory t a=memory s a.
Theorem Ye5n {F} key size : forall p names,scratch_fields key size names p=true ->
forall(s t:state 64 F)orig fp sp base ret,code s=Yi -> YaRy s orig fp sp ->
Ya s key base -> YBo names s -> w2n base+size<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> Yf6z s t orig fp sp base size ret.
Proof.
fix IH 1;intros p names Check s t orig fp sp base ret C Arena W Scalars Room E.
destruct p;cbn[scratch_fields]in Check;try discriminate Check.
- destruct p1;try discriminate Check;apply Bool.andb_true_iff in Check as[Field Rest].
destruct(Yk3K _ _ _ _ _ _ _ _ _ _ Field W Scalars Room E)as(u & L & G & Cu & Mem & Run).
assert(A:YaRy u orig fp sp)by(unfold YaRy;rewrite G;exact Arena).
assert(K:Ya u key base)by(unfold Ya;rewrite L;exact W).
assert(S:YBo names u)by(intros k In;rewrite L;apply Scalars,In).
destruct(IH _ _ Rest u t orig fp sp base ret(eq_trans Cu C)A K S Room Run)as(-> & Low & Out).
split;[reflexivity|split;[exact Low|intros a O;rewrite Out,Mem by exact O;reflexivity]].
- destruct s0;try discriminate Check;destruct l as[|e[|b rest]];try discriminate Check.
repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[[Diff Fn]Arg]Q];apply bool_decide_spec in Diff,Fn;subst m0.
destruct Arena as(Gs & F0 & Order).
assert(Ptrs:FLOOKUP(globals s)Yzw=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp))
by(rewrite Gs,!FLOOKUP_UPDATE;split;[exact F0|reflexivity]).
destruct Ptrs as[Fp Sp];destruct(YcAK _ _ _ _ _ _ _ _ C Fp Sp Order Arg E)as(u & last & ptr & bytes & V & L & M & Cu & Gu & Low & Space & Mt & Gt & Run).
assert(Au:YaRy u orig fp ptr)by(unfold YaRy;rewrite Gu,Gs,FUPDATE_EQ;auto).
assert(K:Ya u key base)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence || exact W).
assert(S:YBo(m::names)u).
{ intros k In;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[eexists;reflexivity|].
destruct In as[Eq|I];[congruence|apply Scalars,I]. }
destruct(IH _ _ Q u last orig fp ptr base ret Cu Au K S Room Run)as(-> & (low & Al & Le) & Out).
split;[reflexivity|split;[exists low;split;[unfold YaRy;rewrite Gt;exact Al|lia]|intros a O;rewrite Mt,Out,M by exact O;reflexivity]].
- destruct e;try discriminate Check;destruct v;try discriminate Check;apply bool_decide_spec in Check;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite W in E;destruct(_<=?_)in E;[injection E as <- <-|discriminate E].
split;[reflexivity|split;[exists sp;split;[exact Arena|lia]|intros;reflexivity]].
Qed.
End Qmo.

Module Qbtd.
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
Import QdQ Qav.
Local Opaque evaluate.
Import QbN QaC Qg1 Qa7 QaMD.
Import Qb7W QiG Qib.
Import QbRn QPo.
Lemma YdBJ {F} (s t:state 64 F)idx : Ya s(strlit "pc")idx ->
evaluate(YPl,s)=(None,t) ->
exists d,1<=w2n d<=33 /\ Ya t(strlit "pc") (idx+d)%w.
Proof.
intros Idx E;destruct(YdH _ _ _ _ _ _ E)as(byte & u & Read & Inner & ->).
change(eval s(LoadByte Ybtl)=Some byte)in Read;cbn[eval]in Read;destruct(eval s Ybtl)as[[[addr]| | ]|]in Read;try discriminate Read;
destruct(mem_load_byte _ _ _ _)in Read;try discriminate Read;injection Read as <-.
match type of Inner with evaluate(_,?u0)=_=>set(opst:=u0)in * end.
destruct(YdH _ _ _ _ _ _ Inner)as(init & final & [= <-] & Run & ->).
match type of Run with evaluate(_,?u0)=_=>set(entry:=u0)in * end.
destruct(Ya3 _ _ _ _ Run)as(mid & Choice & Inc).
change(evaluate(Yaj0,entry)=(None,mid))in Choice.
assert(O:exists op,Ya entry(strlit "op")op)by(unfold entry,opst,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;eexists;reflexivity).
destruct O as[op O].
assert(A:adv_ok entry)by(exists(n2w 1);split;[unfold entry,opst,YaL9;msg_locals|change(1<=1<=33);lia]).
destruct(YgdB entry mid op O A Choice)as(d & D & Small).
assert(I:Ya entry(strlit "pc")idx)by(unfold entry,opst;msg_locals).
pose proof(Yor(strlit "pc")Yaj0 0 eq_refl entry idx I)as Same;rewrite Choice,(proj1 WORD_ADD_0)in Same.
destruct(YcU _ _ _ _ Inc)as(next & Val & ->).
pose proof(Yapq mid(Var Local(strlit "pc")) (Var Local YaL9)idx d Same D)as Sum.
unfold YaL9 in Sum;rewrite Sum in Val;injection Val as <-.
set(endst:=set_var(strlit "pc") (ValWord(idx+d)%w)mid).
assert(Pc:Ya(YcP s(YcP opst endst(strlit "adv")) (strlit "op")) (strlit "pc") (idx+d)%w).
{ apply YcI;[discriminate|apply YcI;[discriminate|unfold endst;msg_locals]]. }
exists d;auto.
Qed.
Definition YjjZ {F} (n:word 64) (st:state 64 F)remaining :=
mapped st /\ Ya st(strlit "n")n /\ exists pc,Ya st(strlit "pc")pc /\ remaining=w2n n-w2n pc.
Lemma YgdD {F} (s:state 64 F)pc n flag :
Ya s(strlit "pc")pc -> Ya s(strlit "n")n ->
eval s YaOV=Some(ValWord flag) -> flag<>n2w 0 -> w2n pc<w2n n.
Proof.
intros P N G NZ;cbn[YaOV eval]in G;rewrite P,N in G.
change(Some(ValWord(if word_lo pc n then n2w 1 else n2w 0))=Some(ValWord flag))in G.
rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n pc) (w2n n));[assumption|injection G as <-;contradiction].
Qed.
Definition YcJ7 len := YI Yaaz+
(YI Yaaz+match YdL(fun _=>None)YPl with Some price=>price|None=>0 end)*len.
Theorem YjjX {F} (s t:state 64 F)n pc r k :
mapped s -> Ya s(strlit "n")n -> Ya s(strlit "pc")pc ->
w2n n+32<dimword 64 -> evaluate(Yaaz,s)=(r,t) -> r<>Some TimeOut ->
source_work YI Yaaz s=Some k -> k<=YcJ7(w2n n-w2n pc).
Proof.
intros Map Len Pc Fit E Good W;unfold YcJ7.
lazymatch goal with |- context[match ?quote with Some _ => _ | None => _ end] =>
let norm:=eval vm_compute in quote in change quote with norm end.
eapply(YnI YI YaOV YPl(YjjZ n));
[|split;[exact Map|split;[exact Len|exists pc;auto]]|exact E|exact Good|exact W].
intros st j flag res u[M[N[p[P ->]]]]G NZ Pos Run Ok.
pose proof(YgdD st p n flag P N G NZ)as Active.
split.
- intros h J;let price:=eval vm_compute in(YdL(fun _=>None)YPl)in
lazymatch price with Some ?cost =>
refine(@Ye7 F(fun _=>None)_ YPl cost _(dec_clock st)res u h M Run Ok J);
[intros f args b sh z _ Q;discriminate Q|vm_compute;reflexivity]end.
- destruct res as[exit|];[destruct exit|];try lia.
+ exfalso;exact(YFQ YPl eq_refl _ _ Run).
+ destruct(YdBJ(dec_clock st)u p P Run)as(d & Width & Next).
pose proof(Yor(strlit "n")YPl 0 eq_refl(dec_clock st)n N)as Same.
rewrite Run,(proj1 WORD_ADD_0)in Same.
exists(w2n n-w2n(p+d)%w);split.
* unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
* split;[exact(YP _ _ _ _ Run M)|split;[exact Same|exists(p+d)%w;auto]].
Qed.
Lemma YgP6 len : YcJ7 len=4+105*len.
Proof. reflexivity. Qed.
End Qbtd.

Module QbbD.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.
Lemma YdI1 {F} (s t:state 64 F)ret :
code s=Yi ->
evaluate(Yh guestFn_frame_mem_alloc,s)=(Some(panSem.Return ret),t) ->
exists p q,ret=ValWord p /\ FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord p) /\
memory t=memory s /\ globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q) /\
exists sp,FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n q<=w2n sp.
Proof.
intros C E;destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & u & P & First & ->).
apply Y0H in First;[|exact C];destruct First as(Test & Next).
destruct(YMW _ _ _ Test)as(avail & n & Diff & Narg & Enough).
destruct(YaR8 _ _ _ _ Diff)as(lim & p & High & Plocal & _).
cbn[eval set_var set_locals locals]in Plocal;rewrite FLOOKUP_UPDATE in Plocal;injection Plocal as ->.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(qv & v & Calc & Second & ->).
apply Y0H in Second;[|exact C];destruct Second as(Test2 & End).
destruct(YMW _ _ _ Test2)as(sp & q & High2 & Qlocal & Order).
cbn[eval set_var set_locals locals]in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as ->.
apply(YcfN _ _ _ p q _)in End;try solve[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
exists p,q;destruct End as(-> & M & G);repeat split;try assumption;try reflexivity;exists sp;auto.
Qed.


Definition YecD:=after_memory_allocation(Yh guestFn_frame_new).
Definition YcQ4 := DecCall(strlit "mem")One(strlit "frame_mem_alloc") [panLang.Const(n2w 1024)]YecD.


Lemma YaVY {F} dst rhs tail(s t:state 64 F)e val ret :
Ya s(strlit "e")e -> eval s rhs=Some(ValWord val) ->
evaluate(Seq(Store(YaUO dst)rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\ globals u=globals s /\
(forall a,a<>(e+n2w dst)%w -> memory u a=memory s a) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros De R E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & End).
destruct(Ybi _ _ _ _ Put)as[L G].
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ De)R Put)as(_ & _ & Other).
exists u;auto.
Qed.
Definition Ycow {F} (s u:state 64 F):=exists q sp,globals u=globals s |+ (strlit "frame_mem_ptr",ValWord q) /\ FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n q<=w2n sp.
Theorem YiPW {F} (s t:state 64 F)e msg mark gas bank ret :
code s=Yi -> Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
Ya s(strlit "mem_mark")mark -> w2n e+280<=dimword 64 -> (w2n msg+176<=w2n e \/ w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(YcQ4,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),Yj u e 64=panSem.Word gas /\ Yj u e 72=panSem.Word bank /\
Ya u(strlit "msg")msg /\ Ya u(strlit "e")e /\
(forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory u a=memory s a) /\ t=YcP s last(strlit "mem") /\ Ycow s u /\ (mapped s -> mapped u) /\ evaluate(YY0,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Mark Bounds Sep Room G B E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct;pose proof(proj1(evaluate_invariants _ _ _ _ E))as Dt.
apply YdI1 in Call;[|exact C];destruct Call as(p & q & -> & Prev & M & Gl & sp & High & Order).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Bind:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "mem_mark")mark /\ Ya entry(strlit "mem")p)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as(De0 & Sr0 & Mk & Mp).
destruct(YaVY 224(local_arg "mem_mark")_ _ _ e mark ret De0 Mk Body)as(v & Lv & Gv & Ov & T1).
assert(Dev:Ya v(strlit "e")e /\ Ya v(strlit "mem")p)by(unfold Ya;rewrite Lv;auto).
destruct Dev as(Dev & Pv).
destruct(YaVY 24(local_arg "mem")_ _ _ e p ret Dev Pv T1)as(w & Lw & Gw & Ow & T2).
assert(Dew:Ya w(strlit "e")e)by(unfold Ya;rewrite Lw;exact Dev).
destruct(YaVY 40(panLang.Const(n2w 1024))_ _ _ e(n2w 1024)ret Dew eq_refl T2)as(y & Ly & Gy & Oy & T3).
assert(Keys:Ya y(strlit "e")e /\ Ya y(strlit "msg")msg)by(unfold Ya;rewrite Ly,Lw,Lv;auto).
destruct Keys as[DeY SrY].
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory y a=memory s a).
{ intros a Above;rewrite Oy,Ow,Ov;[exact(f_equal(fun f=>f a)M)|..];intro Eq;subst a;rewrite !Yq in Above by lia;lia. }
assert(Offset:forall i,i<=48 -> (w2n(msg+n2w i)%w<w2n e \/w2n e+280<=w2n(msg+n2w i)%w))by(intros;rewrite Yq by lia;lia).
destruct(Yjg8 y last e msg gas bank ret DeY SrY Bounds Sep Room)as(u & Lu & Gu & Reg & Bank & Outside & End);
[unfold Yj;rewrite Far by(apply Offset;lia);exact G|unfold Yj;rewrite Far by(apply Offset;lia);exact B|exact T3|].
assert(Change:Ycow s u)by(exists q,sp;rewrite Gu,Gy,Gw,Gv;repeat split;assumption).
assert(Map:mapped s -> mapped u).
{ intros[Code Dom];rewrite Finish in Ct,Dt;change(code last=code s)in Ct;change(memaddrs last=memaddrs s)in Dt.
pose proof(evaluate_code_invariant _ _ _ _ End)as Cl;pose proof(proj1(evaluate_invariants _ _ _ _ End))as Dl;split;congruence. }
exists u,last;repeat first[assumption|reflexivity|split];try solve[unfold Ya;rewrite Lu;assumption].
intros a Above;rewrite Outside,Far by exact Above;reflexivity.
Qed.
End QbbD.

Module Qbhr.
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
Import QdQ Qav.
Local Opaque evaluate.
Import QbN QaC Qg1 Qa7 QaMD.
Import Qb7W QiG Qib.
Import QbRn QPo.
Import Qbtd QAi Qu6 Qdx Qrp QdG QnN.
Lemma YemE {F} key sh f args tail a b(s:state 64 F) (post:state 64 F -> Prop) :
mapped s ->
(forall params body ret ls,FLOOKUP Yi f=Some(params,(body,ret)) ->
let entry:=set_locals ls(dec_clock s)in YbV entry body a /\
forall v u,evaluate(body,entry)=(Some(panSem.Return v),u) -> post u) ->
(forall(u:state 64 F)v,mapped u -> post u -> YbV(set_var key v(set_locals(locals s)u))tail b) ->
YbV s(DecCall key sh f args tail) (YI(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection W as <-;lia].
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


Definition YbUE:=match Yh guestFn_compute_jumpdests with DecCall _ _ _[a]_=>a|_=>panLang.Const(n2w 0)end.
Definition Ybn4:=panLang.Call(Some(None,None)) (strlit "memzero") [Var Local(strlit "bm");YbUE].
Definition YcI0:=panLang.Return(Var Local(strlit "bm")):prog 64.
Definition YhKK:=Seq Ybn4(Dec(strlit "pc")One(panLang.Const(n2w 0)) (Seq Yaaz YcI0)).
Lemma Ydn0 : Yh guestFn_compute_jumpdests=
DecCall(strlit "bm")One(strlit "scratch_alloc") [YbUE]YhKK.
Proof. reflexivity. Qed.
Definition YhKE:=(YaZ YXI(strlit "scratch_alloc"),YdL(YaZ YXI)Ybn4).
Lemma YhZr:YhKE=(Some 83,Some 2590459777797).
Proof. vm_compute;reflexivity. Qed.
Definition Ybgo bytes clear:=10+(83+(1+(clear+(2+(1+(YcJ7 bytes+2)))))).


Local Opaque YXI YaZ.
Theorem YgeI {F} (s:state 64 F)n clear : mapped s -> Ya s(strlit "n")n ->
w2n n+32<dimword 64 -> (forall u:state 64 F,mapped u -> Ya u(strlit "n")n -> YbV u Ybn4 clear) -> YbV s(Yh guestFn_compute_jumpdests) (Ybgo(w2n n)clear).
Proof.
intros M N Fit ClearPrice;rewrite Ydn0;unfold Ybgo.
refine(YemE _ _ _ _ _ 83 _ s(fun _=>True)M _ _).
- intros ps p sh ls L;split;[|auto];intros r t k;exact(YaVR _ _ _ _ _ L(f_equal fst YhZr) (set_locals ls(dec_clock s))r t k M).
- intros u v Mu _;set(entry:=set_var(strlit "bm")v(set_locals(locals s)u)).
assert(Ne:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
apply(Ys3 entry _ _ clear).
+ exact(ClearPrice entry Mu Ne).
+ intros z Clear;destruct(YxW _ _ _ _ Clear)as(Lz & _).
assert(Nz:Ya z(strlit "n")n)by(unfold Ya;rewrite Lz;exact Ne).
pose proof(YP _ _ _ _ Clear Mu)as Mz.
intros r t k E Ok W;refine(Yqr _ _ _ _ _ _ _ _ _ _ E Ok W).
intros init[= <-]t' r' k';set(st:=set_var(strlit "pc") (ValWord(n2w 0))z).
apply(YGN Yaaz YcI0(YcJ7(w2n n))2 st Mz).
* assert(Keys:Ya st(strlit "n")n /\ Ya st(strlit "pc") (n2w 0))by
(unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Keys as[Ln Pc];intros o y h Run Good Cost.
pose proof(YjjX st y n(n2w 0)o h Mz Ln Pc Fit Run Good Cost)as Price.
change(w2n(n2w 0:word 64))with 0 in Price;rewrite N.sub_0_r in Price;exact Price.
* apply(Ye7 _(@YaVR F));reflexivity.
Qed.
End Qbhr.

Module Qag6.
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
Import QdQ Qav.
Local Opaque evaluate.
Import QbN QaC Qg1 Qa7 QaMD.
Import Qb7W QiG Qib.
Import QbRn QPo.
Import QZ QaF Qak QaJ Qat Qbtd Qag Qcv.
Definition YcI1(pc:word 64):=8*(w2n pc/64).
Definition YLZ(len:word 64):=8*((w2n len+63)/64)+8.
Definition Yfvd:=match Yaj0 with If _(Store a _)_=>a|_=>panLang.Const(n2w 0)end.
Lemma YhKz {F} (s:state 64 F)bm pc :
Ya s(strlit "bm")bm -> Ya s(strlit "pc")pc ->
eval s Yfvd=Some(ValWord(bm+n2w(YcI1 pc))%w).
Proof.
intros B P;cbn[Yfvd Yaj0 YPl Yaaz Yh guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite B,P.
change(Some(ValWord(bm+((word_lsr pc 6*n2w 8)+n2w 0))%w)=Some(ValWord(bm+n2w(YcI1 pc))%w)).
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n(word_lsr pc 6))at 1.
rewrite word_mul_n2w,w2n_lsr;unfold YcI1;rewrite N.mul_comm;reflexivity.
Qed.
Lemma YhKI pc len : w2n pc<w2n len -> YcI1 pc+8<=YLZ len.
Proof.
intros Less;unfold YLZ,YcI1.
assert(w2n pc/64<=(w2n len+63)/64)by(apply N.Div0.div_le_mono;lia);lia.
Qed.
Import Qgk QcE QbbD QEU.
Definition Yfve:=match Yaj0 with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YhKH:=match Yaj0 with If _ p _=>p|_=>panLang.Skip end.
Definition Yfvf:=match Yaj0 with If _ _ p=>p|_=>panLang.Skip end.
Definition Yedd {F} (s t:state 64 F)bm len :=
globals t=globals s /\ forall a,YwE bm(YLZ len)a -> memory t a=memory s a.
Lemma YhKC {F} (s t:state 64 F)bm pc len :
code s=Yi -> Ya s(strlit "bm")bm -> Ya s(strlit "pc")pc ->
w2n pc<w2n len -> w2n bm+YLZ len<=dimword 64 ->
evaluate(Yaj0,s)=(None,t) -> Yedd s t bm len.
Proof.
intros C B P Active Room E.
change(evaluate(If Yfve YhKH Yfvf,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s Yfve)as[[[flag]| | ]|]in E;try discriminate E.
destruct(negb _)in E.
- destruct(Yuk _ _ _ _ E)as(v & V);destruct(Yxb _ _ _ _ V)as(w & ->).
destruct(YbE _ _ _ _ _ _(YhKz s bm pc B P)V E)as(_ & Put & Other).
destruct(Ybi _ _ _ _ E)as(_ & G);split;[exact G|].
intros a Out;apply Other;intro Eq;subst a;pose proof(YhKI _ _ Active)as Offset.
unfold YwE in Out;rewrite Yq in Out by lia;lia.
- pose proof(Yf6 no_reads(@YgZ F)Yfvf eq_refl s t None C E)as Equal.
split;[exact(f_equal snd Equal)|intros a _;exact(f_equal(fun pair=>fst pair a)Equal)].
Qed.
Lemma YhKA {F} (s t:state 64 F)bm pc len :
code s=Yi -> Ya s(strlit "bm")bm -> Ya s(strlit "pc")pc ->
w2n pc<w2n len -> w2n bm+YLZ len<=dimword 64 ->
evaluate(YPl,s)=(None,t) -> Yedd s t bm len.
Proof.
intros C B P Active Room E.
destruct(YdH _ _ _ _ _ _ E)as(byte & u & Read & Inner & ->).
destruct(YdH _ _ _ _ _ _ Inner)as(init & v & _ & Body & ->).
destruct(Ya3 _ _ _ _ Body)as(mid & Choice & Inc).
lazymatch type of Choice with evaluate(_,?st)=_=>set(entry:=st)in Choice end.
assert(Ke:Ya entry(strlit "bm")bm /\ Ya entry(strlit "pc")pc)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Ke as[Be Pe];destruct(YhKC entry mid _ _ _ C Be Pe Active Room Choice)as[G Mem].
destruct(YcU _ _ _ _ Inc)as(next & Val & ->);split;[exact G|exact Mem].
Qed.
Lemma YhKG {F} (s t:state 64 F)bm len pc r :
code s=Yi -> Ya s(strlit "pc")pc -> Ya s(strlit "bm")bm ->
Ya s(strlit "n")len -> w2n bm+YLZ len<=dimword 64 ->
evaluate(Yaaz,s)=(r,t) ->
(r=None -> Yedd s t bm len /\ Ya t(strlit "bm")bm) /\
(forall v,r<>Some(panSem.Return v)).
Proof.
revert pc r t;remember(clock s)as k eqn:K;revert s K.
induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> pc r t C P B N Room Run.
change(evaluate(While YaOV YPl,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s YaOV)as[[[flag]| | ]|]eqn:G;try solve[injection Run as <- <-;split;discriminate].
destruct(bool_decide(flag=n2w 0))eqn:Z;cbn[negb]in Run.
{ injection Run as <- <-;split;[intros _;split;[split;auto|exact B]|discriminate]. }
destruct(clock s=?0)eqn:Zero;[injection Run as <- <-;split;discriminate|apply N.eqb_neq in Zero].
destruct(evaluate(YPl,dec_clock s))as[[exit|]u]eqn:Step.
{ pose proof(Yih YPl eq_refl _ _ _ Step)as Fall.
destruct exit;try contradiction;injection Run as <- <-;split;discriminate. }
assert(Active:w2n pc<w2n len)by(eapply YgdD;[exact P|exact N|exact G|intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence]).
destruct(YhKA(dec_clock s)u bm pc len C B P Active Room Step)as(Gl & Mem).
assert(Next:Ya u(strlit "n")len /\ Ya u(strlit "bm")bm).
{ split;[pose proof(Yor(strlit "n")YPl 0 eq_refl(dec_clock s)len N)as V|
pose proof(Yor(strlit "bm")YPl 0 eq_refl(dec_clock s)bm B)as V];rewrite Step,(proj1 WORD_ADD_0)in V;exact V. }
destruct Next as[Nu Bu];destruct(YdBJ(dec_clock s)u pc P Step)as(d & Width & Pu).
assert(Sm:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Step)as H;cbn[clock dec_clock set_clock]in H;lia).
destruct(IH _ Sm u eq_refl _ r t(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Pu Bu Nu Room Run)as[Done NoRet].
split;[|exact NoRet];intros ->;destruct(Done eq_refl)as([Gt Mt] & Bt);split;[split;[exact(eq_trans Gt Gl)|intros a Out;rewrite Mt by exact Out;apply Mem,Out]|exact Bt].
Qed.
Import Qbhr Qi3 QO4 QhP Qdr.
Import alignment.
Lemma YdjJ {F} (s:state 64 F)len :
Ya s(strlit "n")len -> w2n len+63<dimword 64 ->
eval s YbUE=Some(ValWord(n2w(YLZ len))).
Proof.
intros N Fit;cbn[YbUE Yh guestFn_compute_jumpdests body eval extra.OPT_MMAP];rewrite N.
change(Some(ValWord((word_lsr(len+(n2w 63+n2w 0))%w 6*n2w 8)+(n2w 8+n2w 0))%w)=Some(ValWord(n2w(YLZ len)))).
rewrite !(proj1 WORD_ADD_0);rewrite <-(n2w_w2n(word_lsr(len+n2w 63)%w 6))at 1.
rewrite word_mul_n2w,word_add_n2w,w2n_lsr,Yq by exact Fit.
unfold YLZ;change(2^6)with 64;rewrite N.mul_comm;reflexivity.
Qed.
Lemma YhKB len : w2n len+63<dimword 64 -> YLZ len+32<dimword 64.
Proof. intro H;unfold YLZ;change(dimword 64)with 18446744073709551616 in *;lia. Qed.
Lemma YhKD len : YzR(YzR 0(YLZ len)32) (YLZ len)8=YLZ len.
Proof.
unfold YLZ,YzR,chunk_count;set(k:=(w2n len+63)/64);lia.
Qed.
Theorem Y2X {F} (s t:state 64 F)len fp sp ret :
code s=Yi -> Ya s(strlit "n")len -> w2n len+63<dimword 64 ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) -> w2n fp<=w2n sp ->
evaluate(Yh guestFn_compute_jumpdests,s)=(Some(panSem.Return ret),t) ->
exists bm,ret=ValWord bm /\ w2n fp<=w2n bm /\ w2n bm+YLZ len<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
forall a,YwE bm(YLZ len)a -> memory t a=memory s a.
Proof.
intros C N Fit Fp Sp Order Run;rewrite Ydn0 in Run.
pose proof(YhKB len Fit)as Small.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & rv & u & last & A & L & Alloc & Body & ->).
cbn[extra.OPT_MMAP]in A;rewrite(YdjJ s len N Fit)in A;injection A as <-.
unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yya(n2w(YLZ len))_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & S0 & F0 & Low & Room & -> & Mem & Gl).
change(globals(set_locals _(dec_clock s)))with(globals s)in S0,F0.
rewrite Fp in F0;injection F0 as <-;rewrite Sp in S0;injection S0 as <-.
set(bm:=Ypx(n2w(YLZ len))sp)in *;specialize(Room Order);rewrite w2n_n2w,N.mod_small in Room by lia.
assert(Al:aligned 3 bm=true)by(unfold bm,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Keys:Ya entry(strlit "bm")bm /\ Ya entry(strlit "n")len)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Keys as[Bm Ne];destruct(Yp5 _ _ _ _ _ _ Body)as(vs & b & lc & sh & res & z & Args & L & Clear & Scan).
change(extra.OPT_MMAP(eval entry) [Var Local(strlit "bm");YbUE]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval entry(Var Local(strlit "bm")))with(FLOOKUP(locals entry)(strlit "bm"))in Args;rewrite Bm,(YdjJ entry len Ne Fit)in Args;injection Args as <-.
destruct(Y2T entry z(YLZ len)bm _ _ _ _ Small(YhKD len) (eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Clear)as(Gz & Outside).
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(init & v & [= <-] & Loop & ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in Loop end.
assert(K:Ya start(strlit "pc") (n2w 0) /\ Ya start(strlit "n")len /\ Ya start(strlit "bm")bm)
by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct K as(P0 & Ns & Bs).
change(evaluate(Seq Yaaz YcI0,start)=(Some(panSem.Return ret),v))in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
destruct(evaluate(Yaaz,start))as[r mid]eqn:ScanLoop.
destruct(YhKG start mid bm len(n2w 0)r(eq_trans(evaluate_code_invariant _ _ _ _ Clear) (eq_trans Cu C))P0 Bs Ns ltac:(pose proof(w2n_lt sp);lia)ScanLoop)as[Frame NoRet].
destruct r as[exit|];[injection Loop as -> ->;contradiction(NoRet ret eq_refl)|].
destruct(Frame eq_refl)as([Gmid High] & Ptr).
pose proof(Yuw _ _ _ _ Loop)as V;change(FLOOKUP(locals mid) (strlit "bm")=Some ret)in V;rewrite Ptr in V;injection V as <-.
apply YLD in Loop;subst v.
exists bm;repeat split;try assumption;try reflexivity.
- change(globals mid=globals s |+ (strlit "scratch_ptr",ValWord bm));rewrite Gmid;change(globals z=globals s |+ (strlit "scratch_ptr",ValWord bm));rewrite Gz;exact Gl.
- intros a Out;change(memory mid a=memory s a);rewrite High by exact Out;change(memory z a=memory s a);rewrite Outside by exact Out;exact(f_equal(fun m=>m a)Mem).
Qed.
End Qag6.

Module QZI.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import Qag6 Qbtd Qbhr.
Definition after_bitmap:=match YY0 with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Theorem Yf0a {F} (s t:state 64 F)e msg fp sp len gas bank ret :
code s=Yi -> Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s e 64=panSem.Word gas -> Yj s e 72=panSem.Word bank ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)bm,(forall a,w2n e+280<=w2n a ->memory u a=memory s a) /\Yj u e 64=panSem.Word gas /\ Yj u e 72=panSem.Word bank /\
Yj u e 80=panSem.Word bm /\ Ya u(strlit "e")e /\ Ya u(strlit "msg")msg /\
w2n fp<=w2n bm /\ w2n bm+YLZ len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybc s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Y2X entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e /\ Ya next(strlit "msg")msg /\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcM _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(YbE next u _(local_arg "jd")_ bm(Ybc next _ _(n2w 80)En)Jd Put)as(_ & New & Other).
destruct(Ybi _ _ _ _ Put)as(Lu & Gu).
assert(Transfer:forall i,i<80 -> Yj u e i=Yj s e i).
{ intros i Small;unfold Yj;rewrite Other;[change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(MapU:mapped s -> mapped u)by(intro Map;apply(YP _ _ _ _ Put);exact(YP _ _ _ _ Call Map)).
assert(Far:forall a,w2n e+280<=w2n a ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;right;lia|intro Eq;subst a;rewrite Yq in Above by lia;lia]. }
exists u,last,bm;repeat first[assumption|reflexivity|split];try solve[unfold Ya;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
Theorem YiPM {F} (s t:state 64 F)e msg fp sp len gas bank ret :
code s=Yi -> Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s e 64=panSem.Word gas -> Yj s e 72=panSem.Word bank ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)bm,Yj u e 64=panSem.Word gas /\ Yj u e 72=panSem.Word bank /\
Yj u e 80=panSem.Word bm /\ Ya u(strlit "e")e /\ Ya u(strlit "msg")msg /\
w2n fp<=w2n bm /\ w2n bm+YLZ len<=w2n sp /\
globals u=globals s |+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s -> mapped u) /\ memory t=memory last /\ globals t=globals last /\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof. intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(Yf0a s t e msg fp sp len gas bank ret C De Sr Fp Sp Order Below Room Len Fit G B E)
as(u & last & bm & _ & Rest);exists u,last,bm;exact Rest. Qed.
End QZI.

Module QNq.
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
Definition YcAH {F} (s t:state 64 F) (fp sp:word 64)bytes(ret:panSem.v 64):=
exists base low,ret=ValWord base /\ w2n fp<=w2n low /\ w2n low<=w2n base /\ w2n base+bytes<=w2n sp /\
globals t=globals s |+ (scratch_key,ValWord low) /\
forall a,YwE base bytes a -> memory t a=memory s a.
Lemma header_allocation {F} key bytes tail(s t:state 64 F)fp sp ret :
code s=Yi -> FLOOKUP(globals s)Yzw=Some(ValWord fp) ->
FLOOKUP(globals s)scratch_key=Some(ValWord sp) -> w2n fp<=w2n sp -> bytes<dimword 64 ->
(forall(entry last:state 64 F)base,code entry=Yi -> locals entry=locals s |+ (key,ValWord base) ->
YaRy entry(globals s)fp base -> w2n base+bytes<=dimword 64 ->
evaluate(tail,entry)=(Some(panSem.Return ret),last) ->
Yf6z entry last(globals s)fp base base bytes ret) ->
evaluate(DecCall key One(strlit "scratch_alloc") [panLang.Const(n2w bytes)]tail,s)=(Some(panSem.Return ret),t) ->
YcAH s t fp sp bytes ret.
Proof.
intros C Fp Sp Ord Fit Finish E.
destruct(YcAK key(panLang.Const(n2w bytes))tail s t fp sp ret C Fp Sp Ord eq_refl E)as(u & last & base & b & V & L & M & Cu & Gu & Low & Room & Mt & Gt & Tail).
injection V as <-;rewrite w2n_n2w,N.mod_small in Room by exact Fit.
destruct(Finish u last base Cu L(conj Gu(conj Fp Low))ltac:(pose proof(w2n_lt sp);lia)Tail)as(-> & (low & (G & F0 & Order) & Le) & Out).
exists base,low;repeat split;try assumption;try congruence;try reflexivity.
intros a O;rewrite Mt,Out,M by exact O;reflexivity.
Qed.
Definition YcrG:=match Yh guestFn_lst_new_scratch with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem Ye5p {F} (s t:state 64 F)fp sp cap ret :
code s=Yi -> Ya s(strlit "cap")cap ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> evaluate(Yh guestFn_lst_new_scratch,s)=(Some(panSem.Return ret),t) ->
YcAH s t fp sp 24 ret.
Proof.
intros C Cap Fp Sp Ord E;refine(header_allocation(strlit "l")24 YcrG s t fp sp ret C Fp Sp Ord ltac:(vm_compute;reflexivity)_ E).
intros entry last base Cu L A Room Tail.
apply(Ye5n(strlit "l")24 YcrG[strlit "cap"]eq_refl entry last _ _ _ _ _ Cu A);[| |exact Room|exact Tail].
- unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- intros k[<-|[]];rewrite L,FLOOKUP_UPDATE;exists(panSem.Word cap);exact Cap.
Qed.
Definition Yccw:=match Yh guestFn_htab_new_scratch with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition table_fields:=match Yccw with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition table_names:=List.map strlit["key_len";"stride";"cap";"ncap"].
Lemma Yhgh:scratch_fields(strlit "t")88 table_names table_fields=true.
Proof. reflexivity. Qed.
Theorem Ycaq {F} (s t:state 64 F)fp sp keylen cap ret :
code s=Yi -> Ya s(strlit "key_len")keylen -> Ya s(strlit "cap")cap ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> evaluate(Yh guestFn_htab_new_scratch,s)=(Some(panSem.Return ret),t) ->
YcAH s t fp sp 88 ret.
Proof.
intros C Key Cap Fp Sp Ord E;refine(header_allocation(strlit "t")88 Yccw s t fp sp ret C Fp Sp Ord ltac:(vm_compute;reflexivity)_ E).
intros entry last base Cu L A Room Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & u & V & T & ->).
destruct(Yxb _ _ _ _ V)as(stride & ->).
destruct(returned_decl _ _ _ _ _ _ _ T)as(v & z & Vc & Guard & ->).
cbn[eval set_var set_locals locals]in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set(before:=st)in Guard end.
assert(Ncap:Ya before(strlit "ncap")cap)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Guard.
cbn[evaluate_body eval]in Guard;rewrite Ncap in Guard;cbn[ValWord]in Guard.
assert(Fields:exists(st:state 64 F),code st=code entry /\ globals st=globals entry /\ memory st=memory entry /\
Ya st(strlit "t")base /\ YBo table_names st /\ evaluate(table_fields,st)=(Some(panSem.Return ret),z)).
{ lazymatch type of Guard with context[if negb ?b then _ else _]=>destruct(negb b)in Guard end.
- rewrite(evaluate_eqn(Assign _ _ _))in Guard;cbn[evaluate_body eval]in Guard.
lazymatch type of Guard with context[is_valid_value ?x ?y ?z ?w]=>destruct(is_valid_value x y z w)in Guard end;try discriminate Guard.
lazymatch type of Guard with evaluate(_,?st)=_=>exists st end.
repeat split;try reflexivity;try exact Guard.
+ unfold before,Ya;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;
unfold before;cbn[set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first[reflexivity|exact Key|exact Cap].
- rewrite(evaluate_eqn panLang.Skip)in Guard.
exists before;repeat split;try reflexivity;try exact Guard.
+ unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;reflexivity.
+ intros key In;cbn[table_names List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;
unfold before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
eexists;first[reflexivity|exact Key|exact Cap]. }
destruct Fields as(st & Cst & Gst & Mst & Base & Scalars & Done).
assert(Ast:YaRy st(globals s)fp base)by(unfold YaRy;rewrite Gst;exact A).
destruct(Ye5n _ _ _ _ Yhgh st z _ _ _ _ _(eq_trans Cst Cu)Ast Base Scalars Room Done)
as(-> & Low & Outside);split;[reflexivity|split;[exact Low|intros a O;change(memory z a=memory entry a);rewrite Outside,Mst by exact O;reflexivity]].
Qed.
End QNq.

Module QRS.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition scratch_below {F} (s:state 64 F)fp(e:word 64):=
exists sp,FLOOKUP(globals s)Yzw=Some(ValWord fp) /\ FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Definition Ybyo {F} (limit:N) (p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s -> scratch_below s fp e -> Ya s(strlit "e")e -> w2n e+280<=dimword 64 ->
w2n e<=w2n a<w2n e+limit -> evaluate(p,s)=(Some(panSem.Return ret),t) -> scratch_below t fp e /\ memory t a=memory s a.
Lemma Yd0e {F limit} off rhs p : limit<=w2n off<280 -> @Ybyo F limit p ->
@Ybyo F limit(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Safe s t fp e a ret M A E Room Band Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & Tail).
destruct(Ybi _ _ _ _ Put)as(L & G).
assert(Au:scratch_below u fp e)by(unfold scratch_below;rewrite G;exact A).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite L;exact E).
destruct(Safe u t fp e a ret(YP _ _ _ _ Put M)Au Eu Room Band Tail)as(At & Eq).
split;[exact At|rewrite Eq].
apply(Ysh s u(QU.increment(strlit "e")off)rhs(e+off)%w(w2n e+limit)M(Ybc _ _ _ _ E));[unfold word_add;rewrite w2n_n2w,N.mod_small;lia|exact Put|lia].
Qed.
Lemma YgVD {F limit} : @Ybyo F limit(panLang.Return(Var Local(strlit "e"))).
Proof. intros s t fp e a ret M A E Room Band Run;apply YLD in Run;subst t;split;[exact A|reflexivity]. Qed.
Lemma Yejj {F} (s t:state 64 F)fp sp e sz a ret :
w2n sp<=w2n e -> w2n e<=w2n a -> YcAH s t fp sp sz ret ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> scratch_below t fp e /\ memory t a=memory s a.
Proof.
intros Bound Hi(base & low & _ & Order & Below & Size & G & Mem)Fp;split.
- exists low;rewrite G,!FLOOKUP_UPDATE;repeat split;auto;lia.
- apply Mem;right;lia.
Qed.
Definition Ych2 {F} f args:=forall(s t:state 64 F)vs p ls sh fp e a ret,
mapped s -> scratch_below s fp e -> w2n e<=w2n a ->
extra.OPT_MMAP(eval s)args=Some vs -> lookup_code(code s)f vs=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) -> scratch_below t fp e /\ memory t a=memory s a.
Lemma Yec4 {F limit} k f args tail : k<>strlit "e" -> @Ych2 F f args -> @Ybyo F limit tail ->
@Ybyo F limit(DecCall k One f args tail).
Proof.
intros Diff Call Safe s t fp e a ret M A E Room Band Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
destruct(Call s u vs pc ls sh fp e a v M A(proj1 Band)V L B)as(Au & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in Tail end.
assert(Eu:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact E).
destruct(Safe entry last fp e a ret(YP _ _ _ _ B M)Au Eu Room Band Tail)as(At & Eq).
split;[exact At|exact(eq_trans Eq Mem)].
Qed.
Lemma YehI {F} : @Ych2 F(strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp & Fp & Sp & Order & Below)Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Yejj entry t fp sp e 24 a ret Below Hi
(Ye5p entry t fp sp(n2w 4)ret(proj1 M)eq_refl Fp Sp Order B)Fp).
Qed.
Lemma Ydm3 {F} : @Ych2 F(strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp & Fp & Sp & Order & Below)Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Yejj entry t fp sp e 88 a ret Below Hi
(Ycaq entry t fp sp(n2w 20) (n2w 4)ret(proj1 M)eq_refl eq_refl Fp Sp Order B)Fp).
Qed.
Definition count_reads:=YaJG no_reads(strlit "htab_count").
Lemma YdoG:count_reads(strlit "htab_count")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcMr {F} args:@Ych2 F(strlit "htab_count")args.
Proof.
intros s t vs p ls sh fp e a ret M A Hi V L B;rewrite(proj1 M)in L.
pose proof(Ya7O _ _(@YgZ F)_ YdoG _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yi)B)as Eq.
pose proof(f_equal snd Eq)as G;change(globals t=globals s)in G;split;[unfold scratch_below;rewrite G;exact A|exact(f_equal(fun d=>fst d a)Eq)].
Qed.
Lemma YfHY {F limit} k args tail : k<>strlit "e" -> @Ybyo F limit tail ->
@Ybyo F limit(Seq(Call(Some(Some(Local,k),None)) (strlit "htab_count")args)tail).
Proof.
intros Diff Safe s t fp e a ret M A E Room Band Run.
set(p:=Call(Some(Some(Local,k),None)) (strlit "htab_count")args:prog 64)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[ex|]u]eqn:Call.
{ injection Run as -> ->;exfalso;exact(YlT p eq_refl _ _ _ Call). }
assert(Eq:Yx u=Yx s).
{ unfold p in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[vs|]in Call;try discriminate Call;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L in Call;try discriminate Call.
destruct(clock s=?0)in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
destruct(evaluate(b,_))as[[res|]z]eqn:Body in Call;[destruct res|];try discriminate Call.
destruct(negb _)in Call;try discriminate Call;destruct(is_valid_value _ _ _ _)in Call;try discriminate Call;injection Call as <-.
rewrite(proj1 M)in L;exact(Ya7O _ _(@YgZ F)_ YdoG _ _ _ _ L _ _ _(proj1 M:code(set_locals ls(dec_clock s))=Yi)Body). }
pose proof(f_equal snd Eq)as G;change(globals u=globals s)in G.
assert(Au:scratch_below u fp e)by(unfold scratch_below;rewrite G;exact A).
pose proof(Ydih(strlit "e")k(strlit "htab_count")args ltac:(congruence)s e E)as Keep;unfold QZn.acts in Keep;fold p in Keep;rewrite Call in Keep.
destruct(Safe u t fp e a ret(YP _ _ _ _ Call M)Au Keep Room Band Run)as(At & Last).
split;[exact At|exact(eq_trans Last(f_equal(fun d=>fst d a)Eq))].
Qed.
Definition Yi2J {F}:=@Ybyo F 88.
Definition Yd1K {F}:=@Yd0e F 88.
Definition YehC {F}:=@Yec4 F 88.
Definition YhEj {F}:=@YfHY F 88.
Definition Ylwi {F}:=@YgVD F 88.

Theorem Yf0b {F}:@Yi2J F after_bitmap.
Proof.
apply(YehC(strlit "logs") (strlit "lst_new_scratch")_ _ ltac:(discriminate) (@YehI F)).
do 3(apply Yd1K;[split;vm_compute;congruence|]).
apply(YehC(strlit "del") (strlit "htab_new_scratch")_ _ ltac:(discriminate) (@Ydm3 F)).
do 3(apply Yd1K;[split;vm_compute;congruence|]).
apply(YehC(strlit "acc_n") (strlit "htab_count")_ _ ltac:(discriminate) (@YcMr F _)).
apply Yd1K;[split;vm_compute;congruence|].
apply YhEj;[discriminate|].
do 4(apply Yd1K;[split;vm_compute;congruence|]).
apply Ylwi.
Qed.

Definition Yhzo:=match after_bitmap with DecCall _ _ _ _(Seq _(Seq _(Seq _ p)))=>p|_=>panLang.Skip end.
Theorem Yhzp {F}:@Ybyo F 120 Yhzo.
Proof.
apply(Yec4(strlit "del") (strlit "htab_new_scratch")_ _ ltac:(discriminate) (@Ydm3 F)).
do 3(apply Yd0e;[split;vm_compute;congruence|]).
apply(Yec4(strlit "acc_n") (strlit "htab_count")_ _ ltac:(discriminate) (@YcMr F _)).
apply Yd0e;[split;vm_compute;congruence|].
apply YfHY;[discriminate|].
do 4(apply Yd0e;[split;vm_compute;congruence|]).
apply YgVD.
Qed.
End QRS.

Module Qkw.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QEU Qt1.
Import QbbD QO4.
Import QQ.
Definition child_arena {F} (s:state 64 F) (e:word 64):=exists fp sp,
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Lemma Ybg6 {F} p(s t:state 64 F)r : evaluate(p,s)=(r,t) -> mapped t -> mapped s.
Proof.
intros Run[C D];split;[rewrite <-(evaluate_code_invariant _ _ _ _ Run);exact C|
rewrite <-(proj1(evaluate_invariants _ _ _ _ Run));exact D].
Qed.
Theorem Yh4t {F} (s t:state 64 F)e msg sm fm gas bank ret :
code s=Yi -> Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
Ya s(strlit "stack_mark")sm -> Ya s(strlit "mem_mark")fm ->
aligned 3 e -> w2n e+280<=dimword 64 -> (w2n msg+176<=w2n e \/w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(YaHk,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty") /\Yj u e 64=panSem.Word gas /\ Yj u e 72=panSem.Word bank /\
Ya u(strlit "msg")msg /\ Ya u(strlit "e")e /\
(forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory u a=memory s a) /\
memory t=memory last /\ globals t=globals last /\ (mapped s -> mapped u) /\ (child_arena s e -> child_arena u e) /\ evaluate(YY0,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Sm Fm Align Bounds Sep Room G B E.
destruct(Yp5 _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn[extra.OPT_MMAP eval]in A;rewrite De in A;injection A as <-.
destruct(Y2T s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl C L Align ltac:(lia)Clear)as(Gz & Clean).
pose proof(evaluate_code_invariant _ _ _ _ Clear)as Cz.
change(code z=code s)in Cz.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change(Some[ValWord(n2w 1024)]=Some args)in A2;injection A2 as <-.
unfold lookup_code in L2;change(code(set_locals(locals s)z))with(code z)in L2;rewrite Cz,C,YyY in L2.
destruct(_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cv.
apply(Yya(n2w 1024)_ _ _)in Alloc;[|exact(eq_trans Cz C)|reflexivity].
destruct Alloc as(hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set(stack:=Ypx(n2w 1024)hi)in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(Keys:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\
Ya entry(strlit "mem_mark")fm /\ Ya entry(strlit "stack_mark")sm /\ Ya entry(strlit "stk")stack)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(YaVY 208(local_arg "stack_mark")_ _ _ e sm ret De0 Sm0 Stores)as(x & Lx & Gx & Ox & T1).
assert(Kx:Ya x(strlit "e")e /\ Ya x(strlit "stk")stack)by(unfold Ya;rewrite Lx;auto).
destruct Kx as[Ex Sx].
destruct(YaVY 8(local_arg "stk")_ _ _ e stack ret Ex Sx T1)as(y & Ly & Gy & Oy & T2).
assert(Ey:Ya y(strlit "e")e)by(unfold Ya;rewrite Ly;exact Ex).
destruct(YaVY 232(panLang.Const(n2w 32))_ _ _ e(n2w 32)ret Ey eq_refl T2)as(w & Lw & Gw & Ow & Tail).
assert(Keys:Ya w(strlit "e")e /\ Ya w(strlit "msg")msg /\ Ya w(strlit "mem_mark")fm)
by(unfold Ya;rewrite Lw,Ly,Lx;auto).
destruct Keys as(Ew & Sw & Fw).
assert(Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory w a=memory s a).
{ intros a Above;rewrite Ow,Oy,Ox;[|..];try solve[intro Eq;subst a;rewrite !Yq in Above by lia;lia].
change(memory v a=memory s a);rewrite Mem;apply Clean;exact Above. }
assert(Cw:code w=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Tail)as Last.
pose proof(evaluate_code_invariant _ _ _ _ Stores)as Earlier.
rewrite Last in Earlier;exact(eq_trans Earlier(eq_trans Cv(eq_trans Cz C))). }
assert(Offset:forall i,i<=48 -> (w2n(msg+n2w i)%w<w2n e \/w2n e+280<=w2n(msg+n2w i)%w))by(intros;rewrite Yq by lia;lia).
assert(Mw:mapped s -> mapped w)by(intro Map;apply(Ybg6 _ _ _ _ Tail);exact(YP _ _ _ _ E Map)).
destruct(YiPW w endstate e msg fm gas bank ret Cw Ew Sw Fw Bounds Sep Room)as(u & last & Gas & Bank & Msg & Frame & Out & -> & (q & sp & Gu & Spw & Order) & MapU & End);
[unfold Yj;rewrite Far by(apply Offset;lia);exact G|unfold Yj;rewrite Far by(apply Offset;lia);exact B|exact Tail|].
assert(Map:mapped s -> mapped u)by auto.
assert(Arena:child_arena s e -> child_arena u e).
{ intros(oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change(FLOOKUP(globals z) (strlit "scratch_ptr")=Some(ValWord hi))in Hi.
change(FLOOKUP(globals z) (strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize(Cap Ordered);change(w2n stack+1024<=w2n oldsp)in Cap.
assert(Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(Key:FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty")).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry)with(globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals z);rewrite Gz;reflexivity. }
exists u,last;repeat first[assumption|reflexivity|split].
intros a Above;rewrite Out,Far by exact Above;reflexivity.
Qed.







Lemma Ybg9 {F} (s t:state 64 F)name key pc ls sh ret :
FLOOKUP(code s)name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code(code s)name[]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
memory t=memory s.
Proof.
intros Fn L E;unfold lookup_code in L;rewrite Fn in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;try discriminate E;destruct(_<=?_)in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem YcQ6 {F} (s t:state 64 F)msg fp sp gas bank ret :
code s=Yi -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)child,FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty") /\ret=ValWord child /\ w2n fp<=w2n child /\ w2n child+280<=w2n sp /\
Ya u(strlit "e")child /\ Ya u(strlit "msg")msg /\
Yj u child 64=panSem.Word gas /\ Yj u child 72=panSem.Word bank /\
memory t=memory last /\ globals t=globals last /\ (mapped s -> mapped u) /\ child_arena u child /\ (forall a,(w2n a<w2n child \/w2n child+280<=w2n a) -> memory u a=memory s a) /\ evaluate(YY0,u)=(Some(panSem.Return ret),last).
Proof.
intros C Msg Fp Sp Order Sep Bound G B E.
assert(SM:FLOOKUP(code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(rewrite C;vm_compute;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;pose proof(Ybg9 s _ _ _ _ _ _ _ SM Look M)as Mu.
destruct(Yar1 _ _ _ _ _ _ _ _ _ SM Sp Look M)as(Gu & Cu & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code(code ?st)_ _=_=>set(mid:=st)in Look' end.
assert(FM:FLOOKUP(code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(change(code mid)with(code u);rewrite Cu,C;vm_compute;reflexivity).
pose proof(Ybg9 mid _ _ _ _ _ _ _ FM Look' M')as Mv.
assert(FpM:FLOOKUP(globals mid) (strlit "frame_mem_ptr")=Some(ValWord fp))by(change(globals mid)with(globals u);rewrite Gu;exact Fp).
destruct(Yar1 _ _ _ _ _ mid _ _ _ FM FpM Look' M')as(Gv & Cv & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail')as(vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change(code v=code u)in Cv.
unfold lookup_code in Look'';change(code(set_var _ _ _))with(code v)in Look'';rewrite Cv,Cu,C,YyY in Look''.
destruct(_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
apply(Yya(n2w 280)_ _ _)in Alloc;[|exact(eq_trans Cv(eq_trans Cu C))|reflexivity].
destruct Alloc as(p & low & S0 & F0 & Above & Room & -> & Mz & Gz).
change(globals v=globals u)in Gv.
cbn[set_var set_locals globals dec_clock set_clock]in S0,F0;rewrite Gv,Gu,Sp in S0;rewrite Gv,Gu,Fp in F0;injection S0 as <-;injection F0 as <-.
specialize(Room Order);set(e:=Ypx(n2w 280)sp)in *;change(w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:Ya entry(strlit "e")e /\ Ya entry(strlit "msg")msg /\ Ya entry(strlit "stack_mark")sp /\ Ya entry(strlit "mem_mark")fp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as(De & Sr & Stack & Mark).
assert(Al:aligned 3 e=true)by(unfold e,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
change(memory z=memory v)in Mz;change(memory v=memory u)in Mv.
assert(Memory:memory entry=memory s)by(change(memory z=memory s);rewrite Mz,Mv,Mu;reflexivity).
assert(Ret:ret=ValWord e)by(eapply(YWH _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
destruct(Yh4t entry last'' e msg sp fp gas bank ret(eq_trans Cz(eq_trans Cv(eq_trans Cu C)))De Sr Stack Mark Al ltac:(pose proof(w2n_lt sp);lia)ltac:(change(w2n fp<=w2n e)in Above;lia)Bound)
as(a & endstate & Key & Reg & Reserve & MsgA & Ea & Far & Mlast & Glast & Map & Arena & End);
[unfold Yj;rewrite Memory;exact G|unfold Yj;rewrite Memory;exact B|exact Rest|].
assert(A0:child_arena entry e).
{ exists fp,e;change(globals entry)with(globals z);rewrite Gz,!FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
specialize(Arena A0);assert(Ma:mapped s -> mapped a)by(intro Ms;apply Map;apply(Ybg6 _ _ _ _ Rest);exact(YP _ _ _ _ E Ms)).
assert(Empty:FLOOKUP(globals a)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty")).
{ rewrite Key;change(globals entry)with(globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _(dec_clock _)))with(globals v);rewrite Gv,Gu;reflexivity. }
exists a,endstate,e;repeat first[assumption|reflexivity|split].
intros addr H;rewrite Far,Memory by exact H;reflexivity.
Qed.
End Qkw.

Module Qcpr.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QRS QaF QY.
Lemma Ye5j {F} (s t:state 64 F)p rhs fp e:
scratch_below s fp e ->evaluate(Store p rhs,s)=(None,t) ->scratch_below t fp e.
Proof. intros A E;unfold scratch_below;rewrite(proj2(Ybi _ _ _ _ E));exact A. Qed.

Theorem Yf0J {F} (s t:state 64 F)fp e msg ret:
mapped s ->scratch_below s fp e ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return ret),t) ->
Yj t e 112=panSem.Word msg.
Proof.
intros M Arena E Msg Room Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Stores & ->).
destruct(@YehI F s u vs pc ls sh fp e e v M Arena ltac:(lia)V L B)as(Au & _).
lazymatch type of Stores with evaluate(_,?st)=_=>set(entry:=st)in Stores end.
assert(P:Ya entry(strlit "e")e /\Ya entry(strlit "msg")msg).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(YcM _ _ _ _ _ _ Stores)as(a & Logs & More).
destruct(YcM _ _ _ _ _ _ More)as(b & Flag & More').
destruct(YcM _ _ _ _ _ _ More')as(c & Ptr & Tail).
pose proof(proj1(Ybi _ _ _ _ Logs))as L1;pose proof(proj1(Ybi _ _ _ _ Flag))as L2.
assert(Eb:Ya b(strlit "e")e)by(unfold Ya;rewrite L2,L1;exact(proj1 P)).
assert(Mb:Ya b(strlit "msg")msg)by(unfold Ya;rewrite L2,L1;exact(proj2 P)).
destruct(YbE b c _(Var Local(strlit "msg"))_ msg(Ybc b _ _(n2w 112)Eb)Mb Ptr)as(_ & Cell & _).
assert(Ac:scratch_below c fp e)by(exact(Ye5j _ _ _ _ _ _(Ye5j _ _ _ _ _ _(Ye5j _ _ _ _ _ _(Au:scratch_below entry fp e)Logs)Flag)Ptr)).
assert(Mc:mapped c)by(exact(YP _ _ _ _ Ptr(YP _ _ _ _ Flag(YP _ _ _ _ Logs(YP _ _ _ _ B M:mapped entry))))).
assert(Ec:Ya c(strlit "e")e)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Ptr));exact Eb).
destruct(@Yhzp F c last fp e(e+n2w 112)%w ret Mc Ac Ec Room
ltac:(rewrite Yq by lia;lia)Tail)as(_ & Keep).
change(memory last(e+n2w 112)%w=panSem.Word msg);rewrite Keep;exact Cell.
Qed.
End Qcpr.

Module QbF.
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
Import QT QN QU Qat QaX Qmo QZI QNq QQ Qc7 Qag Qcv Qd3 QoF Qak Qap QaJ Qi3 QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QRS QaF QY.
Import Qid QbD QdQ.
Definition Ybd {F} (s:state 64 F):=exists w,FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w).
Definition word_locals {F} keys(s:state 64 F):=forall k,List.In k keys ->exists w,Ya s k w.
Definition YaBc {F} f args:=forall(s t:state 64 F)vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->Ybd s ->w2n e<=w2n a ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e /\Ybd t /\memory t a=memory s a /\exists w,v=ValWord w.
Lemma YfGw {F} (s t:state 64 F)fp sp e bytes a v:
w2n sp<=w2n e ->w2n e<=w2n a ->YcAH s t fp sp bytes v ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->Ybd s ->
scratch_below t fp e /\Ybd t /\memory t a=memory s a /\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp(w & Empty);destruct(Yejj _ _ _ _ _ _ _ _ Below Above Post Fp)as(Ar & Mem).
destruct Post as(base & low & R & _ & _ & _ & G & _).
split;[exact Ar|split;[exists w;rewrite G,FLOOKUP_UPDATE;exact Empty|split;[exact Mem|exists base;exact R]]].
Qed.
Lemma YeFS {F} : @YaBc F(strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp & Fp & Sp & Order & Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(YfGw entry t fp sp e 24 a ret Below Hi
(Ye5p entry t fp sp(n2w 4)ret(proj1 M)eq_refl Fp Sp Order B)Fp Empty).
Qed.
Lemma Yfdk {F} : @YaBc F(strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp & Fp & Sp & Order & Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(YfGw entry t fp sp e 88 a ret Below Hi
(Ycaq entry t fp sp(n2w 20) (n2w 4)ret(proj1 M)eq_refl eq_refl Fp Sp Order B)Fp Empty).
Qed.

Lemma YbEA {F} args:@YaBc F(strlit "htab_count")args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP Yi(strlit "htab_count")=Some([(strlit "t",One)],(Yh guestFn_htab_count,One)))by(vm_compute;reflexivity).
pose proof(Lookup)as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(Yuw _ _ _ _ Run)as R;destruct(YPI _ _ _ R)as([w] & ->).
rewrite evaluate_eqn in Run;cbn[Yh guestFn_htab_count body evaluate_body]in Run;cbv[Yh guestFn_htab_count body]in R;rewrite R in Run.
destruct(_<=?_)in Run;[injection Run as <-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition scalar_field keys(rhs:exp 64):Prop:=match rhs with
|panLang.Const _|panLang.Load One _=>True|Var Local k=>List.In k keys|Var Global k=>k=strlit "evm_empty"|_=>False end.
Lemma Ycah {F} keys(s:state 64 F)rhs v:
word_locals keys s ->Ybd s ->scalar_field keys rhs ->eval s rhs=Some v ->exists w,v=ValWord w.
Proof.
intros Keys(zero & G)Good R;destruct rhs;cbn[scalar_field]in Good;try contradiction.
- injection R as <-;eauto.
- destruct v0;[destruct(Keys _ Good)as(w & V);change(FLOOKUP(locals s)m=Some v)in R;rewrite V in R|subst;change(FLOOKUP(globals s)(strlit "evm_empty")=Some v)in R;rewrite G in R];injection R as <-;eauto.
- destruct s0;try contradiction;destruct(YPI _ _ _ R)as([w] & ->);exists w;reflexivity.
Qed.
Definition YbRz {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->w2n e+280<=w2n a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma Ydu3 {F} keys off rhs p: w2n off<280 ->scalar_field keys rhs ->@YbRz F keys p ->
@YbRz F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Store & Tail).
destruct(Yuk _ _ _ _ Store)as(v & V).
destruct(Ycah _ _ _ _ K Empty Field V)as(w & ->).
destruct(YbE _ _ _ _ _ _(Ybc s _ _ off Ptr)V Store)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Store)as(L & G).
rewrite(Next u t fp e a ret(YP _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybd;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;intro Eq;subst a;unfold word_add in Sep;rewrite w2n_n2w in Sep;pose proof(N.Div0.mod_le(w2n e+w2n off) (dimword 64));lia.
Qed.

Lemma YgVQ {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v :
k<>strlit "e" ->@YaBc F f args ->@YbRz F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybd s ->Ya s(strlit "e")e ->
word_locals keys s ->w2n e+280<=w2n a ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia)V L B)as(Au & Eu & Mem & w & ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in *.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YP _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma YecZ {F} keys k f args p:k<>strlit "e" ->@YaBc F f args ->
@YbRz F(k::keys)p ->@YbRz F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(YgVQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma YhEb {F} keys k f args p:k<>strlit "e" ->@YaBc F f args ->
@YbRz F(k::keys)p ->@YbRz F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in *.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(YlT c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as <-|discriminate A].
exact(YgVQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem YiQy {F}:@YbRz F[strlit "msg"]after_bitmap.
Proof.
apply(YecZ _(strlit "logs")_ _ _ ltac:(discriminate) (@YeFS F)).
do 3(apply Ydu3;[vm_compute;reflexivity|cbn;auto 10|]).
apply(YecZ _(strlit "del")_ _ _ ltac:(discriminate) (@Yfdk F)).
do 3(apply Ydu3;[vm_compute;reflexivity|cbn;auto 10|]).
apply(YecZ _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YbEA F _)).
apply Ydu3;[vm_compute;reflexivity|cbn;auto|].
apply(YhEb _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YbEA F _)).
do 4(apply Ydu3;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YLD in Run;subst;reflexivity.
Qed.
End QbF.

Module QXi.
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
Import QT QN QU QY QRS QZI Qmo QQ QZ Qap Qkw QEU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcpr.
Theorem YgaI {F} (s t:state 64 F)e msg fp sp len gas bank ret :
mapped s -> Ya s(strlit "e")e -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s e 64=panSem.Word gas -> Yj s e 72=panSem.Word bank ->
evaluate(YY0,s)=(Some(panSem.Return ret),t) ->
Yj t e 112=panSem.Word msg /\ ret=ValWord e /\ Yj t e 64=panSem.Word gas /\ Yj t e 72=panSem.Word bank /\ scratch_below t fp e.
Proof.
intros Map De Sr Fp Sp Ord Below Room Len Fit Reg Bank Run.
destruct(YiPM s t e msg fp sp len gas bank ret(proj1 Map)De Sr Fp Sp Ord Below Room Len Fit Reg Bank Run)
as(u & last & bm & G & B & Jd & Eu & Mu & Low & Size & Gu & MapU & Mt & Gt & Tail).
assert(Au:scratch_below u fp e).
{ exists bm;rewrite Gu,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Fp;lia. }
assert(Ret:ret=ValWord e)by(eapply(YWH(strlit "e")after_bitmap);[reflexivity|exact Eu|exact Tail]).
assert(Post:forall i,i<88 -> scratch_below last fp e /\ Yj t e i=Yj u e i).
{ intros i Off;unfold Yj;rewrite Mt;apply(Yf0b u last fp e _ ret(MapU Map)Au Eu Room);[rewrite Yq by lia;lia|exact Tail]. }
destruct(Post 64 ltac:(lia))as(Bounds & Reg').
destruct(Post 72 ltac:(lia))as(_ & Bank').
split;[unfold Yj;rewrite Mt;exact(Yf0J u last fp e msg ret(MapU Map)Au Eu Mu Room Tail)|].
rewrite Reg',Bank';repeat split;try assumption;unfold scratch_below in *;rewrite Gt;exact Bounds.
Qed.



Theorem Yf0k {F} (s t:state 64 F)msg fp sp len gas bank ret :
mapped s -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ w2n child+280<=w2n sp /\Yj t child 112=panSem.Word msg /\
Yj t child 64=panSem.Word gas /\ Yj t child 72=panSem.Word bank /\ child_arena t child.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len Fit G B E.
destruct(YcQ6 s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)
as(u & last & e & _ & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:Yj u msg 120=panSem.Word len).
{ unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len. }
destruct(YgaI u last e msg lo hi len gas bank ret(MapU Map)Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)as(Pointer & Ret & Paid & Reserve & hi' & Lo & Hi & Bounds).
exists e;split;[exact R|split;[exact Gap|split;[unfold Yj;rewrite Mt;exact Pointer|]]].
split;[unfold Yj;rewrite Mt;exact Paid|split;[unfold Yj;rewrite Mt;exact Reserve|exists lo,hi';rewrite Gt;tauto]].
Qed.





Import QbF.
Theorem Yf0l {F} (s t:state 64 F)msg fp sp len gas bank ret:
mapped s ->Ybd s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros Map Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
destruct(YcQ6 s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)
as(u & last & e & Key & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:Yj u msg 120=panSem.Word len)by(unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len).
destruct(Yf0a u last e msg lo hi len gas bank ret(proj1(MapU Map))Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)
as(v & endstate & bm & Far' & _ & _ & _ & Ev & Mv & Base & Size & Globals & MapV & Mt' & _ & Tail).
assert(Ar:scratch_below v lo e)by(exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:Ybd v)by(unfold Ybd;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals[strlit "msg"]v)by(intros k[<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(YiQy v endstate lo e a ret(MapV(MapU Map))Ar EmptyV Ev K ltac:(lia)Tail),Far',Far by lia;reflexivity.
Qed.
Theorem YiP4 {F} (s t:state 64 F)msg fp sp len gas bank ret:
mapped s ->Ybd s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Empty S Fp Sp O Sep Room L Fit G B E;exact(Yf0l _ _ _ _ _ _ _ _ _ M Empty S Fp Sp O(or_intror Sep)Room L Fit G B E).
Qed.
End QXi.

Module QgB.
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

Import QcW QXi Qkw QQ Qmo QO4 QEU.
Theorem YcUA {F} (s t:state 64 F)rec parent previous child kind msg ret :
Ya s(strlit "rec")rec -> Ya s(strlit "parent")parent ->
FLOOKUP(globals s) (strlit "cur_cont")=Some(ValWord previous) ->
Ya s(strlit "child")child -> Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(Ybgd,s)=(Some(panSem.Return ret),t) ->
ret=ValWord child /\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ Yiq t rec parent previous kind msg /\
(forall a,(forall off,List.In off[0;8;16;40] -> a<>(rec+n2w off)%w) -> memory t a=memory s a).
Proof.
intros Rec P Prev Child K M E.
destruct(Ybjw 0(Var Local(strlit "parent"))_ s t ret rec parent Rec P E)
as(u & L0 & G0 & W0 & O0 & E1).
assert(Ru:Ya u(strlit "rec")rec)by(unfold Ya;rewrite L0;exact Rec).
assert(PrevU:eval u(Var Global(strlit "cur_cont"))=Some(ValWord previous))by
(change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord previous));rewrite G0;exact Prev).
destruct(Ybjw 8 _ _ u t ret rec previous Ru PrevU E1)as(v & L1 & G1 & W1 & O1 & E2).
assert(Rv:Ya v(strlit "rec")rec)by(unfold Ya;rewrite L1;exact Ru).
assert(Kv:eval v(Var Local(strlit "kind"))=Some(ValWord kind))by
(unfold Ya in K;cbn[eval];rewrite L1,L0;exact K).
destruct(Ybjw 16 _ _ v t ret rec kind Rv Kv E2)as(z & L2 & G2 & W2 & O2 & E3).
assert(Rz:Ya z(strlit "rec")rec)by(unfold Ya;rewrite L2;exact Rv).
assert(Mz:eval z(Var Local(strlit "msg"))=Some(ValWord msg))by
(cbn[eval];rewrite L2,L1,L0;exact M).
destruct(Ybjw 40 _ _ z t ret rec msg Rz Mz E3)as(a & L3 & G3 & W3 & O3 & E4).
assert(Ca:Ya a(strlit "child")child)by(unfold Ya;rewrite L3,L2,L1,L0;exact Child).
assert(Ra:Ya a(strlit "rec")rec)by(unfold Ya;rewrite L3;exact Rz).
apply(YbkU _ _ _ _ _ _ _ Ca)in E4;apply(YbkU _ _ _(set_global(strlit "ev") (ValWord child)a)_ _ _ Ra)in E4.
rewrite evaluate_eqn in E4;cbn[evaluate_body eval set_global set_globals locals]in E4;rewrite Ca in E4.
destruct(_<=?_)in E4;[injection E4 as <- <-|discriminate E4].
split;[reflexivity|];cbn[empty_locals set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|]].
split;[|intros addr D;change(memory a addr=memory s addr);rewrite O3,O2,O1,O0 by(apply D;cbn;auto);reflexivity].
change(Yiq a rec parent previous kind msg);unfold Yiq,Yj in *.
rewrite <-(proj1 WORD_ADD_0 rec)at 1.
split;[rewrite O3,O2,O1 by frame_offsets;exact W0|].
split;[rewrite O3,O2 by frame_offsets;exact W1|split;[rewrite O3 by frame_offsets;exact W2|exact W3]].
Qed.

Import Qdr.
Theorem YcRe {F} (s t:state 64 F)child parent kind msg ret :
code s=Yi -> child_arena s child -> YpE s ->
Ya s(strlit "parent")parent -> Ya s(strlit "child")child ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
evaluate(YaBd,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child) /\
(forall a,w2n child<=w2n a -> memory t a=memory s a).
Proof.
intros C(fp & sp & Fp & Sp & Order & Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yya(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as <-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as <-.
specialize(Room Order);set(rec:=Ypx(n2w 104)sp)in *.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as <-.
destruct(Y2T v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev & Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(YcUA entry z rec parent prev child kind msg ret)as(_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(right;lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.

Import QbF.
Theorem YRU {F} (s t:state 64 F)parent kind msg fp sp len gas bank ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,(Ybd s ->forall a,w2n sp<=w2n a ->memory t a=memory s a) /\ ret=ValWord child /\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\
w2n child+280<=w2n sp /\Yj t child 112=panSem.Word msg /\ Yj t child 64=panSem.Word gas /\ Yj t child 72=panSem.Word bank /\
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child).
Proof.
intros Map Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank E.
destruct(Yarc s t parent kind msg ret Ev Cont K Msg E)as(active & rec & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yf0k entry u msg fp sp len gas bank val Map eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New)as(child & -> & Gap & Ptr & Reg & Reserve & Arena).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YWH _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply(YcRe v z child parent kind msg ret Cv Arena(Yai4 _ _ _ _(Cont:YpE entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as(Position & Keep).
assert(Far:Ybd s ->forall a,w2n sp<=w2n a ->memory z a=memory s a).
{ intros Empty a Above;rewrite Keep by lia;exact(Yf0l entry u msg fp sp len gas bank(ValWord child)Map Empty eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New a Above). }
exists child;split;[exact Far|];split;[exact Result|split;[exact Global|split;[exact Gap|]]].
split;[change(memory z(child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Ptr|rewrite Yq by(pose proof(w2n_lt sp);lia);lia]|].
split;[|split;[|exact Position]];[change(memory z(child+n2w 64)%w=panSem.Word gas)|change(memory z(child+n2w 72)%w=panSem.Word bank)];rewrite !Keep;try(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);auto.
Qed.
Theorem Ycnq {F} (s t:state 64 F)parent kind msg fp sp len gas bank ret :
mapped s -> FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) -> YpE s ->
Ya s(strlit "kind")kind -> Ya s(strlit "msg")msg ->
FLOOKUP(globals s)Yzw=Some(ValWord fp) -> FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n msg -> w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas -> Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,(Ybd s ->forall a,w2n sp<=w2n a ->memory t a=memory s a) /\ ret=ValWord child /\ FLOOKUP(globals t) (strlit "ev")=Some(ValWord child) /\
w2n child+280<=w2n sp /\Yj t child 112=panSem.Word msg /\ Yj t child 64=panSem.Word gas /\ Yj t child 72=panSem.Word bank /\
(exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child).
Proof. intros M Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank Run.
exact(YRU _ _ _ _ _ _ _ _ _ _ _ M Ev Cont K Msg Fp Sp Order(or_intror Sep)Room Len Fit Gas Bank Run).
Qed.
End QgB.

Module Qs4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qa2 QcW QgB QY QZ QT QU QhP Qaw Qmo QbF Qap QQ.
Open Scope N_scope.

Inductive saved_gas {F} (s:state 64 F) (lower:N):word 64->N->Prop:=
| saved_root rec:lower<=w2n rec ->w2n rec+104<=dimword 64 ->
Yj s rec 16=panSem.Word(n2w 0) ->saved_gas s lower rec 0
| saved_parent rec parent prev kind msg pr pb ancestors:
lower<=w2n rec ->w2n rec+104<=dimword 64 ->lower<=w2n parent ->w2n parent+280<=dimword 64 ->
kind<>n2w 0 ->Yiq s rec parent prev kind msg ->
Yj s parent 64=panSem.Word pr ->Yj s parent 72=panSem.Word pb ->
saved_gas s lower prev ancestors ->saved_gas s lower rec(w2n pr+w2n pb+ancestors).
Definition YgjS {F} (s:state 64 F)total:=exists ev rec reg bank ancestors,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
Yj s ev 64=panSem.Word reg /\Yj s ev 72=panSem.Word bank /\
saved_gas s 0 rec ancestors /\total=w2n reg+w2n bank+ancestors.
End Qs4.

Module Qgg.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Definition YHX:list(N*mlstring):=[
(24,strlit "snapshot");(96,strlit "csnap");(48,strlit "child_mark");(56,strlit "child_mem_mark");
(64,strlit "new_account_charged");(72,strlit "out_start");(80,strlit "out_size");(88,strlit "contract_address")].
Definition YVf:prog 64:=Seq(Call(Some(None,None)) (strlit "frame_start") [])
(panLang.Return(panLang.Const(n2w 0))).
Fixpoint fill_resume(fields:list(N*mlstring)) :prog 64:=match fields with
| []=>YVf
| (off,key)::rest=>Seq(Store(Yfl(strlit "cur_cont")off) (Var Local key)) (fill_resume rest)
end.












Definition YbjY:=DecCall(strlit "snapshot")One(strlit "state_snapshot") [] (fill_resume YHX).
Definition Ymh:prog 64:=Seq panLang.Skip(Seq panLang.Skip YbjY).
Definition Yfw:=List.map strlit["child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Definition YiE {F} (s:state 64 F)keys:=forall k,List.In k keys -> exists w,Ya s k w.




Import QbF.
End Qgg.

Module QbME.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import QgB Qmo.

Import Qgg Qag QbF QQ.
Fixpoint saved_key(fields:list(N*mlstring)) (slot:N):option mlstring:=
match fields with[]=>None | (offset,key)::rest=>
match saved_key rest slot with Some k=>Some k|None=>if offset=?slot then Some key else None end end.

Definition YdbE {F} (fields:list(N*mlstring)) (s entry:state 64 F)rec:=
forall slot,slot<104 -> match saved_key fields slot with
| Some key=>forall w,Ya s key w ->Yj entry rec slot=panSem.Word w
| None=>Yj entry rec slot=Yj s rec slot end.











Import Qa2.
End QbME.

Module QvX.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem.
Import Ast.
Import Qbw QbU QJ QN QT QY QcW QbME Qag.
Open Scope N_scope.

Definition YkBG(flag:word 64):N:=if bool_decide(flag=n2w 0)then 0 else 183600.

Inductive pending_refunds {F} (s:state 64 F) (root:word 64):word 64->list(word 64*word 64)->Prop:=
| refunds_root :Yj s root 16=panSem.Word(n2w 0) ->pending_refunds s root root[]
| refunds_child rec prev kind flag tail:
kind<>n2w 0 ->Yj s rec 16=panSem.Word kind ->Yj s rec 8=panSem.Word prev ->
Yj s rec 64=panSem.Word flag ->pending_refunds s root prev tail ->
pending_refunds s root rec((rec,flag)::tail).

Definition YkBH(stack:list(word 64*word 64)):=fold_right(fun p n=>YkBG(snd p)+n)0 stack.
End QvX.

Module Qm5.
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
Import Qow QcZ.
Definition completed(r:option(result 64)):=r=None \/ exists v,r=Some(panSem.Return v).


Lemma YaHL {F} (g:exp 64)yes no(s t:state 64 F)r :
eval s g=Some(ValWord(n2w 0)) -> evaluate(If g yes no,s)=(r,t) -> evaluate(no,s)=(r,t).
Proof. intros G E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;exact E. Qed.

Definition Yc0:prog 64:=Call(Some(None,None)) (strlit "incorporate_child_on_success") [Var Local(strlit "child")].
Definition YaLl {F} (s:state 64 F)child :=
set_locals(FEMPTY |+ (strlit "child",ValWord child)) (dec_clock s).
End Qm5.

Module QbIL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import Qaf ProtectedGlobal Qbtc QbU QN QT Qkp QpY QJ Qa8 Qak QU.
Open Scope N_scope.



Section Preserve.
Context {F:Type} (root:prog 64) (start:state 64 F) (addr:word 64).




Hypothesis Code:code start=Yi.
Hypothesis Layout:YeI root start addr.



Definition YjUx(p:prog 64):=match p with
| panLang.Skip|Assign Local _ _|Store _ _|StoreByte _ _|Primitive _ _ _|Raise _ _|panLang.Return _|panLang.Break|panLang.Continue=>true
| Assign Global k _=>bool_decide(k<>strlit "ev")
| _=>false end.



Fixpoint observation_check(allow:mlstring->bool) (p:prog 64):bool:=
match p with
| Seq a b|If _ a b=>observation_check allow a && observation_check allow b
| Dec _ _ _ b|While _ b=>observation_check allow b
| DecCall _ _ f _ b=>allow f && observation_check allow b
| Call(Some(Some(Global,_),_))_ _=>false
| Call(Some(_,Some(_,(_,b))))f _=>allow f && observation_check allow b
| Call _ f _=>allow f
| _=>YjUx p end.
Local Opaque evaluate Yi.





End Preserve.
Local Opaque evaluate Yi.

Fixpoint helper_routine(depth:nat) (f:mlstring):bool:=
if bool_decide(f=strlit "trap_with")then true else match depth with O=>false|S d=>
match FLOOKUP Yi f with Some(_,(p,_))=>observation_check(helper_routine d)p|None=>false end end.







Definition access_helpers:=List.map strlit["warm_address";"ext_code_of";"calculate_delegation_cost"].



Definition Yi3R {F} root(start:state 64 F):=forall f(vs:list(panSem.v 64))p ls rt entry ev,
List.In f access_helpers ->lookup_code Yi f vs=Some(p,(ls,rt)) ->reached root start p entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord ev) ->YeI p entry(ev+n2w 64)%w.





Import QahO QajO.
End QbIL.

Module QuS.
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
Import Qow QcZ.
Import Qm5 QbIL QbU QJ.

Definition YiF := match YdO with Seq _ q=>q|_=>panLang.Skip end.
Definition YrJ := match YdO with Seq(If _ _(Seq _ q))_=>q|_=>panLang.Skip end.
Definition YtA := match YdO with Seq(If _ _(Seq(If _ _(Seq _ q))_))_=>q|_=>panLang.Skip end.
End QuS.

Module QbV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qak QN QT QJ Qaf ProtectedGlobal QbU Qgk QuS Qa2 Qbw.
Open Scope N_scope.

Local Opaque evaluate Yi.
Definition frame_offset(e:exp 64):option(word 64):=match e with
| Op Add[Var Global k;Const n]=>if bool_decide(k=strlit "ev")then Some n else None
| _=>None end.
Definition scalar_store(e:exp 64):bool:=match e with Const _|Op _ _=>true|_=>false end.
Definition YuS offsets a e:=
match frame_offset a with Some w=>existsb(fun i=>bool_decide(w=n2w i))offsets && scalar_store e|None=>false end.
Fixpoint frame_writes(allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with
| Store a e=>YuS offsets a e
| Seq a b|If _ a b=>frame_writes allow offsets a && frame_writes allow offsets b
| Dec _ _ _ b=>frame_writes allow offsets b
| Call(Some(None,None))f _=>allow f
| Assign Global k _=>bool_decide(k<>strlit "ev")
| Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma YfkI allow offsets p:frame_writes allow offsets p=true ->
globals_check(strlit "ev")allow p=true.
Proof.
induction p;cbn[frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try(apply IHp,Q).
- rewrite Bool.andb_true_iff in *;destruct Q as[A B];auto.
- rewrite Bool.andb_true_iff in *;destruct Q as[A B];auto.
Qed.

Lemma Yzq {F} offsets a e(s:state 64 F)ev dst v:
YuS offsets a e=true ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s a=Some(ValWord dst) ->eval s e=Some v ->
exists i w,List.In i offsets /\dst=(ev+n2w i)%w /\v=ValWord w.
Proof.
unfold YuS;destruct(frame_offset a)as[off|]eqn:Addr;[|discriminate].
intros Q G A V;apply Bool.andb_true_iff in Q as[Offset Sc];apply existsb_exists in Offset as(i & In & Same).
apply bool_decide_spec in Same;subst off;exists i.
assert(Shape:a=Yfl(strlit "ev")i).
{ unfold frame_offset in Addr.
repeat first[discriminate Addr|match type of Addr with context[if bool_decide ?P then _ else _] =>
destruct(bool_decide P)eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr]end|
match type of Addr with context[match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;reflexivity. }
rewrite Shape,(Ydy _ _ _ _ G)in A;injection A as <-.
destruct e;cbn[scalar_store]in Sc;try discriminate Sc.
- cbn[eval]in V;injection V as <-;eauto.
- destruct(Yxb _ _ _ _ V)as(w & ->);eauto.
Qed.

Definition Ye8R allow offsets:=forall f(vs:list(panSem.v 64))b ls rt,
allow f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->frame_writes allow offsets b=true.
Lemma YgLH {F} root(start:state 64 F)ev allow offsets:
code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env(strlit "ev")F allow ->Ye8R allow offsets ->frame_writes allow offsets root=true ->
forall p s,reached root start p s ->
frame_writes allow offsets p=true /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as[P Ev]].
pose proof(YN _ _ Code _ _ Path)as C.
destruct H;cbn[frame_writes]in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as[A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _(YfkI _ _ _ A)_ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as[[[dst|] [h|]]|];try discriminate P.
destruct H as(vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- destruct dst;discriminate P.
Qed.

Theorem YAI {F} root(start:state 64 F)ev allow offsets addr:
code start=Yi ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env(strlit "ev")F allow ->Ye8R allow offsets ->frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->YeI root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(YgLH _ _ _ _ _ C Ev G Calls Check _ _ R)as[Ok Es].
destruct(Yzq _ _ _ _ _ _ _ Ok Es A V)as(i & w & H & -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(YgLH _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.

Definition YdRk:=List.map strlit["scratch_release";"frame_mem_release";"pc_add"].
Definition Ydv(names:list mlstring) (key:mlstring):=existsb(fun x=>bool_decide(x=key))names.
Definition YcBP allow offsets key:=match FLOOKUP Yi key with
|Some(_,(body,_))=>frame_writes allow offsets body |None=>false end.
Example Y8O:
forallb(YcBP(Ydv YdRk) [0])YdRk=true /\
forallb(preserves_key(strlit "ev")4)YdRk=true /\
frame_writes(Ydv YdRk) [0]YiF=true.
Proof. vm_compute;auto. Qed.
Lemma Ymf names f:Ydv names f=true ->List.In f names.
Proof. intro Q;apply existsb_exists in Q as(x & H & Eq);apply bool_decide_spec in Eq;subst;exact H. Qed.
Lemma YvH names offsets:
forallb(YcBP(Ydv names)offsets)names=true ->
Ye8R(Ydv names)offsets.
Proof.
intros Q f vs b ls rt H L;apply Ymf in H;apply forallb_forall with(x:=f)in Q;[|exact H].
unfold YcBP in Q;destruct(FLOOKUP Yi f)as[[args[p sh]]|]eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact Q|discriminate L].
Qed.
Lemma Yyb {F} names depth:
forallb(preserves_key(strlit "ev")depth)names=true ->@global_env(strlit "ev")F(Ydv names).
Proof.
intros Q f H;apply Ymf in H;apply forallb_forall with(x:=f)in Q;[|exact H].
exact(Ybw _ _ _ Q).
Qed.



Import Qrd Qbp QU QvX QY Qay QaH.
Definition YdCa:list N:=[0;64;184].
Definition Yb1Z:=List.map strlit["charge_gas";"pc_add"].
Example jump_slot_certificate:
forallb(YcBP(Ydv Yb1Z)YdCa)Yb1Z=true /\
forallb(preserves_key(strlit "ev")4)Yb1Z=true /\
frame_writes(Ydv Yb1Z)YdCa(Yh guestFn_op_jumpdest)=true /\
forallb(preserves_key(strlit "cur_cont")4)Yb1Z=true /\
globals_check(strlit "cur_cont") (Ydv Yb1Z) (Yh guestFn_op_jumpdest)=true.
Proof. vm_compute;auto. Qed.

Theorem YgeE {F} (s t:state 64 F)ev before rv k:
code s=Yi ->Ya s(strlit "op") (n2w 91) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(Ya7(strlit "ev")64)=Some(ValWord before) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work YI dispatcher s=Some k ->
exists after,Yj t ev 64=panSem.Word after /\w2n after+1=w2n before /\k<=217 /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\
(forall addr,(forall i,List.In i YdCa ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
Proof.
intros C Op Ev Balance Run Work.
destruct(Yixe _ _ _ _ _ _ C Op Ev Balance Run Work)as(after & New & Used & Cap).
destruct(YkK _ _ _ YeC7 s Op)as(_ & Path & _).
rewrite Path in Run;destruct(Yakn _ _ _ _ _ C YeC6 Run)as(out & z & Body & Mem & Gl).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct jump_slot_certificate as(Calls & G & Check & Keys & Cont).
pose proof(@Yyb F _ _ G)as Env.
assert(Gc:@global_env(strlit "cur_cont")F(Ydv Yb1Z)).
{ intros f H;apply Ymf in H;apply forallb_forall with(x:=f)in Keys;[|exact H].
exact(Ybw _ _ _ Keys). }
exists after;split;[exact New|split;[exact Used|split;[lia|]]];rewrite Gl;split.
- rewrite(globals_check_sound _ _ Env _(YfkI _ _ _ Check)en z _ C Body);exact Ev.
- split;[exact(globals_check_sound _ _ Gc _ Cont en z _ C Body)|intros addr Sep;rewrite Mem].
assert(L:=YAI(Yh guestFn_op_jumpdest)en ev _ _ addr C Ev Env(YvH _ _ Calls)Check Sep).
exact(YgH(Yh guestFn_op_jumpdest)en addr C L(_,_) (reached_root _ _)eq_refl _ _ Body).
Qed.
End QbV.
