From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0004 ProofBatch0005 ProofBatch0002 ProofBatch0001 ProofBatch0006 ProofBatch0009 ProofBatch0012 ProofBatch0027 ProofBatch0024 ProofBatch0007 ProofBatch0010 ProofBatch0011 ProofBatch0021 ProofBatch0020 ProofBatch0013 ProofBatch0018 ProofBatch0014 ProofBatch0025 ProofBatch0022.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
Module Qa7O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import Qf0 QgX.
Import lemmas.
Import Qnm QJ.
Definition Yb8p:=match YoJ with Dec _ _ _(Seq p _) =>p|_=>panLang.Skip end.
Definition Yb8q:prog 64:=Assign Local YbB(panLang.Load One(increment YbB(n2w 0))).
Definition Yb8r:=panLang.Load One(increment YbB(n2w 8)).
Lemma Yb8s:YoJ=Dec(strlit "fnode")One Yb8r(Seq Yb8p Yb8q).
Proof. reflexivity. Qed.
End Qa7O.
Module QLZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU Qax QtU Qa12.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q53.
Import Ast.
Import Parameters.
Import QbC QaZ Qf0 QgX.
Import lemmas.
Import QaN QJ QbC Qlv Qa7 QCI.
Definition Yb8t key:=match allocation_tail key YiF with|Some p=>p|None=>panLang.Skip end.
Fixpoint init_fields {F} (orig:state 64 F)q(ws:YaAP) (p:prog 64) :=match ws,p with| [],_=>True| (i,w)::rest,Seq(panLang.Store a e)tail=> (forall u:state 64 F,locals u=locals orig ->eval u a=Some(ValWord(q+n2w i)%w) /\ eval u e=Some(ValWord w)) /\ init_fields orig q rest tail|_,_=>False end.
Lemma Yb8u {F} (orig:state 64 F)q ws p(s t:state 64 F):init_fields orig q ws p ->locals s=locals orig ->evaluate(p,s)=(None,t) ->exists u,locals u=locals orig/\ globals u=globals s/\ (forall a,memory u a=written_value q ws a(memory s a)) /\ evaluate(after_stores(List.length ws)p,u)=(None,t).
Proof.
revert p s;induction ws as[|[i w]rest IH];intros p s Check L E.
- exists s;auto.
- destruct p;try contradiction;destruct p1;try contradiction;destruct Check as[H More].
destruct(H s L)as[A V].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Store _ _))in E.
cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord flatten mem_stores]in E;unfold mem_store in E.
destruct(classical_dec _)in E;[|discriminate].
lazymatch type of E with evaluate(_,?st)=_=>destruct(IH p2 st More L E)as(u&Lu&Gu&Other&Tail)end.
exists u;split;[exact Lu|split;[exact Gu|split;[|exact Tail]]].
intro a;rewrite Other;cbn[written_value set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _), (decide _);congruence.
Qed.
Definition Yb8v parent node seg len:YaAP:= [(0,parent);(8,node);(16,n2w 2);(24,seg);(32,len)].
Definition Yb8w parent node idx:YaAP:= [(0,parent);(8,node);(16,n2w 3);(32,idx)].
Lemma Yb8x {F} (s:state 64 F)q parent node seg len:Ya s(strlit "fr")q ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->init_fields s q(Yb8v parent node seg len) (Yb8t(strlit "fr")).
Proof.
unfold Ya,YbB;intros Q T N S Len.
let prog:=eval hnf in(Yb8t(strlit "fr"))in change(init_fields s q(Yb8v parent node seg len)prog).
cbn[init_fields Yb8v];repeat(split;[trace_field|]);exact I.
Qed.
Lemma Yb8y {F} (s:state 64 F)q parent node idx:Ya s(strlit "fr2")q ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->init_fields s q(Yb8w parent node idx) (Yb8t(strlit "fr2")).
Proof.
unfold Ya,YbB;intros Q T N I0.
let prog:=eval hnf in(Yb8t(strlit "fr2"))in change(init_fields s q(Yb8w parent node idx)prog).
cbn[init_fields Yb8w];repeat(split;[trace_field|]);exact I.
Qed.
Fixpoint assignments_only(p:prog 64) :=match p with|Assign Local _ _=>true|Seq a b=>assignments_only a&&assignments_only b|_=>false end.
Lemma Yb8z {F} p:assignments_only p=true ->forall(s t:state 64 F),evaluate(p,s)=(None,t) ->memory t=memory s/\ globals t=globals s.
Proof.
induction p;cbn[assignments_only];intros Ok st t E;try discriminate.
- destruct v;try discriminate;destruct(Yc5 _ _ _ _ E)as(? &_& ->);split;reflexivity.
- apply Bool.andb_true_iff in Ok as[A B];destruct(Ya5 _ _ _ _ E)as(u&One&Two);destruct(IHp2 B _ _ Two)as[Mt Gt];rewrite Mt,Gt;exact(IHp1 A _ _ One).
Qed.
Definition Yb90 {F} (s t:state 64 F)q parent ws:=globals t=globals s/\ Ya t YbB q/\ memory t q=panSem.Word parent/\ (forall a,memory t a=written_value q ws a(memory s a)).
Lemma Yb91 {F} key ws prog tail(s t:state 64 F)q parent:init_fields s q ws prog ->Ya s key q ->after_stores(List.length ws)prog=Seq(Assign Local YbB(Var Local key))tail ->assignments_only tail=true ->QaN.framed YbB tail=true ->List.Forall(fun x:N*word 64=>fst x<dimword 64)ws -> (forall old,offset_value ws 0 old=panSem.Word parent) ->evaluate(prog,s)=(None,t) ->Yb90 s t q parent ws.
Proof.
intros Trace Q Code Assign Frame Fits Zero Run.
destruct(Yb8u s q ws prog s t Trace eq_refl Run)as(u&Loc&G&Mem&Tail).
rewrite Code in Tail;destruct(Ya5 _ _ _ _ Tail)as(mid&Top&End).
destruct(Yc5 _ _ _ _ Top)as(v&Read& ->).
cbn[eval]in Read;rewrite Loc,Q in Read;injection Read as<-.
destruct(Yb8z tail Assign _ _ End)as[Mt Gt].
split;[exact(eq_trans Gt G)|].
split;[unfold Ya;rewrite(Ybg YbB tail Frame _ _ _ End I);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(memory t=memory u)in Mt;rewrite Mt;split;[|exact Mem].
replace q with(q+n2w 0)%w at 1 by apply(proj1 WORD_ADD_0).
rewrite Mem,YXF;[apply Zero|vm_compute;reflexivity|exact Fits].
Qed.
Theorem Yb92 {F} (s t:state 64 F)q parent node seg len:Ya s(strlit "fr")q ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->evaluate(Yb8t(strlit "fr"),s)=(None,t) ->Yb90 s t q parent(Yb8v parent node seg len).
Proof.
intros Q T N S L;eapply(Yb91 _ _ _ _ s t q parent(Yb8x s q parent node seg len Q T N S L)Q eq_refl);try reflexivity;repeat constructor.
Qed.
Theorem Yb93 {F} (s t:state 64 F)q parent node idx:Ya s(strlit "fr2")q ->Ya s YbB parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->evaluate(Yb8t(strlit "fr2"),s)=(None,t) ->Yb90 s t q parent(Yb8w parent node idx).
Proof.
intros Q T N I0;eapply(Yb91 _ _ _ _ s t q parent(Yb8y s q parent node idx Q T N I0)Q eq_refl);try reflexivity;repeat constructor.
Qed.
End QLZ.
Module QgS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QLZ Qa7O QgX QU QkU Qa7 Qaa QaC QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YAV(frames:list(word 64)) :=match frames with q::_=>q|[]=>n2w 0 end.
Fixpoint deletion_stack(m:word 64->word_lab 64)low frames:Prop:=match frames with| []=>True|q::rest=>low<=w2n q/\ q<>n2w 0/\ m q=panSem.Word(YAV rest) /\ deletion_stack m(w2n q+40)rest end.
Lemma Yb94 m m' frames low:deletion_stack m low frames -> (forall a,low<=w2n a ->m' a=m a) ->deletion_stack m' low frames.
Proof.
revert low;induction frames as[|q tail IH];intros low Stack Same;[exact I|].
destruct Stack as(L&NZ&Cell&Rest);cbn[deletion_stack];rewrite Same by exact L.
repeat split;try assumption;apply(IH _ Rest);intros;apply Same;lia.
Qed.
Lemma Yb95 ws(q sp a:word 64)old:List.Forall(fun iw:N*word 64=>fst iw<40)ws ->w2n q+40<=w2n sp ->w2n sp<=w2n a ->written_value q ws a old=old.
Proof.
intros H Room High;revert old;induction H as[|[i w]tail Fits Rest IH];intro old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[Eq|Ne];[|reflexivity].
subst a;cbn[fst]in Fits;rewrite Yq in High by(pose proof(w2n_lt sp);lia);lia.
Qed.
Definition Yb96(ext:bool) :=if ext then strlit "fr" else strlit "fr2".
Definition YuC ext:=DecCall(Yb96 ext)One(strlit "scratch_alloc") [panLang.Const(n2w 40)] (Yb8t(Yb96 ext)).
Definition push_locals {F} (s:state 64 F) (ext:bool) := (exists node,Ya s(strlit "node")node) /\ if ext then(exists seg len,Ya s(strlit "seg")seg/\ Ya s(strlit "sl")len)else exists idx,Ya s(strlit "idx")idx.
Lemma Yb97 {F} ext(s t:state 64 F)q parent:Ya s(Yb96 ext)q ->Ya s YbB parent ->push_locals s ext ->evaluate(Yb8t(Yb96 ext),s)=(None,t) ->exists ws,Yb90 s t q parent ws/\ List.Forall(fun iw:N*word 64=>fst iw<40)ws.
Proof.
intros Q T[[node N]Fields]Run;destruct ext.
- destruct Fields as(seg&len&S&L);eexists;split;[exact(Yb92 s t q parent node seg len Q T N S L Run)|repeat constructor].
- destruct Fields as(idx&I0);eexists;split;[exact(Yb93 s t q parent node idx Q T N I0 Run)|repeat constructor].
Qed.
Theorem Yb98 {F} ext(s t:state 64 F)sp fp frames:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s YbB(YAV frames) ->deletion_stack(memory s) (w2n sp)frames ->push_locals s ext ->evaluate(YuC ext,s)=(None,t) ->exists q,Ya t YbB q/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\ w2n fp<=w2n q/\ w2n q+40<=w2n sp/\ deletion_stack(memory t) (w2n q) (q::frames) /\ (forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros C Sp Fp Range Top Stack Fields E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YAx in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YzG(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=Yp9(n2w 40)sp)in*.
specialize(Room(proj2 Range));change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(Yb96 ext)q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall k w,Yb96 ext<>k ->Ya s k w ->Ya entry k w).
{ intros k w D H;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact H. }
assert(T:Ya entry YbB(YAV frames))by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as[[n N]F0];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct F0 as(seg&len&S&Sl);exists seg,len;split|destruct F0 as[idx I0];exists idx].
all:apply Other;[discriminate|assumption]. }
destruct(Yb97 ext entry u q _ Q T Inputs Fill)as(ws& (G&New&Parent&Effect) &Off).
assert(High:forall a,w2n sp<=w2n a ->memory u a=memory s a).
{ intros a H;rewrite Effect,Yb95 with(sp:=sp)by assumption;change(memory z a=memory s a);rewrite Mem;reflexivity. }
exists q;split;[apply YcJ;[destruct ext;discriminate|exact New]|].
split;[change(globals u=globals s|+ (strlit "scratch_ptr",ValWord q));rewrite G;exact Gl|split;[exact Above|split;[exact Room|split;[|exact High]]]].
change(deletion_stack(memory u) (w2n q) (q::frames));cbn[deletion_stack].
split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0)in Above;lia|split;[exact Parent|]]].
assert(Rest:deletion_stack(memory u) (w2n sp)frames)by(apply(Yb94 _ _ _ _ Stack High)).
destruct frames;[exact I|];cbn[deletion_stack]in Rest|- *;destruct Rest as[L0 Rest];split;[lia|exact Rest].
Qed.
Import Ql0 QbC.
Import lemmas.
Fixpoint scratch_sites(p:prog 64) :list(prog 64) :=match p with|DecCall _ _ f _ body=>if bool_decide(f=strlit "scratch_alloc")then p::scratch_sites body else scratch_sites body|Dec _ _ _ body|While _ body=>scratch_sites body|Seq l r|If _ l r=>scratch_sites l++scratch_sites r|_=>[]end.
Lemma Yb99 {F} (s t:state 64 F)low q frames:Ya s YbB q ->deletion_stack(memory s)low(q::frames) ->evaluate(Yb8q,s)=(None,t) ->Ya t YbB(YAV frames) /\ deletion_stack(memory t) (w2n q+40)frames.
Proof.
intros Top(_&_&Cell&Rest)E.
destruct(Yc5 _ _ _ _ E)as(v&Read& ->).
assert(V:v=ValWord(YAV frames))by(apply(YUa s q 0 _ v Top);[rewrite(proj1 WORD_ADD_0);exact Cell|exact Read]).
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Rest].
Qed.
End QgS.
Module QmU.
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
Import QT QU QN Qbe Qaa QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qix Qax Qiw Qar Qad QcL Qa7N Ql3 Qeu.
Definition named(k:string) :exp 64:=Var Local(strlit k).
Definition Y9n x y:exp 64:=Op Add[named x;named y].
Lemma Y4R {F} (s:state 64 F)x y a b:Ya s(strlit x)a ->Ya s(strlit y)b ->eval s(Y9n x y)=Some(ValWord(a+b)%w).
Proof.
intros A B;cbn[Y9n named eval extra.OPT_MMAP];rewrite A,B.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Yb9A {F} dst src len tail(s t:state 64 F)v base n:code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->n+32<dimword 64 ->w2n base+n<=dimword 64 ->evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s/\ globals u=globals s/\ code u=Yi/\ Yeh s u(w2n base)n/\ evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D N Fits Room E.
assert(NR:forall(a b:state 64 F)w,evaluate(copy_call dst src len,a)<>(Some(panSem.Return w),b))by(intros a b w R;exact(YiM(copy_call dst src len)eq_refl _ _ _ R)).
destruct(YdO _ _ _ _ _ NR E)as(u&Copy&Rest).
destruct(copy_call_range s u dst src len base n C D N Fits Room Copy)as(L&Keep).
exists u;split;[exact L|split;[exact(Ql3.globals_check_sound _ YC2(copy_call dst src len)eq_refl s u _ C Copy)|]].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)|auto].
Qed.
Theorem Yb9B {F} (s t:state 64 F)hp fp sp a b v:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "al") (n2w a) ->Ya s(strlit "bl") (n2w b) ->a+b+32<dimword 64 ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->let next:=Yac hp(n2w(a+b))in v=ValWord hp/\ YaH t next fp sp/\ YbD next fp sp/\ w2n hp+a+b<=w2n next/\ Yeh s t(w2n hp) (a+b).
Proof.
intros C P O A B Fit E next.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&ptr&allocated&last&Args&L&Run&Copies& ->).
change(extra.OPT_MMAP(eval s) [Y9n "al" "bl"]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Y4R _ _ _ _ _ A B),word_add_n2w in Args;injection Args as<-.
rewrite C in L;destruct(YAE _ _ _ _(dec_clock s)allocated hp fp sp ptr C P O L Run)as(-> &Room&Pt&Ot&Mem).
rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var(strlit "out") (ValWord hp) (set_locals(locals s)allocated))in*.
assert(H:Ya entry(strlit "out")hp/\ Ya entry(strlit "al") (n2w a) /\ Ya entry(strlit "bl") (n2w b))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as(HP&Al&Bl).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(w2n_lt(Yac hp(n2w(a+b))))as Max.
destruct(Yb9A(named "out") (named "a") (named "al")_ entry last v hp a Ce HP Al ltac:(lia)ltac:(lia)Copies)as(mid&L1&G1&C1&First&Tail).
assert(Hm:Ya mid(strlit "out")hp/\ Ya mid(strlit "al") (n2w a) /\ Ya mid(strlit "bl") (n2w b))by(unfold Ya;rewrite L1;auto).
destruct Hm as(Hp1&Al1&Bl1).
assert(Base:w2n(hp+n2w a)%w=w2n hp+a)by(apply Yq;lia).
destruct(Yb9A(Y9n "out" "al") (named "b") (named "bl")_ mid last v _ b C1(Y4R _ _ _ _ _ Hp1 Al1)Bl1 ltac:(lia)ltac:(rewrite Base;lia)Tail)as(done0&L2&G2&C2&Second&Ret).
assert(Hd:Ya done0(strlit "out")hp)by(unfold Ya;rewrite L2;exact Hp1).
destruct(Yb8m done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
split;[reflexivity|split;[change(YaH done0 next fp sp);unfold YaH;rewrite G2,G1;exact Pt|split;[exact Ot|split;[unfold next;lia|]]]].
intros addr Range;change(memory done0 addr=memory s addr).
rewrite Second by(rewrite Base;destruct Range;[left|right];lia).
rewrite First by(destruct Range;[left|right];lia).
change(memory allocated addr=memory s addr);rewrite Mem;reflexivity.
Qed.
End QmU.
Module Qa7P.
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
Import QT QU QaO Qa1 QN Qbe QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcL Qa7N QgX QaK Qsg.
Lemma Yb9C {F} g p tail(s t:state 64 F)v:eval s g=Some(ValWord(n2w 1)) ->ends_path p=true ->evaluate(Seq(If g p panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->evaluate(p,s)=(Some(panSem.Return v),t).
Proof.
intros Guard Ends E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yrw _ _ _ _ Guard)in E.
destruct(evaluate(p,s))as[[r|]u]eqn:R;[injection E as -> ->;reflexivity|exfalso;exact(Y7w _ Ends _ _ R)].
Qed.
Lemma Yb9D {F} g p tail(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g p panLang.Skip)tail,s)=evaluate(tail,s).
Proof.
intro Guard;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(Ynk _ _ _ _ Guard),(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Lemma Yb9E {F} (s t:state 64 F)v:Ya s(strlit "nc") (n2w 0) ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 0) /\ memory t=memory s/\ globals t=globals s.
Proof.
intros Child E.
pose proof(branch_guard _ _ _ _ Child:(eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 1))))as Guard.
pose proof(Yb9C _(panLang.Return(panLang.Const(n2w 0)))_ s t v Guard eq_refl E)as R.
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;destruct(_<=?_)in R;[injection R as<- <-;auto|discriminate].
Qed.
Theorem Yb9F {F} (s t:state 64 F)node child v:Ya s(strlit "node")node ->Ya s(strlit "nc")child ->child<>n2w 0 ->memory s child=panSem.Word(n2w 3) ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->v=ValWord node/\ globals t=globals s/\ memory t(node+n2w 48)%w=panSem.Word child/\ (forall a,a<>(node+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Node Child NZ Tag E.
assert(G:eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
unfold Yh in E;cbn[guestFn__delete_ext_finish body]in E;rewrite(Yb9D _ _ _ s G)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vck&u&Read&Body& ->).
change(eval s(panLang.Load One(increment(strlit "nc") (n2w 0)))=Some vck)in Read.
cbn[eval]in Read;rewrite(Ybj s(strlit "nc")child(n2w 0)Child)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;[|discriminate];rewrite(proj1 WORD_ADD_0),Tag in Read;injection Read as<-.
set(entry:=set_var(strlit "ck") (ValWord(n2w 3))s)in*.
assert(K:Ya entry(strlit "ck") (n2w 3) /\ Ya entry(strlit "node")node/\ Ya entry(strlit "nc")child)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct K as(Ck&Nd&Nc).
assert(G3:eval entry(Cmp Equal(Var Local(strlit "ck")) (panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by exact(branch_guard _ _ _ _ Ck).
lazymatch type of Body with evaluate(Seq(If _ ?p _)_,_)=_=>pose proof(Yb9C _ p _ entry u v G3 eq_refl Body)as R end.
lazymatch type of R with evaluate(Seq ?p _,_)=_=>assert(NR:forall(a b:state 64 F)w,evaluate(p,a)<>(Some(panSem.Return w),b))by(intros a b w S;exact(YiM p eq_refl _ _ _ S))end.
destruct(YdO _ _ _ _ _ NR R)as(z&Write&Ret).
destruct(YbT entry z _(Var Local(strlit "nc"))_ _(Ybj _ _ _ _ Nd)Nc Write)as(_&SetChild&Other).
destruct(Ybr _ _ _ _ Write)as[L Gs].
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite L;exact Nd).
destruct(Yb8m z u(strlit "node")node v Nz Ret)as(-> & ->).
split;[reflexivity|exact(conj Gs(conj SetChild Other))].
Qed.
End Qa7P.
Module Qa7Q.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qar Q5o Qad QFs.
Import Parameters.
Lemma Yb9G {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)hp fp sp v:lookup_code Yi(strlit "node_new_leaf")args=Some(pc,(ls,rt)) ->code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->Y5q s t hp 64 v.
Proof.
assert(D:FLOOKUP Yi(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
intros L C P O E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ Rel];apply bool_decide_spec in Rel.
inversion Rel as[|? a ? ta A R1];subst;clear Rel.
inversion R1 as[|? b ? tb B R2];subst;clear R1.
inversion R2 as[|? c ? tc D0 R3];subst;clear R2.
inversion R3 as[|? d ? td D1 R4];subst;clear R3.
inversion R4;subst;clear R4.
destruct a as[a| | ],b as[b| | ],c as[c| | ],d as[d| | ];try discriminate A;try discriminate B;try discriminate D0;try discriminate D1.
eapply Y5G in E;[exact E|exact C|exact(proj1 P)|exact(proj1(proj2 O))|].
intros key K;cbn[List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.
Definition Yb9H(extension:bool):=if extension then strlit "node_new_ext" else strlit "node_new_leaf".
Definition Yb9I(extension:bool):N:=if extension then 56 else 64.
Lemma Yb9J {F} extension es(s t:state 64 F)hp fp sp v:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(panLang.Call None(Yb9H extension)es,s)=(Some(panSem.Return v),t) ->Y5q s t hp(Yb9I extension)v.
Proof.
intros C P O E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[args|];try discriminate E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Run;try discriminate E;destruct r;try discriminate E.
destruct(negb _);try discriminate E;injection E as -> <-;rewrite C in L;destruct extension.
- exact(YaFt args pc ls rt(dec_clock s)z hp fp sp v L C P O Run).
- exact(Yb9G args pc ls rt(dec_clock s)z hp fp sp v L C P O Run).
Qed.
Lemma Yb9K {F} extension es(s t:state 64 F)hp fp sp v:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(panLang.Call None(Yb9H extension)es,s)=(Some(panSem.Return v),t) ->exists next,v=ValWord hp/\ w2n hp<=w2n next/\ YaH t next fp sp/\ YbD next fp sp/\ Ywx s t(w2n fp).
Proof.
intros C P O E;pose proof(Yb9J _ _ s t hp fp sp v C P O E)as Fresh.
destruct(YaFu _ _ _ _ _ _ _ P O Fresh)as[Pt Ot].
destruct Fresh as(V&Room&Ceiling&G&Other);eexists;split;[exact V|split;[|split;[exact Pt|split;[exact Ot|]]]].
- exact(N.le_trans _ _ _(N.le_add_r _ _)Room).
- intros a H;apply Other;right;destruct O as(_&_&Fp&_);change(w2n Yy)with scratchStart in Ceiling;lia.
Qed.
End Qa7Q.
Module QLS.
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
Import QT QU Qa1 QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qar Qad QFs.
Import Parameters.
Import alist.
Import QmU Qa7Q Qax.
Definition concat_finish:=match Yh guestFn__delete_ext_finish with|Seq _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition child_len:exp 64:=panLang.Load One(increment(strlit "nc")(n2w 40)).
Definition Yb9L {F} (s t:state 64 F) (hp fp sp:word 64) :=exists next,w2n hp<=w2n next/\ YaH t next fp sp/\ YbD next fp sp/\ Ywx s t(w2n fp).
Lemma Yb9M {F} (s t:state 64 F)g xs ys v:evaluate(Seq(If g(panLang.Call None(Yb9H true)xs)panLang.Skip) (panLang.Call None(Yb9H false)ys),s)=(Some(panSem.Return v),t) -> (evaluate(panLang.Call None(Yb9H true)xs,s)=(Some(panSem.Return v),t)) \/ (evaluate(panLang.Call None(Yb9H false)ys,s)=(Some(panSem.Return v),t)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(panLang.Call None(Yb9H true)xs,s))as[[r|]u]eqn:R;[injection E as -> ->;left;reflexivity|].
exfalso;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
Theorem Yb9N {F} (s t:state 64 F)hp fp sp al bl v:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "sl") (n2w al) ->eval s child_len=Some(ValWord(n2w bl)) ->al+bl+32<dimword 64 ->evaluate(concat_finish,s)=(Some(panSem.Return v),t) ->Yb9L s t hp fp sp.
Proof.
intros C P O A B Fit E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&buf&z&u&Args&L&Cat&Finish& ->).
change(extra.OPT_MMAP(eval s) [named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));child_len]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(named "sl")=Some(ValWord(n2w al)))in A;rewrite A,B in Args.
destruct(eval s(named "seg"))as[seg|];try discriminate Args;destruct(eval s(panLang.Load One _))as[b|];try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al") (n2w al) /\ Ya entry(strlit "bl")(n2w bl))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl].
destruct(Yb9B entry z hp fp sp al bl buf C P O Al Bl Fit Cat)as(-> &P1&O1&Room&SeparateBytes).
set(h:=Yac hp(n2w(al+bl)))in*.
destruct(returned_decl _ _ _ _ _ _ _ Finish)as(cl&last&_&Choose& ->).
lazymatch type of Choose with evaluate(_,?st)=_=>set(start:=st)in Choose end.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Cat)C).
destruct(Yb9M start last _ _ _ v Choose)as[Ext|Leaf].
all:first[destruct(Yb9K true _ start last h fp sp v Cs P1 O1 Ext)as(next&_&Rise&P2&O2&High) |destruct(Yb9K false _ start last h fp sp v Cs P1 O1 Leaf)as(next&_&Rise&P2&O2&High)].
all:exists next;split;[lia|split;[exact P2|split;[exact O2|]]];intros addr Above;change(memory last addr=memory s addr);rewrite High by exact Above;change(memory z addr=memory s addr);apply SeparateBytes;right;destruct O1 as(_&H1&Fp1&_);lia.
Qed.
End QLS.
Module Qa7R.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qar Qad.
Import Parameters.
Import alist.
Import QmU Qa7Q Qax QLS.
Lemma Yb9O {F} (s t:state 64 F)g f es p v:evaluate(Seq(If g(panLang.Call None f es)panLang.Skip)p,s)=(Some(panSem.Return v),t) ->evaluate(panLang.Call None f es,s)=(Some(panSem.Return v),t) \/evaluate(p,s)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(panLang.Call None f es,s))as[[r|]u]eqn:R;[injection E as -> ->;left;reflexivity|].
exfalso;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
Definition Yb9P:=match Yh guestFn__collapse_branch with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq(If _(Dec _ _ _(Dec _ _ _(Seq _ alloc)))_)_))))))=>alloc|_=>panLang.Skip end.
Definition Yb9Q:=match Yb9P with DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yb9R:exp 64:=panLang.Load One(increment(strlit "child")(n2w 40)).
Lemma Yb9S {F} (s t:state 64 F)hp fp sp bl v:code s=Yi ->YaH s hp fp sp ->YbD hp fp sp ->eval s Yb9R=Some(ValWord(n2w bl)) ->1+bl+32<dimword 64 ->evaluate(Yb9Q,s)=(Some(panSem.Return v),t) ->Yb9L s t hp fp sp.
Proof.
intros C P O B Fit E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&buf&z&u&Args&L&Cat&Choose& ->).
change(extra.OPT_MMAP(eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yb9R]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite B in Args.
destruct(eval s(named "nib"))as[seg|];try discriminate Args;destruct(eval s(panLang.Load One _))as[b|];try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al") (n2w 1) /\ Ya entry(strlit "bl")(n2w bl))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl].
destruct(Yb9B entry z hp fp sp 1 bl buf C P O Al Bl Fit Cat)as(-> &P1&O1&Room&Bytes).
set(h:=Yac hp(n2w(1+bl)))in*.
lazymatch type of Choose with evaluate(_,?st)=_=>set(start:=st)in Choose end.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Cat)C).
destruct(Yb9O start u _ _ _ _ v Choose)as[Leaf|Ext].
all:first[destruct(Yb9K true _ start u h fp sp v Cs P1 O1 Ext)as(next&_&Rise&P2&O2&High) |destruct(Yb9K false _ start u h fp sp v Cs P1 O1 Leaf)as(next&_&Rise&P2&O2&High)].
all:exists next;split;[lia|split;[exact P2|split;[exact O2|]]];intros addr Above;change(memory u addr=memory s addr);rewrite High by exact Above;change(memory z addr=memory s addr);apply Bytes;right;destruct O1 as(_&H1&Fp1&_);lia.
Qed.
End Qa7R.
Module Qep.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTP Qda QJ QU QeL QZ QT QN QaM.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YgG:=Yh guestFn_payload_header.
Definition Yb9T(p:prog 64):=match p with Seq(StoreByte _ _)_=>true|_=>false end.
Definition marked_tail mark p:=match prefix_target mark[]p with Some(Seq _ q)=>q|_=>Skip end.
Definition byte_tail:=marked_tail Yb9T YgG.
Definition Yb9U:prog 64:=StoreByte(loc "tmp") (Const(n2w 192)).
Example first_byte_site:prefix_target Yb9T[]YgG=Some(Seq Yb9U byte_tail).
Proof. reflexivity. Qed.
Definition Yb9V offset src:=Store(increment(strlit "h")(n2w offset))(YjY(strlit "pl")src).
Definition Yb9W(p:prog 64):=match p with Seq(Store _(panLang.Load _(Op _[_;Const n])))_=>bool_decide(n=n2w 88)|_=>false end.
Definition copy_tail:=match marked_tail Yb9W byte_tail with Seq _ q=>q|_=>Skip end.
Definition Yb9X(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None))_ _)_=>bool_decide(k=strlit "wd_rlp_slices")|_=>false end.
Definition after_alloc:=marked_tail Yb9X copy_tail.
Import lemmas.
Lemma Yb9Y {F} a b q(s t:state 64 F)ret:evaluate(Seq(StoreByte a b)q,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(StoreByte a b,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(StoreByte a b,s))as[[out|]u]eqn:B;[|eauto].
intros[= ->_];rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate B.
destruct(mem_store_byte _ _ _ _ _);discriminate B.
Qed.
Definition payload_fields_body:=match YgG with Dec _ _ _ q=>q|_=>Skip end.
Lemma Yb9Z {F} (s t:state 64 F)a b:evaluate(StoreByte a b,s)=(None,t) ->locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate.
destruct(mem_store_byte _ _ _ _ _);[intros[= <-];reflexivity|discriminate].
Qed.
Lemma YMg {F} (s:state 64 F)key off v:eval s(YjY key off)=Some(ValWord v) ->exists ptr,Ya s key ptr/\Yl s ptr off=panSem.Word v.
Proof.
intro L;pose proof L as X;unfold YjY in X;cbn[eval]in X.
destruct(eval s(increment key(n2w off)))as[[[k]| |]|]eqn:A;try discriminate X.
destruct(YB5 _ _ _ _ A)as(ptr&i&P&_);exists ptr;split;[exact P|].
exact(YlY _ _ _ _(Ybj _ _ _(n2w off)P)L).
Qed.
End Qep.
Module QIW.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import panProps.
Lemma Yb9a {F} f es(s t:state 64 F):evaluate(panLang.Call None f es,s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(pc,_))as[[r|]u];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
End QIW.
Module QqL.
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
Import QT QU QaO QN QbC Qbe QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcL.
Import Parameters.
Import alist.
Import QmU QJ QU QaN QaO QbC QaZ.
Definition Yb9b:=match Yh guestFn__collapse_branch with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition Yb9c:=match Yb9b with While _ p=>p|_=>panLang.Skip end.
Definition scan_guard:exp 64:=Cmp Less(named "i")(panLang.Const(n2w 16)).
Definition Yb9d {F} (s:state 64 F) :=exists j,j<16/\ Ya s(strlit "idx")(n2w j).
Lemma Yb9e {F} (s t:state 64 F)i:i<16 ->Ya s(strlit "i")(n2w i) ->Yb9d s ->evaluate(Yb9c,s)=(None,t) ->Ya t(strlit "i")(n2w(i+1)) /\Yb9d t.
Proof.
intros Small I B E.
pose proof(YqD(strlit "i")Yb9c 1 eq_refl s _ I)as Advance;rewrite E in Advance.
cbn[Ywl]in Advance;rewrite word_add_n2w in Advance;split;[exact Advance|].
destruct(Ya5 _ _ _ _ E)as(u&Pick&Inc).
assert(Idx:Yb9d u).
{ destruct(YrC _ _ s u Pick)as[(w&_&_&SetIdx)| ->];[|exact B].
destruct(Ya5 _ _ _ _ SetIdx)as(z&Count&Save).
destruct(Yc5 _ _ _ _ Count)as(count&_& ->).
assert(Iz:Ya(set_var(strlit "count")count s)(strlit "i")(n2w i))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite(YMR _ _ _ _ _ Iz Save).
exists i;split;[exact Small|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
destruct Idx as(j&R&J);exists j;split;[exact R|];unfold Ya in J|- *.
lazymatch type of Inc with evaluate(?p,_)=_=>rewrite(Ybg(strlit "idx")p eq_refl _ _ _ Inc Logic.I)end;exact J.
Qed.
Theorem Yb9f {F} (s t:state 64 F)i:i<=16 ->Ya s(strlit "i")(n2w i) ->Yb9d s ->evaluate(Yb9b,s)=(None,t) ->Yb9d t.
Proof.
remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Bound I Idx E;change(evaluate(While scan_guard Yb9c,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s scan_guard)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[injection E as<-;exact Idx|].
assert(Small:i<16).
{ destruct(N.eq_dec i 16)as[->|N];[|lia];unfold scan_guard,named in G;cbn[eval]in G;rewrite I in G;change(Some(ValWord(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate Z. }
destruct(clock s=?0);[discriminate E|];destruct(evaluate(Yb9c,dec_clock s))as[[r|]mid]eqn:B.
- pose proof(YiM Yb9c eq_refl _ _ _ B)as Bad;destruct r;contradiction||discriminate E.
- destruct(Yb9e(dec_clock s)mid i Small I Idx B)as(Advance&Next).
exact(IH(16-(i+1))ltac:(lia)mid t(i+1)eq_refl ltac:(lia)Advance Next E).
Qed.
End QqL.
Module QjB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ Qdo.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfj.
Import string.
Import mlstring.
Import QJP QT QeQ.
Import Ast.
Import QNJ QaN Qf0 Qa3A Qaa.
Lemma Yb9g {F} g b:(forall(s t:state 64 F)r,evaluate(b,s)=(r,t) ->YaBY r) ->forall(s t:state 64 F)r,evaluate(While g b,s)=(r,t) ->YaBY r.
Proof.
intros Body s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try solve[injection E as<- _;exact Logic.I].
destruct(negb _)in E;[|injection E as<- _;exact Logic.I];destruct(clock s=?0)eqn:Clock;[injection E as<- _;exact Logic.I|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(b,dec_clock s))as[[o|]u]eqn:Step.
- pose proof(Body _ _ _ Step)as Flow;destruct o;try contradiction;injection E as<- _;exact Logic.I.
- pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[dec_clock set_clock clock]in Used;exact(IH(clock u)ltac:(lia)u eq_refl t r E).
Qed.
Fixpoint ordinary_or_raise(p:prog 64) :bool:=match p with While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_or_raise q|Seq x y|If _ x y=>ordinary_or_raise x&&ordinary_or_raise y|panLang.Call(Some(_,None))_ _|panLang.Skip|Raise _ _=>true|_=>ordinary_code p end.
Lemma Ys8 {F} p:ordinary_or_raise p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBY r.
Proof.
induction p;cbn[ordinary_or_raise];intros H st t r E;try solve[exact(YaBZ _ H _ _ _ E)|discriminate H].
all:try solve[eapply(Yb9g _ _(IHp H));exact E].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as<- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(negb _);[injection E as<- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as<- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;exact I].
destruct(clock st=?0);[injection E as<- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as<- _;exact I].
destruct(_&&_)%bool;[|injection E as<- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- _;exact(IHp H _ _ _ B).
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- _;exact Logic.I];destruct(_&&_)%bool;injection E as<- _;exact Logic.I.
Qed.
Definition YBf:exp 64:=RField 1(Var Local(strlit "lst")).
Definition YS3:=Cmp Lower(Var Local(strlit "i"))YBf.
Definition Yb9h {F} (s:state 64 F):=1+match eval s(Yo(strlit "lst")(strlit "i"))with|Some(Val(Word w))=>Yye w 16|_=>0 end.
Local Opaque evaluate.
Definition Yb9i {F} name key(s:state 64 F):=1+match eval s(Yo name key)with|Some(Val(Word w))=>Yye w 16|_=>0 end.
Lemma Yb9j {F} name key b(s t:state 64 F)i count:framed name b=true ->nested_stride key b=Some 1 ->ordinary_or_raise b=true -> @YadJ F name key b ->mapped s ->Ya s key i ->eval s(RField 1(Var Local name))=Some(ValWord count) ->evaluate(While(Cmp asm.Lower(Var Local key)(RField 1(Var Local name)))b,s)=(None,t) ->w2n count<=w2n i+(Yb9i name key s).
Proof.
intros Frame Inc Fall Inside;remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->M I Count E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s(Cmp asm.Lower(Var Local key)(RField 1(Var Local name)))=Some(ValWord(if w2n i<? w2n count then n2w 1 else n2w 0))).
{ cbn[eval];rewrite I;fold(eval s(RField 1(Var Local name)));rewrite Count;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite G in E;destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Done];[|lia].
destruct(clock s=?0)eqn:Zero;[discriminate E|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,dec_clock s))as[o u]eqn:Step.
pose proof(Ys8 _ Fall _ _ _ Step)as Ordinary.
destruct o as[res|];[destruct res;try contradiction;discriminate E|].
destruct(Inside(dec_clock s)u M Step)as(w&Addr&Room).
destruct(YadI(dec_clock s)_ _ _ _ I Addr)as(p&Base& ->).
pose proof(YhI _ _ _ Inc(dec_clock s)i I)as Next;rewrite Step in Next.
pose proof(YadH _ _ _ _ _ Frame Step Logic.I)as Same.
assert(Cu:eval u(RField 1(Var Local name))=Some(ValWord count))by(cbn[eval]in Count|- *;rewrite(Ybg _ _ Frame _ _ _ Step Logic.I);exact Count).
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock dec_clock set_clock]in Used.
pose proof(IH(clock u)ltac:(lia)u t(i+n2w 1)%w eq_refl(YI _ _ _ _ Step M)Next Cu E)as Rest.
assert(Delta:(Yb9i name key u)<(Yb9i name key s)).
{ unfold Yb9i;rewrite(YadG u _ _ _ _ ltac:(rewrite Same;exact Base)Next),Ya9f.
unfold dec_clock in Addr;rewrite eval_set_clock in Addr;rewrite Addr;cbn[ValWord];apply N.add_lt_mono_l,Ya26;[split;reflexivity||discriminate|exact Room]. }
rewrite Yq in Rest by(pose proof(w2n_lt count);lia);lia.
Qed.
Lemma Yb9k {F} b(s t:state 64 F)i count:framed(strlit "lst")b=true ->nested_stride(strlit "i")b=Some 1 ->ordinary_or_raise b=true -> @YadJ F(strlit "lst")(strlit "i")b ->mapped s ->Ya s(strlit "i")i ->eval s YBf=Some(ValWord count) ->evaluate(While YS3 b,s)=(None,t) ->w2n count<=w2n i+Yb9h s.
Proof. exact(Yb9j(strlit "lst")(strlit "i")b s t i count). Qed.
Import QaM Qak Qa5 QJ Qbb Qa1 QeM Qiv QaA.
Definition Yb9l:=YadR guestFn_decode_authorizations.
Definition Yb9m:=While YS3 Yb9l.
Definition YG7:prog 64:=panLang.Return(panLang.RStruct[Var Local(strlit "recs");YBf]).
Definition Yb9n:=Dec(strlit "i")One(Const(n2w 0))(Seq Yb9m YG7).
Example decoder_path:prefix_target(Yaeu "i") [] (Yh guestFn_decode_authorizations)=Some Yb9n.
Proof. reflexivity. Qed.
Lemma Yb9o {F} (s t:state 64 F)i:Ya s(strlit "i")i ->evaluate(Yb9m,s)=(None,t) ->exists w,eval s YBf=Some(ValWord w).
Proof.
intros I E;unfold Yb9m in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YS3 in E;cbn[eval]in E;rewrite I in E;fold(eval s YBf)in E.
destruct(eval s YBf)as[[[w]| |]|];try discriminate E;exists w;reflexivity.
Qed.
Theorem Yb9p {F} (s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_decode_authorizations,s)=(Some(panSem.Return ret),t) ->exists array count,ret=panSem.RStruct[array;ValWord count] /\w2n count<=Yko 16/\7816*w2n count<dimword 64.
Proof.
intros M E;destruct(checked_prefix _ _ _ _ decoder_path _ _ _ _ _(reached_root _ s)E)as(u&last&R&Slots&End).
destruct(returned_decl _ _ _ _ _ _ _ End)as(zero&fin&Z&Tail&_);injection Z as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
assert(Map:mapped entry)by(change(mapped u);split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(No:@YaMa F(fun _=>False)Yb9m)by(apply YaMb;intros a b v Run;exact(Ys8 Yb9l eq_refl _ _ _ Run)).
destruct(YdO Yb9m YG7 entry fin ret No Tail)as(z&Loop&Done).
destruct(Yb9o _ _ _ I Loop)as(count&Count).
pose proof(Yb9k Yb9l entry z(n2w 0)count eq_refl eq_refl eq_refl YadS Map I Count Loop)as Bound.
assert(Max:Yb9h entry<=Yko 16).
{ unfold Yb9h,Yko;destruct(eval entry(Yo(strlit "lst")(strlit "i")))as[[[w]| |]|];try lia;unfold Yye;apply N.add_le_mono_l,N.Div0.div_le_mono;lia. }
assert(EndCount:eval z YBf=Some(ValWord count))by(unfold YBf in*;cbn[eval]in Count|- *;rewrite(Ybg(strlit "lst")Yb9m eq_refl _ _ _ Loop Logic.I);exact Count).
apply Yvs in Done;cbn[YG7 eval extra.OPT_MMAP]in Done;fold(eval z YBf)in Done;rewrite EndCount in Done.
destruct(FLOOKUP(locals z)(strlit "recs"))as[array|];[|discriminate Done];injection Done as<-.
exists array,count;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0 in Bound.
split;[lia|];change(Yko 16)with 1944059872 in Max;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QjB.
Module Qa7S.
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
Import QT QN Qbe QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QmU QaC QJ QaZ QIW.
Fixpoint exits_or_tail(p:prog 64):bool:=match p with|panLang.Call None _ _|panLang.Return _=>true|Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>exits_or_tail q|If _ l r=>exits_or_tail l&&exits_or_tail r|_=>false end.
Lemma Yb9q {F} p:exits_or_tail p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;cbn[exits_or_tail];intros Ok st t E;try discriminate Ok.
- destruct(Yd3 _ _ _ _ _ _ E)as(? & ? &_&R&_);eapply IHp;eassumption.
- destruct(Ya5 _ _ _ _ E)as(? &_&R);eapply IHp2;eassumption.
- apply Bool.andb_true_iff in Ok as[L R];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- destruct o;[discriminate Ok|exact(Yb9a _ _ _ _ E)].
- destruct(Yhn _ _ _ _ _ _ _ E)as(? & ? & ? & ? & ? & ? & ? &_&_&_&R&_);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma Yb9r {F} g p q(s t:state 64 F)v:exits_or_tail p=true ->evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return v),t) ->evaluate(p,s)=(Some(panSem.Return v),t) \/evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
intros End E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(p,s))as[[r|]u]eqn:P;[injection E as -> ->;left;reflexivity|exfalso;exact(Yb9q p End s u P)].
Qed.
Definition Yb9s:=match Yh guestFn__collapse_branch with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition Yb9t:=match Yb9s with Seq _(Seq(If _ q _)_)=>q|_=>panLang.Skip end.
Definition Yb9u:exp 64:=Op Add[named "node";panLang.Const(n2w 32);Panop Mul[named "idx";panLang.Const(n2w 8)]].
End Qa7S.
Module Qa7T.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgX.
Definition saved_slot:=panLang.Load One(increment YbB(n2w 32)).
Definition Yb9v:exp 64:=Op Add[Var Local(strlit "fnode");panLang.Const(n2w 32);Panop Mul[saved_slot;panLang.Const(n2w 8)]].
Definition Yb9w:=panLang.Store Yb9v(Var Local(strlit "res")).
Lemma Yb9x {F} (s:state 64 F)frame slot:Ya s YbB frame ->memaddrs s(frame+n2w 32)%w ->memory s(frame+n2w 32)%w=panSem.Word slot ->eval s saved_slot=Some(ValWord slot).
Proof.
intros T D Cell;unfold saved_slot;cbn[eval];rewrite(Ybj _ _ _ _ T).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
End Qa7T.
Module QMY.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7O QgX.
Import Parameters.
Import alist.
Import QmU QJ QU Qa7T QgM.
Definition Yb9y f args:prog 64:=panLang.Call(Some(Some(Local,strlit "res"),None)) (strlit f)args.
Definition Yb9z:=Seq Yb9w(Yb9y "_collapse_branch" [named "fnode"]).
Definition YbA0:= [named "fnode";panLang.Load One(increment YbB(n2w 24));saved_slot;named "res"].
Definition YbA1:=Yb9y "_delete_ext_finish" YbA0.
Definition YbA2:=Cmp Equal(panLang.Load One(increment YbB(n2w 16))) (panLang.Const(n2w 2)).
Example unwind_branches:Yb8p=If YbA2 YbA1 Yb9z.
Proof. reflexivity. Qed.
End QMY.
Module QqM.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ QgM QoO.
Definition frame_credit limit {F} (s:state 64 F):=1+(limit-N.max scratchStart(YMh s "top"))/40.
End QqM.
Module Qa7U.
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
Import QN QT.
Open Scope N_scope.
Import QeM QHB Qa1 QU QaM QJ.
Local Opaque evaluate Yi.
Lemma YbA3 {F} (s t:state 64 F)ret recipient init data access auth:Ya s(strlit "recipient_regular_gas")recipient ->Ya s(strlit "init_code_gas")init ->Ya s(strlit "data_cost")data ->Ya s(strlit "access_list_cost")access ->Ya s(strlit "auth_regular_gas")auth ->evaluate(Yao0,s)=(Some(panSem.Return ret),t) ->exists fl,ret=panSem.RStruct[ValWord((n2w 12000+recipient)+(init+(data+(access+auth))))%w;ValWord(n2w 0);fl].
Proof.
intros R I D A H Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(b&z&B&Tail&_).
cbn[eval OPT_MMAP]in B;rewrite R in B;change(Some(ValWord(n2w 12000+(recipient+n2w 0))%w)=Some b)in B.
rewrite(proj1 WORD_ADD_0)in B;injection B as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(reg&end_&V&Rest&_).
cbn[eval OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;cbn in V;rewrite I,D,A,H in V.
change(Some(ValWord((n2w 12000+recipient)+(init+(data+(access+(auth+n2w 0)))))%w)=Some reg)in V.
rewrite(proj1 WORD_ADD_0)in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(fl&fin&_&Done&_).
apply Yvs in Done;cbn[eval OPT_MMAP set_var set_locals locals]in Done;rewrite !FLOOKUP_UPDATE in Done;injection Done as<-;eauto.
Qed.
End Qa7U.
Module Q3N.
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
Import QN QT.
Open Scope N_scope.
Import QHB QU QaM Qak Qda QJ.
Local Opaque evaluate Yi.
Definition YbA4:=match declaration_named(strlit "auth_regular_gas")Yanz with|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition YxT off:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");Const(n2w off)]):exp 64.
Example auth_branch_shape:YbA4=If(Cmp asm.Equal(YxT 0)(Const(n2w 4))) (Assign Local(strlit "auth_regular_gas")(Panop Mul[Const(n2w 7816);YxT 280]))Skip.
Proof. reflexivity. Qed.
Lemma YbA5 {F} (s t:state 64 F)count:eval s(YxT 0)=Some(ValWord(n2w 4)) ->eval s(YxT 280)=Some(ValWord count) ->evaluate(YbA4,s)=(None,t) ->Ya t(strlit "auth_regular_gas") (n2w 7816*count)%w.
Proof.
intros Tag Amount E;rewrite auth_branch_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
fold(eval s(YxT 0))in E;rewrite Tag in E.
change(evaluate(Assign Local(strlit "auth_regular_gas")(Panop Mul[Const(n2w 7816);YxT 280]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP option.OPTION_BIND]in E.
fold(eval s(YxT 280))in E;rewrite Amount in E.
set(value:=ValWord(n2w 7816*count)%w).
change((if is_valid_value s Local(strlit "auth_regular_gas")value then(None,set_kvar Local(strlit "auth_regular_gas")value s)else(Some(@Error 64),s))=(None,t))in E.
destruct(is_valid_value s Local _ value)eqn:Valid in E;[|discriminate E].
injection E as<-;unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YbA6:=match declaration_named(strlit "floor_tokens_in_calldata")Yanz with Some p=>p|None=>Skip end.
Definition YbA7:=Seq YbA4 YbA6.
Import alist.
Import Qaj.
Definition tx_key:=strlit "tx".
Definition Y4q:=strlit "sender".
Lemma YbA8 {F} (s:state 64 F)f actuals p ls sh decl shape:OPT_MMAP(eval s)Yaer=Some actuals ->FLOOKUP Yi f=Some([(tx_key,One);(Y4q,One)],(decl,shape)) ->code s=Yi ->lookup_code(code s)f actuals=Some(p,(ls,sh)) ->FLOOKUP ls tx_key=FLOOKUP(locals s)tx_key.
Proof.
intros A D C L;cbn[Yaer loc OPT_MMAP eval option.OPTION_BIND]in A.
unfold tx_key,Y4q in*.
destruct(FLOOKUP(locals s)(strlit "tx"))as[v|];[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "sender"))as[w|];[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as _<- _|discriminate L].
cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition fee_mark(p:prog 64):=match p with Seq(If _(Assign Local nm _)_)_=>bool_decide(nm=strlit "auth_regular_gas")|_=>false end.
Lemma YbA9 {F} (a b:state 64 F):FLOOKUP(locals a)tx_key=FLOOKUP(locals b)tx_key ->Yx a=Yx b ->memaddrs a=memaddrs b ->forall off,eval a(YxT off)=eval b(YxT off).
Proof.
intros Ptr M Dom off;unfold YxT;cbn[eval OPT_MMAP option.OPTION_BIND];unfold tx_key in Ptr;rewrite Ptr.
destruct(FLOOKUP(locals b)(strlit "tx"))as[[[x]| |]|];try reflexivity.
cbn[ValWord mem_load mem_load_f is_wf_shape];pose proof(f_equal fst M)as Mem;change(memory a=memory b)in Mem.
rewrite Dom,Mem;reflexivity.
Qed.
End Q3N.
Module Q6M.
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
Import QN QT.
Open Scope N_scope.
Import QeM QHB Qiv Qa1 QU QaM Qda QJ.
Local Opaque evaluate Yi.
Import QbC QaZ Qfj QhC Qaa QQ Qf0 QcL.
Import Parameters SourceSemantics.
Definition YbAA:=Yh guestFn_count_tokens_in_data.
Definition YbAB:exp 64:=Op asm.Add[loc "p";loc "i"].
Definition zero_test:exp 64:=Cmp asm.Equal(LoadByte YbAB)(Const(n2w 0)).
Definition inc k:prog 64:=Assign Local(strlit k)(increment(strlit k)(n2w 1)).
Definition YbAC:=Seq(If zero_test(inc "zeros")Skip)(inc "i").
Definition YbAD:exp 64:=Cmp asm.Lower(loc "i")(loc "n").
Definition YbAE:=While YbAD YbAC.
Lemma YbAF {F} k(s t:state 64 F)w:Ya s(strlit k)w ->evaluate(inc k,s)=(None,t) ->t=set_var(strlit k)(ValWord(w+n2w 1)%w)s.
Proof. intros H E;destruct(Yc5 _ _ _ _ E)as(v&V& ->);rewrite(Ybj _ _ _ _ H)in V;injection V as<-;reflexivity. Qed.
Lemma YbAG {F} (s t:state 64 F)p i n z:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->Ya s(strlit "zeros")z ->w2n z<=w2n i ->w2n i<w2n n ->evaluate(YbAC,s)=(None,t) ->exists zz,Ya t(strlit "i")(i+n2w 1)%w/\Ya t(strlit "zeros")zz/\ w2n zz<=w2n i+1/\sourceBase<=w2n(p+i)%w<heapEnd.
Proof.
intros M P I Nn Z Zi Lt E;destruct(Ya5 _ _ _ _ E)as(m&Test&Add).
assert(Addr:eval s YbAB=Some(ValWord(p+i)%w)).
{ cbn[YbAB loc eval OPT_MMAP];rewrite P,I;change(Some(ValWord(p+(i+n2w 0))%w)=Some(ValWord(p+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Read:exists v,eval s(LoadByte YbAB)=Some v).
{ pose proof Test as T;rewrite evaluate_eqn in T;cbn[evaluate_body zero_test eval]in T;rewrite Addr in T;cbn[ValWord]in T;cbn[eval];rewrite Addr;cbn[ValWord];destruct(mem_load_byte _ _ _ _);[eauto|discriminate T]. }
destruct Read as(v&V);destruct(Ya7I true _ _ _(proj2 M)V)as(a&A&Range);rewrite Addr in A;injection A as<-.
assert(Im:Ya m(strlit "i")i)by(unfold Ya;rewrite(QaN.Ybg(strlit "i") (If zero_test(inc "zeros")Skip)eq_refl _ _ _ Test Logic.I);exact I).
pose proof(YbAF _ _ _ _ Im Add)as ->.
destruct(YrC _ _ _ _ Test)as[(a&_&_&B)| ->].
- pose proof(YbAF _ _ _ _ Z B)as ->;exists(z+n2w 1)%w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[rewrite Yq;pose proof(w2n_lt n);lia|exact Range]]].
- exists z;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia.
Qed.
Lemma YbAH {F} (s t:state 64 F)p i n z:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->Ya s(strlit "zeros")z ->w2n z<=w2n i ->w2n i<=w2n n ->evaluate(YbAE,s)=(None,t) ->exists zz,Ya t(strlit "zeros")zz/\Ya t(strlit "n")n/\w2n zz<=w2n n/\w2n n<=w2n i+Yye(p+i)%w 1.
Proof.
remember(clock s)as fuel;revert s t i z Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i z ->M P I Nn Z Zi In E;unfold YbAE in E;rewrite evaluate_eqn in E;cbn[evaluate_body YbAD loc eval]in E;rewrite I,Nn in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as<-;exists z;repeat split;assumption||lia. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YbAC,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YiM YbAC eq_refl _ _ _ Step)as Flow;destruct r;contradiction||discriminate E. }
destruct(YbAG(dec_clock s)u p i n z M P I Nn Z Zi Lt Step)as(zz&Next&Zz&Fit&Range).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "p")YbAC eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:Ya u(strlit "n")n)by(unfold Ya;rewrite(QaN.Ybg(strlit "n")YbAC eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;apply N.eqb_neq in Clock;cbn[clock set_clock dec_clock]in Cl.
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w zz eq_refl(YI _ _ _ _ Step M)Pu Next Nu Zz ltac:(lia)ltac:(lia)E)as(last&Lz&Ln&Small&Budget).
pose proof(Ya26(p+i)%w 1 ltac:(split;reflexivity||discriminate)Range)as Dec.
rewrite WORD_ADD_ASSOC in Budget;exists last;repeat split;assumption||lia.
Qed.
Definition YbAI:exp 64:=Op asm.Add[loc "zeros";Panop Mul[Op asm.Sub[loc "n";loc "zeros"];Const(n2w 4)]].
Theorem YbAJ {F} (s t:state 64 F)p n ret:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(YbAA,s)=(Some(panSem.Return ret),t) ->exists tokens,ret=ValWord tokens/\w2n n<=Yko 1/\w2n n<=w2n tokens<=4*w2n n.
Proof.
intros M P Nn Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(z&u& [= <-] &A&_).
destruct(returned_decl _ _ _ _ _ _ _ A)as(i&v& [= <-] &B&_).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq YbAE(panLang.Return YbAI),start)=(Some(panSem.Return ret),v))in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(YbAE,start))as[[r|]last]eqn:Loop.
{ injection B as ->_;exfalso;assert(No:@YaMa F(fun _=>False)YbAE)by(apply YaMb;intros a b rv H;exact(YiM YbAC eq_refl _ _ _ H));exact(No _ _ _ Loop). }
assert(Ps:Ya start(strlit "p")p)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:Ya start(strlit "n")n)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn).
assert(Is:Ya start(strlit "i")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Zs:Ya start(strlit "zeros")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YbAH start last p(n2w 0)n(n2w 0)M Ps Is Ns Zs ltac:(lia)ltac:(apply N.le_0_l)Loop)as(zz&Z&Nn' &Le&Bound).
assert(Cap:w2n n<=Yko 1).
{ change(w2n n<=0+Yye(p+n2w 0)%w 1)in Bound;unfold Yye in Bound;unfold Yko;rewrite !N.div_1_r in*;lia. }
apply Yvs in B;cbn[YbAI loc eval OPT_MMAP option.OPTION_BIND]in B;rewrite Z,Nn',Z in B.
change(Some(ValWord(zz+((n-zz)*n2w 4+n2w 0))%w)=Some ret)in B;rewrite(proj1 WORD_ADD_0)in B;injection B as<-.
eexists;split;[reflexivity|split;[exact Cap|]].
assert(Small:4*w2n n<dimword 64)by(change(w2n n<=31104957929)in Cap;change(4*w2n n<2^64);lia).
unfold word_add,word_mul;rewrite !w2n_n2w;rewrite word_sub_w2n by(apply WORD_LS;lia).
change(4 mod dimword 64)with 4;rewrite(N.mod_small((w2n n-w2n zz)*4))by lia;rewrite N.mod_small by lia;lia.
Qed.
Import alist.
Import Qdd Qaj Qdb Q3N.
Definition YbAK:=match declaration_named(strlit "data_cost")Yanz with Some p=>p|None=>Skip end.
Definition YbAL:=match YbAK with Dec _ _ _ b=>b|_=>Skip end.
Theorem YbAM {F} (s t:state 64 F)ret:mapped s ->evaluate(Yanz,s)=(Some(panSem.Return ret),t) ->exists u last d n,reached Yanz s YbAL u/\evaluate(YbAL,u)=(Some(panSem.Return ret),last) /\ FLOOKUP(locals u)tx_key=FLOOKUP(locals s)tx_key/\Yx u=Yx s/\Ya u(strlit "data_n")n/\w2n n<=Yko 1/\Ya u(strlit "data_cost")d/\ w2n d<=16*w2n n.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ptr&a&P&A&_).
destruct(YgT _ _ _ P)as(p& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(len&b&Nn&B&_).
destruct(YgT _ _ _ Nn)as(n& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Site:reached Yanz s(DecCall(strlit "tokens_in_calldata")One(strlit "count_tokens_in_data") [loc "data";loc "data_n"]YbAK)start).
{ unfold start;eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact P|reflexivity]]|eapply dec_run;[exact Nn|reflexivity]]. }
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site B)as(vs&pc&ls&rt&val&mid&end_&Args&Look&Enter&Call&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "count_tokens_in_data")=Some([(strlit "p",One);(strlit "n",One)],(YbAA,One)))by(vm_compute;reflexivity).
cbn[loc eval OPT_MMAP option.OPTION_BIND]in Args;unfold start in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;injection Args as<-.
assert(C:code start=Yi)by apply M.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Pc:Ya child(strlit "p")p)by(unfold Ya,child;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:Ya child(strlit "n")n)by(unfold Ya,child;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbAJ child mid _ _ _ M Pc Nc Call)as(tok& -> &Cap&Lo&Hi).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&z&V&Body&_).
cbn[eval OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
assert(At:reached Yanz s YbAL(set_var(strlit "data_cost")(ValWord(tok*n2w 4)%w)(set_var(strlit "tokens_in_calldata")(ValWord tok)(set_locals(locals start)mid)))).
{ eapply reached_child;[exact Cont|eapply dec_run;[cbn[eval OPT_MMAP set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]]. }
eexists _,z,(tok*n2w 4)%w,n;split;[exact At|split;[exact Body|]].
split;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(YgH no_reads(@Yh3 F)YbAA eq_refl child mid _(proj1 M)Call)|].
split;[unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Cap|split]].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 4:word 64))with 4;rewrite N.mod_small;[lia|change(w2n n<=31104957929)in Cap;change(w2n tok*4<2^64);lia].
Qed.
End Q6M.
Module Q6N.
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
Import QN QT.
Open Scope N_scope.
Import QHB QU QaM Qda QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ.
Definition recipient:=strlit "recipient_regular_gas".
Definition init_code:=strlit "init_code_gas".
Definition recipient_site:=match declaration_named recipient Yanz with Some p=>p|_=>Skip end.
Definition recipient_choice:=match recipient_site with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition recipient_test:=match recipient_choice with If g _ _=>g|_=>Const(n2w 0)end.
Definition YbAN:=match recipient_choice with If _ _ q=>q|_=>Skip end.
Definition YbAO:=match recipient_site with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YbAP:exp 64:=Panop Mul[Const(n2w 2);Shift ast.Lsr(increment(strlit "data_n")(n2w 31))(Const(n2w 5))].
Lemma YbAQ {F} (s:state 64 F)v:eval s YbAP=Some v ->exists w,v=ValWord w/\w2n w<2^60.
Proof.
unfold YbAP;cbn[eval OPT_MMAP option.OPTION_BIND];fold(eval s(increment(strlit "data_n")(n2w 31))).
destruct(eval s(increment(strlit "data_n")(n2w 31)))as[[[x]| |]|];try discriminate.
intro V;change(Some(ValWord((n2w 2)*word_lsr x 5)%w)=Some v)in V;injection V as<-;eexists;split;[reflexivity|].
unfold word_mul;rewrite w2n_n2w,w2n_lsr;change((2*(w2n x/32))mod(2^64)<2^60).
pose proof(w2n_lt x);change(w2n x<2^64)in H;rewrite N.mod_small;lia.
Qed.
Definition YbAR {F} (s:state 64 F):=exists r i,Ya s recipient r/\Ya s init_code i/\w2n r<=12000/\w2n i<2^60.
Lemma YbAS {F} (s t:state 64 F):Ya s recipient(n2w 0) ->Ya s init_code(n2w 0) ->evaluate(recipient_choice,s)=(None,t) ->YbAR t.
Proof.
intros R I E.
change(evaluate(If recipient_test(Seq(Assign Local recipient(Const(n2w 12000)))(Assign Local init_code YbAP))YbAN,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(Ya5 _ _ _ _ E)as(u&A&B);destruct(Yc5 _ _ _ _ A)as(v& [= <-] & ->).
destruct(Yc5 _ _ _ _ B)as(val&V& ->);destruct(YbAQ _ _ V)as(n& -> &Bound).
exists(n2w 12000),n;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try reflexivity;exact Bound.
- destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&_&_&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Rs:Ya start recipient(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Is:Ya start init_code(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(Il:Ya last init_code(n2w 0))by(unfold Ya;lazymatch type of Body with evaluate(?p,_)=_=>rewrite(QaN.Ybg init_code p eq_refl _ _ _ Body Logic.I)end;exact Is).
assert(Rl:exists n,Ya last recipient n/\ w2n n<=12000).
{ destruct(YrC _ _ _ _ Body)as[(a&_&_&Run)| ->];[|exists(n2w 0);split;[exact Rs|vm_compute;discriminate]].
destruct(Ya5 _ _ _ _ Run)as(tmp&A&More);destruct(Yc5 _ _ _ _ A)as(v' & [= <-] & ->).
destruct(YrC _ _ _ _ More)as[(b&_&_&Add)| ->].
- destruct(Yc5 _ _ _ _ Add)as(v' &Sum& ->);cbn[eval OPT_MMAP set_var set_locals locals option.OPTION_BIND]in Sum;rewrite FLOOKUP_UPDATE in Sum;injection Sum as<-.
eexists;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
- exists(n2w 3000);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate]. }
destruct Rl as(n&Nn&Small);exists n,(n2w 0);split;[apply YcJ;[discriminate|exact Nn]|split;[apply YcJ;[discriminate|exact Il]|split;[exact Small|reflexivity]]].
Qed.
End Q6N.
Module Qdg.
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
Import QN QT Qao Qay QbM Qm9 Qaj QaM QJ Qak QaH.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Lemma YbAT {F} f args tag key handler(s t:state 64 F)k:ends_in_return handler=true ->let cmd:=Call(Some(None,Some(tag,(key,handler))))f args in evaluate(cmd,s)=(None,t) ->source_work YA cmd s=Some k ->exists pc ls sh value mid j,entry_call s f args pc ls sh/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\ source_work YA pc(set_locals ls(dec_clock s))=Some j/\ Yx t=Yx mid/\k=YA cmd+j.
Proof.
intros NoFall;cbn zeta;intros Run Work;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite YaO in Work;cbn[work_layer]in Work;unfold YgK in Work.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:C;[destruct r|];try discriminate Run.
- destruct(negb _)eqn:Good in Run;[discriminate Run|];injection Run as<-.
destruct(source_work YA pc(set_locals ls(dec_clock s)))as[j|]eqn:J;[|discriminate Work].
exists pc,ls,sh,v,mid,j;split;[exists vs;auto|split;[exact C|split;[exact J|split;[reflexivity|]]]].
injection Work as<-;lia.
- destruct(bool_decide _)in Run;[|discriminate Run];destruct(FLOOKUP _ _)in Run;[|discriminate Run].
destruct(_&&_)%bool in Run;[|discriminate Run];exfalso;eapply(YapT _ NoFall _ _ Run).
Qed.
Local Lemma YbAU {F} key sh e b(s t:state 64 F)k:evaluate(Dec key sh e b,s)=(None,t) ->source_work YA(Dec key sh e b)s=Some k ->exists v u j,evaluate(b,set_var key v s)=(None,u) /\source_work YA b(set_var key v s)=Some j/\ Yx t=Yx u/\k=YA(Dec key sh e b)+j/\child_run(Dec key sh e b)s b(set_var key v s).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:Shape in E,W;[|discriminate E].
set(st:=set_var key v s);change(set_locals(locals s|+ (key,v))s)with st in*.
destruct(evaluate(b,st))as[r u]eqn:Run;injection E as -> <-.
rewrite<-YaO in W;destruct(source_work YA b st)as[j|]eqn:J;[|discriminate].
exists v,u,j;split;[exact Run|split;[exact J|split;[reflexivity|split;[injection W as<-;reflexivity|apply dec_run;[exact V|apply bool_decide_spec in Shape;exact Shape]]]]].
Qed.
Definition YbAV:=Yh guestFn_state_snapshot.
Local Lemma YbAW {F} (s t:state 64 F)rv j:evaluate(YbAV,s)=(Some(panSem.Return rv),t) ->source_work YA YbAV s=Some j ->Yx t=Yx s/\j=2.
Proof.
intros E W;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return rv),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-|discriminate E].
unfold YbAV in W;rewrite YaO in W;change(Some 2=Some j)in W;congruence|| (injection W as<-;split;reflexivity).
Qed.
Local Lemma YbAX {F} b(s t:state 64 F)k:code s=Yi ->let cmd:=DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]b in evaluate(cmd,s)=(None,t) ->source_work YA cmd s=Some k ->exists(u last:state 64 F)j,code u=Yi/\Yx u=Yx s/\evaluate(b,u)=(None,last) /\ source_work YA b u=Some j/\Yx t=Yx last/\k=3+j/\memaddrs u=memaddrs s/\child_run cmd s b u.
Proof.
intros C;cbn zeta;intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
cbn[OPT_MMAP option.OPTION_BIND]in E,W.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clk;[discriminate E|];rewrite fix_clock_evaluate in E.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(YbAV,en))as[[r|]mid]eqn:S;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes in E,W;[|discriminate E].
set(u:=set_var(strlit "prep_snapshot")v(set_locals(locals s)mid))in*.
destruct(evaluate(b,u))as[r last]eqn:End_;injection E as -> <-.
destruct(Yaz YA YbAV en)as[p P];destruct(YbAW _ _ _ _ S P)as(Mem& ->).
destruct(Yaz YA b u)as[j J];rewrite P,J in W.
exists u,last,j;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C)|split;[exact Mem|split;[exact End_|split;[exact J|split;[reflexivity|split;[injection W as<-;change(1+(2+j)=3+j);lia|split;[exact(proj1(evaluate_invariants _ _ _ _ S))|]]]]]]].
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh;apply bool_decide_spec in Rt.
eapply continuation_run with(body:=YbAV) (ls:=ls) (rt:=sh);[exists[];split;[reflexivity|split;[exact L|apply N.eqb_neq,Clk]]|exact S|exact Sh|exact Rt].
Qed.
Definition YbAY:=match preparation with If g _ _=>g|_=>Const(n2w 0)end.
Definition YbAZ:=match preparation with If _(DecCall _ _ _ _(Dec _ _ e _))_=>e|_=>Const(n2w 0)end.
Definition Yle:=match preparation with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Call(Some(_,Some(_,(_,h))))_ _))))_=>h|_=>Skip end.
Definition YLZ:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "perr",Yle))))(strlit "depth0_prepare")[].
Definition YbAa:=Dec(strlit "perr")One(Const(n2w 0))YLZ.
Definition YbAb:=Dec(strlit "prep_reservoir")One YbAZ YbAa.
Definition YbAc:=DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]YbAb.
Example prep_shape:preparation=If YbAY YbAc Skip/\ends_in_return Yle=true.
Proof. split;reflexivity. Qed.
Definition Ya4:=Yh guestFn_depth0_prepare.
Definition YbAd:=YA preparation+3+YA YbAb+YA YbAa+YA YLZ.
Definition YbAe:=YA preparation+1.
Theorem YDx {F} (s t:state 64 F)k:code s=Yi ->evaluate(preparation,s)=(None,t) ->source_work YA preparation s=Some k -> (Yx t=Yx s/\k=YbAe) \/exists(entry finish:state 64 F)value j,code entry=Yi/\Yx entry=Yx s/\ evaluate(Ya4,entry)=(Some(panSem.Return value),finish) /\source_work YA Ya4 entry=Some j/\ Yx t=Yx finish/\k=YbAd+j/\memaddrs entry=memaddrs s/\reached preparation s Ya4 entry.
Proof.
intros C E W;rewrite(proj1 prep_shape)in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaO in W;cbn[work_layer]in W;destruct(eval s YbAY)as[[[v]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Test.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as<-;left;split;[reflexivity|injection W as<-;reflexivity]. }
rewrite<-YaO in W;destruct(source_work YA YbAc s)as[a|]eqn:A;[|discriminate W].
injection W as<-;destruct(YbAX YbAb s t a C E A)as(u&last&b&Cu&Mu&Run&B&Mt& -> &Dom&Snap).
destruct(YbAU _ _ _ _ _ _ _ Run B)as(v1&z&c&Run1&P&Ml& -> &Res).
destruct(YbAU _ _ _ _ _ _ _ Run1 P)as(v2&end_&d&Run2&Q&Mz& -> &Err).
destruct(YbAT _ _ _ _ _ _ _ _(proj2 prep_shape)Run2 Q)as(pc&ls&sh&value&mid&j& (vs&Args&Look&Clock) &Call&J&End& ->).
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya4,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yal st _ _ _ _ _ _ _ _ Cu Fn Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?en)=_=>right;exists en,mid,value,j end.
split;[exact Cu|split;[exact Mu|split;[exact Call|split;[exact J|split;[etransitivity;[exact Mt|etransitivity;[exact Ml|etransitivity;eassumption]]|]]]]].
split;[change(7+(3+(5+(2+(1+j))))=18+j);lia|split;[exact Dom|]].
assert(Arm:reached preparation s YbAc s).
{ rewrite(proj1 prep_shape);pose proof(branch_run YbAY YbAc Skip s v G)as Ch;rewrite Test in Ch;eapply reached_child;[apply reached_root|exact Ch]. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Arm|exact Snap]|exact Res]|exact Err]|].
eapply called_run with(rt:=sh);exists vs;auto.
Qed.
Theorem YbAf {F} (s t:state 64 F)k:code s=Yi ->evaluate(preparation,s)=(None,t) ->source_work YA preparation s=Some k -> (Yx t=Yx s/\k=YbAe) \/exists(entry finish:state 64 F)value j,code entry=Yi/\Yx entry=Yx s/\ evaluate(Ya4,entry)=(Some(panSem.Return value),finish) /\source_work YA Ya4 entry=Some j/\ Yx t=Yx finish/\k=YbAd+j.
Proof.
intros C E W;destruct(YDx _ _ _ C E W)as[Skip|(u&v&value&j&Cu&Mu&Run&Work&Mt&Cost&_)].
- left;exact Skip.
- right;exists u,v,value,j;repeat first[assumption|split].
Qed.
End Qdg.
Module Qij.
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
Import QN QT.
Open Scope N_scope.
Import Qbq Qa4 ProtectedGlobal Qdg QaH Qao Qay.
  Definition YbAg:=List.map strlit["trap_with";"alloc";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";
"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set";
"u256_is_zero";"u256_fits_word";"u256_lt";"u256_gt";"heap_mark";"bit_length64";
"u256_bit_length";"u256_byte_length";"u256_limb";"u256_to_be_min";"rlp_be_len";"rlp_put_be";
"rlp_write_header";"rlp_encode_bytes";"heap_release";"rlp_put_u256";"rlp_encode_word";"rlp_header_len";
"rlp_list_header_len";"rlp_encode_list_header";"memzero";"keccak_f1600";"keccak_absorb_block";"keccak256";
"u256_add_carry";"u256_add";"u256_sub";"fp_reduce";"fp_sqr";"fp_mul";
"fp_add";"u256_bit";"fp_pow";"fp_sqrt";"u256_eq";"fp_neg";
"ec_set_affine";"secp256k1_decompress_r";"bswap64";"u256_from_be";"mod_half";"mod_sub";
"modinv_bin";"fn_inv";"mul64x64";"udivmod";"u256_to_digits";"digits_len";
"digits_to_u256";"div64by32";"nlz32";"divmnu";"digits_divmod";"u256_divmod";
"u256_mod";"u256_mul_full";"u256_mulmod";"fn_mul";"ec_set_infinity";"max";
"fp_sub";"ec_double";"ec_add_affine";"ec_is_infinity";"fp_inv";"ec_to_affine";
"ec_mul2";"st_be32";"st_be64";"u256_to_be32";"secp256k1_recover";"recover_authority";
"warm_address";"htab_get";"record_pre_state_read";"key_to_nibbles";"mpt_fail";"trie_walk";
"trie_lookup";"ws_account_leaf";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_mark";
"scratch_release";"scratch_alloc";"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";
"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices";"decode_account_from_leaf";"ws_get_account_optional";
"get_pre_state_account_optional";"get_account_optional";"acct_new";"acct_empty";"get_account";"sk_make";
"nodedb_lookup";"ws_get_code";"get_code";"is_valid_delegation";"validate_authorization_checks";"account_exists";
"add_sat";"charge_state_gas";"htab_has";"charge_gas";"get_pre_state_account";"jset";
"acct_copy";"set_account";"acct_is_empty";"htab_item";"htab_del";"jdel";
"destroy_storage";"destroy_account";"modify_state_commit";"set_code";"increment_nonce";"set_delegation";
"frame_state_gas_used";"is_account_alive";"ext_code_of";"get_delegated_code_address";"is_warm_address";"compute_jumpdests";
"prepare_dispatch"].
Definition YbAh:=fmap mlstring bool.
Definition enabled(tab:YbAh)f:=match FLOOKUP tab f with Some b=>b|None=>false end.
Definition check_name key(tab:YbAh)name:=match FLOOKUP Yi name with|Some(_,(p,_))=>tab|+ (name,call_global_check key(enabled tab)p)|None=>tab end.
Definition YHB key:=List.fold_left(check_name key)YbAg FEMPTY.
Local Opaque Yi evaluate.
Lemma YbAi {F} key tab name:@global_env key F(enabled tab) ->@global_env key F(enabled(check_name key tab name)).
Proof.
intros Env f;unfold check_name;destruct(FLOOKUP Yi name)as[[args[p sh]]|]eqn:L;[|exact(Env f)].
unfold enabled at 1;rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|N];[|exact(Env f)].
intros Q vs pc ls rt Look;unfold lookup_code in Look;rewrite L in Look;destruct(_&&_)%bool in Look; [injection Look as<- _ _|discriminate Look];exact(YbU key _ Env p Q).
Qed.
Lemma Yoh {F} key:@global_env key F(enabled(YHB key)).
Proof.
unfold YHB;apply(Qbq.Yp4(check_name key) (fun tab=>@global_env key F(enabled tab)));[apply YbAi|intros f Bad;discriminate Bad].
Qed.
Example depth_frame_keys:call_global_check(strlit "ev") (enabled(YHB(strlit "ev")))Ya4=true/\ call_global_check(strlit "cur_cont") (enabled(YHB(strlit "cur_cont")))Ya4=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque YHB YbAg Ya4.
Lemma YMm {F} (s t:state 64 F):code s=Yi ->evaluate(preparation,s)=(None,t) ->forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key Key;destruct(Yaz YA preparation s)as(j&J).
destruct(YbAf _ _ _ C Run J)as[(MG&_)|(u&v&value&k&Cu&Mu&E&W&Mt&_)].
- injection MG as _ G;rewrite G;reflexivity.
- injection Mu as _ Gu;injection Mt as _ Gt;rewrite Gt,<-Gu.
destruct Key as[->| ->].
+exact(YbU _ _(@Yoh F _)_(proj1 depth_frame_keys)u v _ Cu E).
+exact(YbU _ _(@Yoh F _)_(proj2 depth_frame_keys)u v _ Cu E).
Qed.
End Qij.
Module QWx.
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
Import QN QT.
Open Scope N_scope.
Import Qiv Qa1 QU QaM Qda QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ QaB Q6N Qfj Q3N Qaa QQ Qdd QhC QZ QcL.
Import Parameters SourceSemantics.
Definition access_key:=strlit "access_list_cost".
Definition YbAj:=strlit "tokens_in_access_list".
Definition count_address:exp 64:=Op asm.Add[loc "recs";Panop Mul[loc "i";Const(n2w 24)];Const(n2w 16)].
Definition YbAk:=match YbAO with Dec _ _ _(Dec _ _ _(Seq(If _(Dec _ _ _(Dec _ _ _(Dec _ _ _ l)))_)_))=>l|_=>Skip end.
Definition YbAl:=match YbAk with While _ b=>b|_=>Skip end.
Example price_loop_form:YbAk=While(Cmp asm.Lower(loc "i")(loc "n"))YbAl.
Proof. reflexivity. Qed.
Definition Ymu(p i:word 64):=(p+(i*n2w 24+n2w 16))%w.
Lemma YbAm {F} (s:state 64 F)p i:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->eval s count_address=Some(ValWord(Ymu p i)).
Proof. intros P I;cbn[count_address loc eval OPT_MMAP];rewrite P,I;unfold Ymu;reflexivity. Qed.
Lemma priced_row {F} (s t:state 64 F)p i a b:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s access_key(n2w a) ->Ya s YbAj(n2w b) ->evaluate(YbAl,s)=(None,t) ->exists ns,sourceBase<=w2n(Ymu p i)<heapEnd/\memory s(Ymu p i)=panSem.Word ns/\Ya t(strlit "i")(i+n2w 1)%w/\ Ya t access_key(n2w(a+(2900+2000*w2n ns))) /\Ya t YbAj(n2w(b+(80+128*w2n ns))) /\memory t=memory s.
Proof.
intros M P I A B E;destruct(Yd3 _ _ _ _ _ _ E)as(v&last&V&Body& ->).
change(eval s(panLang.Load One count_address)=Some v)in V;destruct(YgT _ _ _ V)as(ns& ->).
pose proof(YlY _ _ _ _(YbAm _ _ _ P I)V)as Cell.
destruct(Ya7I false count_address s _(proj2 M)V)as(addr&Addr&Inside);rewrite(YbAm _ _ _ P I)in Addr;injection Addr as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Body)as(u&Raw&More);destruct(Ya5 _ _ _ _ More)as(z&Tok&Advance).
destruct(Yc5 _ _ _ _ Raw)as(v&R& ->);destruct(Yc5 _ _ _ _ Tok)as(w&T& ->).
cbn[eval OPT_MMAP set_var set_locals locals]in R;unfold start in R;cbn[set_var set_locals locals]in R;rewrite !FLOOKUP_UPDATE in R;rewrite A in R.
change(Some(ValWord(n2w a+(n2w 2900+(ns*n2w 2000+n2w 0)))%w)=Some v)in R;injection R as<-.
unfold start in T;cbn[eval OPT_MMAP set_var set_locals locals]in T;rewrite !FLOOKUP_UPDATE in T;rewrite B in T.
change(Some(ValWord(n2w b+(n2w 80+(ns*n2w 128+n2w 0)))%w)=Some w)in T;injection T as<-.
destruct(Yc5 _ _ _ _ Advance)as(x&Inc& ->);unfold start in Inc;cbn[eval OPT_MMAP set_var set_locals locals]in Inc;rewrite !FLOOKUP_UPDATE in Inc;rewrite I in Inc.
change(Some(ValWord(i+(n2w 1+n2w 0))%w)=Some x)in Inc;injection Inc as<-.
exists ns;split;[exact Inside|split;[exact Cell|]];repeat rewrite(proj1 WORD_ADD_0).
split;[apply YcJ;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply YcJ;[discriminate|]|split;[apply YcJ;[discriminate|]|reflexivity]];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite !N.mul_comm with(m:=w2n ns);rewrite<-!word_add_n2w,<-!word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Inductive counted_rows(m:word 64->word_lab 64) (p:word 64) (limit:N):N->list N->Prop:= |YbAn:counted_rows m p limit limit[] |rows_next j w ws:j<limit ->sourceBase<=w2n(Ymu p(n2w j))<heapEnd ->m(Ymu p(n2w j))=panSem.Word w ->counted_rows m p limit(j+1)ws ->counted_rows m p limit j(w2n w::ws).
Definition slots(ws:list N):=fold_right N.add 0 ws.
Definition YbAo ws:=2900*list.LENGTH ws+2000*slots ws.
Definition YbAp ws:=80*list.LENGTH ws+128*slots ws.
Definition access_price ws:=YbAo ws+16*YbAp ws.
Lemma YbAq ws:access_price ws=4180*list.LENGTH ws+4048*slots ws.
Proof. unfold access_price,YbAo,YbAp;lia. Qed.
Lemma priced_loop {F} (s t:state 64 F)p i n a b:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->Ya s access_key(n2w a) ->Ya s YbAj(n2w b) ->w2n i<=w2n n ->evaluate(YbAk,s)=(None,t) ->exists ws,counted_rows(memory s)p(w2n n)(w2n i)ws/\ Ya t access_key(n2w(a+YbAo ws)) /\Ya t YbAj(n2w(b+YbAp ws)).
Proof.
remember(clock s)as fuel;revert s t i a b Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i a b ->M P I Nn A B In E;rewrite price_loop_form,evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite I,Nn in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as<-;exists[];split;[replace(w2n i)with(w2n n)by lia;constructor|];change(YbAo[])with 0;change(YbAp[])with 0;rewrite !N.add_0_r;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YbAl,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YiM YbAl eq_refl _ _ _ Step)as Flow;destruct r;contradiction||discriminate E. }
destruct(priced_row(dec_clock s)u p i a b M P I A B Step)as(w&Inside&Read&Next&Raw&Tok&Mem).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "recs")YbAl eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:Ya u(strlit "n")n)by(unfold Ya;rewrite(QaN.Ybg(strlit "n")YbAl eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w _ _ eq_refl(YI _(dec_clock s)_ _ Step M)Pu Next Nu Raw Tok ltac:(lia)E)as(ws&Rows&EndA&EndB).
exists(w2n w::ws);split.
- constructor;[exact Lt|rewrite n2w_w2n;exact Inside|rewrite n2w_w2n;exact Read|rewrite<-Inc;change(memory u=memory s)in Mem;rewrite<-Mem;exact Rows].
- unfold YbAo,YbAp,slots in*;cbn[list.LENGTH fold_right];split;lazymatch goal with|- Ya _ ?key(n2w ?k)=>lazymatch goal with H:Ya t key(n2w ?v) |- _=>replace k with v by lia;exact H end end.
Qed.
Definition YbAr:=match YbAO with Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>Skip end.
Definition YbAs:=Cmp asm.NotEqual(YxT 0)(Const(n2w 0)).
Definition YbAt:prog 64:=Assign Local access_key(Op asm.Add[Var Local access_key;Panop Mul[Var Local YbAj;Const(n2w 16)]]).
Definition YbAu {F} (s:state 64 F)ws:= (ws=[] /\eval s(YxT 0)=Some(ValWord(n2w 0))) \/exists p n,eval s(YxT 208)=Some(ValWord p) /\eval s(YxT 216)=Some(ValWord n) /\ counted_rows(memory s)p(w2n n)0 ws.
Lemma YbAv {F} (s t:state 64 F):mapped s ->Ya s access_key(n2w 0) ->Ya s YbAj(n2w 0) ->evaluate(YbAr,s)=(None,t) ->exists p n ws,eval s(YxT 208)=Some(ValWord p) /\eval s(YxT 216)=Some(ValWord n) /\ counted_rows(memory s)p(w2n n)0 ws/\Ya t access_key(n2w(YbAo ws)) /\Ya t YbAj(n2w(YbAp ws)).
Proof.
intros M A B E;destruct(Yd3 _ _ _ _ _ _ E)as(pv&u&P&U& ->);destruct(YgT _ _ _ P)as(p& ->).
destruct(Yd3 _ _ _ _ _ _ U)as(nv&v&Nn&V& ->);destruct(YgT _ _ _ Nn)as(n& ->).
destruct(Yd3 _ _ _ _ _ _ V)as(iv&last& [= <-] &Loop& ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Ns:eval s(YxT 216)=Some(ValWord n)).
{ change(eval(set_var(strlit "recs")(ValWord p)s)(YxT 216)=Some(ValWord n))in Nn;rewrite(YbA9(set_var(strlit "recs")(ValWord p)s)s ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)eq_refl eq_refl)in Nn;exact Nn. }
assert(Prices:exists ws,counted_rows(memory s)p(w2n n)0 ws/\Ya last access_key(n2w(YbAo ws)) /\Ya last YbAj(n2w(YbAp ws))).
{ apply(priced_loop start last p(n2w 0)n 0 0);try exact Loop;try exact M;try apply N.le_0_l;unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A||exact B||reflexivity. }
destruct Prices as(ws&Rows&Raw&Tok);exists p,n,ws;split;[exact P|split;[exact Ns|split;[exact Rows|]]].
split;repeat(apply YcJ;[discriminate|]);assumption.
Qed.
Definition YbAw:=Dec(strlit "auth_regular_gas")One(Const(n2w 0))YbA7.
Example access_segment_shape:YbAO=Dec access_key One(Const(n2w 0))(Dec YbAj One(Const(n2w 0)) (Seq(If YbAs YbAr Skip)(Seq YbAt YbAw))).
Proof. reflexivity. Qed.
Theorem YbAx {F} (s t:state 64 F)ret:mapped s ->evaluate(YbAO,s)=(Some(panSem.Return ret),t) ->exists ws charge last,YbAu s ws/\caller_path fee_mark YbA7 charge YbAO s/\reached YbAO s YbA7 charge/\ evaluate(YbA7,charge)=(Some(panSem.Return ret),last) /\Ya charge access_key(n2w(access_price ws)) /\ Ya charge YbAj(n2w(YbAp ws)).
Proof.
intros M E;rewrite access_segment_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(a&end_& [= <-] &A&_).
destruct(returned_decl _ _ _ _ _ _ _ A)as(b&z& [= <-] &B&_).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in*end.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(If YbAs YbAr Skip,start))as[[r0|]mid]eqn:Branch.
{ injection B as ->_;exfalso;eapply(YPp(fun _=>false) (fun _=>False)ltac:(intros;discriminate) (If YbAs YbAr Skip)eq_refl);exact Branch. }
rename B into More0.
destruct(YaG YbAt _ _ _ _ eq_refl More0)as(after&Pay&Tail).
assert(Fields:forall off,eval start(YxT off)=eval s(YxT off)).
{ apply YbA9;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(ZeroA:Ya start access_key(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(ZeroB:Ya start YbAj(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Priced:exists ws,YbAu s ws/\Ya mid access_key(n2w(YbAo ws)) /\Ya mid YbAj(n2w(YbAp ws))).
{ pose proof Branch as Test;rewrite evaluate_eqn in Test;cbn[evaluate_body YbAs eval]in Test;fold(eval start(YxT 0))in Test.
destruct(eval start(YxT 0))as[[[tag]| |]|]eqn:Tag;try discriminate Test.
cbn[ValWord asm.word_cmp]in Test;destruct(bool_decide(tag=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;subst tag;change(evaluate(Skip,start)=(None,mid))in Test;rewrite evaluate_eqn in Test;injection Test as<-.
exists[];split;[left;split;[reflexivity|rewrite<-Fields;exact Tag]|split;assumption].
- change(evaluate(YbAr,start)=(None,mid))in Test;destruct(YbAv start mid M ZeroA ZeroB Test)as(p&n&ws&P&Nn&Rows&Raw&Tok).
exists ws;split;[right;exists p,n;rewrite<-!Fields;auto|auto]. }
destruct Priced as(ws&Receipt&Raw&Tok).
pose proof Pay as Paid;destruct(Yc5 _ _ _ _ Pay)as(v&V& ->);cbn[eval OPT_MMAP]in V;rewrite Raw,Tok in V.
change(Some(ValWord(n2w(YbAo ws)+(n2w(YbAp ws)*n2w 16+n2w 0))%w)=Some v)in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w,N.mul_comm in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last& [= <-] &End&_).
eexists ws,_,last;split;[exact Receipt|split;[|split;[|split;[exact End|]]]].
- rewrite access_segment_shape;unfold start in*.
eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply Yxi;[reflexivity|exact Branch|];eapply Yxi;[reflexivity|exact Paid|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity.
- rewrite access_segment_shape.
eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Paid)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Branch)].
unfold start;eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[apply reached_root|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
- split;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tok||reflexivity.
Qed.
Lemma YbAy {F} mark q(u:state 64 F)p s:caller_path mark q u p s ->forall v,caller_path mark q v p s ->u=v.
Proof.
induction 1;intros v0 Path;inversion Path;subst;try congruence;apply IHcaller_path;repeat match goal with|A:eval ?s ?e=Some ?x,B:eval ?s ?e=Some ?y|- _=>rewrite A in B;injection B as<- |A:evaluate(?p,?s)=(?r,?x),B:evaluate(?p,?s)=(?r,?y) |- _=>rewrite A in B;injection B as<- end;try assumption.
unfold entry_call in*.
repeat match goal with H:exists _,_|- _=>destruct H as(? & ? & ? & ?)end.
repeat match goal with|A:OPT_MMAP ?f ?es=Some ?x,B:OPT_MMAP ?f ?es=Some ?y|- _=>rewrite A in B;injection B as<- |A:lookup_code ?c ?f ?vs=Some _,B:lookup_code ?c ?f ?vs=Some _|- _=>rewrite A in B;injection B as<- <- ?Hsh|A:evaluate(?p,?s)=(Some(panSem.Return ?x),?u),B:evaluate(?p,?s)=(Some(panSem.Return ?y),?z) |- _=>rewrite A in B;injection B as<- <- end;assumption.
Qed.
Lemma YbAz p j:Ymu p(n2w(j+1))=(Ymu p(n2w j)+n2w 24)%w.
Proof. unfold Ymu;rewrite<-word_add_n2w;stack_removeProof.wring. Qed.
Lemma YbB0 m p limit j ws:counted_rows m p limit j ws ->list.LENGTH ws<=Yye(Ymu p(n2w j))24.
Proof.
induction 1;[apply N.le_0_l|];cbn[list.LENGTH];rewrite YbAz in IHcounted_rows.
pose proof(Ya26(Ymu p(n2w j))24 ltac:(split;reflexivity||discriminate)H0);lia.
Qed.
Lemma YbB1 {F} (s:state 64 F)ws:YbAu s ws ->list.LENGTH ws<=Yko 24.
Proof.
intros[(-> &_)|(p&n&_&_&Rows)];[apply N.le_0_l|].
pose proof(YbB0 _ _ _ _ _ Rows)as H;eapply N.le_trans;[exact H|].
unfold Yko,Yye;apply N.le_trans with((heapEnd-sourceBase+(24-1))/24);[apply N.Div0.div_le_mono;lia|lia].
Qed.
End QWx.
Module Qa7V.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaN.
Open Scope N_scope.
Import QaM.
Lemma YbB2 {F} mark keys p target:prefix_target mark keys p=Some target ->forall(root:prog 64) (start s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->exists u last,caller_path mark target u p s/\ reached root start target u/\ YCO keys s u/\ evaluate(target,u)=(None,last).
Proof.
induction p;intros Q root start st t Reach E;cbn[prefix_target]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[injection Q as<-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption||reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ R Tail)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+discriminate E.
+pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ R E)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply Yxi;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(Ybg _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as ->_.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ R Tail)as(u&last&Path&Target&Slots&Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.
End Qa7V.
Module Q5X.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak Qa5 Qda QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ Qfj QQ QfX Qbq Qbb QhC.
Import Parameters SourceSemantics.
Import QjB QVa QNJ Qad Qax Qdh Qij Qa4 ProtectedGlobal Qbq.
Definition heap_key:=strlit "heap_ptr".
Definition YbB3:=strlit "slots".
Definition YZw:exp 64:=RField 1(Var Local YbB3).
Definition YbB4:exp 64:=Panop Mul[YZw;Const(n2w 32)].
Definition key_tail:=match find_binding(strlit "keys")YBB with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition YbB5:=DecCall(strlit "keys")One(strlit "alloc")[YbB4]key_tail.
Definition copy_keys:=While(Cmp asm.Lower(loc "j")YZw)YadK.
Definition YbB6:=match key_tail with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Example keys_shape:key_tail=Dec(strlit "j")One(Const(n2w 0))(Seq copy_keys YbB6).
Proof. reflexivity. Qed.
Definition YbB7:=map strlit["trap_with";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_alloc";"scratch_mark";"scratch_release";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"tx_fixed_bytes";"memcpy"].
Definition YbB8:=fold_left(check_name heap_key)YbB7 FEMPTY.
Lemma YbB9 {F}:@global_env heap_key F(enabled YbB8).
Proof. unfold YbB8;apply(Yp4(check_name heap_key)(fun tab=>@global_env heap_key F(enabled tab)));[apply YbAi|intros f Bad;discriminate Bad]. Qed.
Example keys_keep_heap:call_global_check heap_key(enabled YbB8)key_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbBA {F} (s t:state 64 F)count:mapped s ->eval s YZw=Some(ValWord count) ->evaluate(key_tail,s)=(None,t) ->w2n count<=Yko 16.
Proof.
intros M Nn E;rewrite keys_shape in E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u& [= <-] &Body&_).
destruct(Ya5 _ _ _ _ Body)as(z&Loop&_).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s)in*.
assert(I:Ya start(strlit "j")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Count:eval start YZw=Some(ValWord count))by(unfold YZw,start in*;cbn[eval set_var set_locals locals]in*;rewrite FLOOKUP_UPDATE;exact Nn).
pose proof(Yb9j YbB3(strlit "j")YadK start z(n2w 0)count eq_refl eq_refl eq_refl YadQ M I Count Loop)as Bound.
change(w2n(n2w 0:word 64))with 0 in Bound;unfold Yb9i in Bound;unfold Yko.
destruct(eval start(Yo YbB3(strlit "j")))as[[[w]| |]|];try lia;unfold Yye in Bound;rewrite N.add_0_l in Bound;apply(N.le_trans _ _ _ Bound),N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Theorem YbBB {F} (s t:state 64 F):mapped s ->evaluate(YbB5,s)=(None,t) ->exists count old next,eval s YZw=Some(ValWord count) /\w2n count<=Yko 16/\ FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\ w2n next<=w2n Yy/\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M E;destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&L&Call&Body& ->).
cbn[YbB4 OPT_MMAP eval]in Args;fold(eval s YZw)in Args;destruct(eval s YZw)as[[[count]| |]|]eqn:Count;try discriminate Args;injection Args as<-.
pose proof(proj1 M)as C;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 child mid _ val C Size Call)as(old&At&Room&Limit& -> &Mem&G).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Ms:mapped start)by exact(YI _ child _ _ Call M).
assert(Nn:eval start YZw=Some(ValWord count)).
{ unfold YZw,start in*;cbn[eval set_var set_locals locals]in Count|- *;rewrite FLOOKUP_UPDATE;exact Count. }
pose proof(YbBA _ _ _ Ms Nn Body)as Cap.
pose proof(YbU heap_key _(@YbB9 F)key_tail keys_keep_heap start last _(proj1 Ms)Body)as Kept.
exists count,old,(Yac old(count*n2w 32)%w);split;[reflexivity|split;[exact Cap|split;[exact At|split;[|split;[exact Limit|]]]]].
- change(FLOOKUP(globals last)heap_key=Some(ValWord(Yac old(count*n2w 32)%w)));rewrite Kept;change(FLOOKUP(globals mid)heap_key=Some(ValWord(Yac old(count*n2w 32)%w)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intro Ok;specialize(Room Ok);unfold word_mul in Room;rewrite w2n_n2w in Room;change(w2n(n2w 32:word 64))with 32 in Room.
rewrite N.mod_small in Room by(change(w2n count<=1944059872)in Cap;change(w2n count*32<2^64);lia);rewrite N.mul_comm;exact Room.
Qed.
Import QWx QaK QaO.
Lemma YbBC {F} (a b:state 64 F):FLOOKUP(locals a)YbB3=FLOOKUP(locals b)YbB3 ->eval a YZw=eval b YZw.
Proof. intro G;cbn[YZw eval];rewrite G;reflexivity. Qed.
Lemma YbBD {F} (s t:state 64 F)p i count:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->eval s YZw=Some(ValWord count) ->evaluate(YbB6,s)=(None,t) ->memory t(Ymu p i)=panSem.Word count.
Proof.
intros P I Count E;destruct(Yd3 _ _ _ _ _ _ E)as(addr&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some addr)in A;rewrite(Yvy _ _ _ _ _ _ P I)in A;injection A as<-.
destruct(Ya5 _ _ _ _ Rest)as(u&W&T);destruct(Ya5 _ _ _ _ T)as(v&X&Remaining).
destruct(Ya5 _ _ _ _ Remaining)as(z&Y&End).
assert(Loc:forall key,FLOOKUP(locals v)key=FLOOKUP(locals(set_var(strlit "rec")(ValWord(Yg1 p i 24))s))key)by(intro key;rewrite(proj1(Ybr _ _ _ _ X)),(proj1(Ybr _ _ _ _ W));reflexivity).
assert(Ptr:Ya v(strlit "rec")(Yg1 p i 24))by(unfold Ya;rewrite Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Value:eval v YZw=Some(ValWord count))by(rewrite(YbBC v s ltac:(rewrite Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _(n2w 16)Ptr)Value Y)as(_&Write&_).
destruct(Yc5 _ _ _ _ End)as(new&_& ->).
unfold Yg1 in Write;rewrite<-WORD_ADD_ASSOC in Write;exact Write.
Qed.
Theorem YbBE {F} (s t:state 64 F)p i:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->evaluate(YbB5,s)=(None,t) ->exists count old next,eval s YZw=Some(ValWord count) /\memory t(Ymu p i)=panSem.Word count/\w2n count<=Yko 16/\ FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\ w2n next<=w2n Yy/\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(YbBB _ _ M E)as(count&old&next&Count&Cap&At&Final&Limit&Debit).
exists count,old,next;split;[exact Count|split;[|auto]].
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&_&_&_&Body& ->).
rewrite keys_shape in Body;destruct(Yd3 _ _ _ _ _ _ Body)as(j&u&_&More& ->).
destruct(Ya5 _ _ _ _ More)as(z&Loop&End).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Same:forall k,k<>strlit "j" ->k<>strlit "keys" ->QaN.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k J K Frame;rewrite(QaN.Ybg k copy_keys Frame _ _ _ Loop Logic.I).
unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);[congruence|];destruct(decide _);congruence. }
apply(YbBD z u p i count);try exact End.
- unfold Ya;rewrite(Same(strlit "recs")ltac:(discriminate)ltac:(discriminate)eq_refl);exact P.
- unfold Ya;rewrite(Same(strlit "i")ltac:(discriminate)ltac:(discriminate)eq_refl);exact I.
- rewrite(YbBC z s(Same YbB3 ltac:(discriminate)ltac:(discriminate)eq_refl));exact Count.
Qed.
Import Qa7V.
Example key_row_path:prefix_target(YfK "keys")[strlit "recs";strlit "i"]YBB=Some YbB5.
Proof. reflexivity. Qed.
Theorem YbBF {F} (s t:state 64 F)p i:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->evaluate(YBB,s)=(None,t) ->exists at_keys count old next,caller_path(YfK "keys")YbB5 at_keys YBB s/\ eval at_keys YZw=Some(ValWord count) /\memory t(Ymu p i)=panSem.Word count/\ w2n count<=Yko 16/\FLOOKUP(globals at_keys)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\ w2n next<=w2n Yy/\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(YbB2 _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k&last&Path&R&Slots&Body).
assert(Mk:mapped k)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
assert(Pk:Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
destruct(YbBE _ _ _ _ Mk Pk Ik Body)as(count&old&next&Count&Cell&Bound&At&End&Limit&Debit).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(exit&Exit&MG);rewrite E in Exit;injection Exit as<-.
pose proof(f_equal fst MG)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd MG)as G;change(globals t=globals last)in G.
exists k,count,old,next;rewrite Mem,G;repeat split;try assumption.
Qed.
End Q5X.
Module Qa7W.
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
Import QN QT QY.
Open Scope N_scope.
Import QeM QHB Qiv Qa1 QU QaM Qak Qa5 QJ QBe.
Local Opaque evaluate Yi.
Import QbC QaZ QaB Q6M Q6N Qfj Q3N Qaa QQ QfX Qaj Qdb Qs0 Qbq Qbb QWx.
Definition YbBG n:=2*((n+31)/32).
Lemma YbBH {F} (s:state 64 F)n v:Ya s(strlit "data_n")n ->w2n n<=Yko 1 ->eval s YbAP=Some v ->exists w,v=ValWord w/\w2n w=YbBG(w2n n).
Proof.
intros Nn Cap V;cbn[YbAP eval OPT_MMAP option.OPTION_BIND]in V;rewrite(Ybj _ _ _ _ Nn)in V.
change(Some(ValWord(n2w 2*word_lsr(n+n2w 31)5)%w)=Some v)in V;injection V as<-.
eexists;split;[reflexivity|];unfold word_mul;rewrite w2n_n2w,w2n_lsr,Yq.
- change((2*((w2n n+31)/32))mod(2^64)=2*((w2n n+31)/32));apply N.mod_small;change(w2n n<=31104957929)in Cap;lia.
- change(w2n n<=31104957929)in Cap;change(w2n n+31<2^64);lia.
Qed.
Lemma YbBI {F} (s t:state 64 F)n:Ya s(strlit "data_n")n ->w2n n<=Yko 1 ->Ya s init_code(n2w 0) ->evaluate(recipient_choice,s)=(None,t) ->exists i,Ya t init_code i/\ w2n i<=YbBG(w2n n).
Proof.
intros Nn Cap Zero E.
change(evaluate(If recipient_test(Seq(Assign Local recipient(Const(n2w 12000)))(Assign Local init_code YbAP))YbAN,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(Ya5 _ _ _ _ E)as(m&A&B).
assert(Nm:Ya m(strlit "data_n")n)by(unfold Ya;rewrite(QaN.Ybg(strlit "data_n") (Assign Local recipient(Const(n2w 12000)))eq_refl _ _ _ A Logic.I);exact Nn).
destruct(Yc5 _ _ _ _ B)as(v&Val& ->).
destruct(YbBH _ _ _ Nm Cap Val)as(i& -> &Cost).
exists i;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
- exists(n2w 0);split;[unfold Ya;rewrite(QaN.Ybg init_code YbAN eq_refl _ _ _ E Logic.I);exact Zero|apply N.le_0_l].
Qed.
Definition dkey:=strlit "data_cost".
Definition nkey:=strlit "data_n".
Definition YbBJ:=[recipient;init_code;dkey;nkey].
Definition YbBK {F} (s:state 64 F)n d r i:=Ya s nkey n/\Ya s dkey d/\Ya s recipient r/\Ya s init_code i/\ w2n n<=Yko 1/\w2n d<=16*w2n n/\w2n r<=12000/\w2n i<=YbBG(w2n n).
Lemma YbBL {F} (a b:state 64 F)n d r i:YCO YbBJ a b ->YbBK a n d r i ->YbBK b n d r i.
Proof.
intros S(Nn&D&R&I&Rest);unfold YbBK,Ya;rewrite(S nkey ltac:(cbv[YbBJ];right;right;right;left;reflexivity)),(S dkey ltac:(cbv[YbBJ];right;right;left;reflexivity)),(S recipient(or_introl eq_refl)),(S init_code(or_intror(or_introl eq_refl)));auto.
Qed.
Example data_recipient_path:prefix_target(Yaeu "recipient_regular_gas")[nkey;dkey;tx_key]YbAL=Some recipient_site.
Proof. reflexivity. Qed.
Local Lemma YbBM {F} mark p q(s t u last:state 64 F)ret:code s=Yi ->code u=Yi ->YmY YaMe p=true ->YmY YaMe q=true ->caller_path mark q u p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->evaluate(q,u)=(Some(panSem.Return ret),last) ->Yx u=Yx s.
Proof.
intros C Cu P Q Path E Tail;destruct(YsJ _ _ _ _ _ Path _ _ Tail)as(z&Z&Same);rewrite E in Z;injection Z as<-.
assert(Env:@read_env F YaMe)by exact(Yp4 YaEq(@read_env F) (@YaEr F)_ _(@Yh3 F)).
rewrite<-(YgH _ Env q Q _ _ _ Cu Tail),<-Same;exact(YgH _ Env p P _ _ _ C E).
Qed.
Theorem YbBN {F} (s t:state 64 F)ret:mapped s ->evaluate(Yanz,s)=(Some(panSem.Return ret),t) ->exists after last n d r i,reached Yanz s YbAO after/\evaluate(YbAO,after)=(Some(panSem.Return ret),last) /\FLOOKUP(locals after)tx_key=FLOOKUP(locals s)tx_key/\Yx after=Yx s/\YbBK after n d r i.
Proof.
intros M Run;destruct(YbAM _ _ _ M Run)as(a&z&d&n&R&A&TxA&MemA&Nn&Cap&D&Cost).
destruct(Yhh _ _ _ _ data_recipient_path _ _ _ _ _ R A)as(entry&fin&Path&At&Slots&Site).
destruct(returned_decl _ _ _ _ _ _ _ Site)as(v&mid& [= <-] &B&_).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last& [= <-] &Body&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(YaG recipient_choice YbAO start last ret eq_refl Body)as(after&Charge&Tail).
assert(R0:Ya start recipient(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya start init_code(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N0:Ya start nkey n)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Slots nkey(or_introl eq_refl));exact Nn).
assert(D0:Ya start dkey d)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Slots dkey(or_intror(or_introl eq_refl)));exact D).
destruct(YbAS _ _ R0 I0 Charge)as(r&_i&Rec&_&Small&_).
destruct(YbBI _ _ _ N0 Cap I0 Charge)as(i&Init&Ceil).
exists after,last,n,d,r,i;split.
- eapply reached_child;[|apply seq_right_run,Charge].
eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[exact At|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
- split;[exact Tail|].
split;[unfold start in*;rewrite(QaN.Ybg tx_key recipient_choice eq_refl _ _ _ Charge Logic.I);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,(Slots tx_key(or_intror(or_intror(or_introl eq_refl))));exact TxA|].
assert(Ca:code a=Yi)by(rewrite(YlT _ _ _ _ R);exact(proj1 M)).
assert(Ce:code entry=Yi)by(rewrite(YlT _ _ _ _ At);exact(proj1 M)).
pose proof(YbBM _ YbAL recipient_site a z entry fin ret Ca Ce ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Path A Site)as MemE.
assert(Env:@read_env F YaMe)by exact(Yp4 YaEq(@read_env F) (@YaEr F)_ _(@Yh3 F)).
split;[rewrite(YgH _ Env recipient_choice ltac:(vm_compute;reflexivity)start after _ Ce Charge);exact(eq_trans MemE MemA)|].
unfold YbBK,Ya;rewrite(QaN.Ybg nkey recipient_choice eq_refl _ _ _ Charge Logic.I),(QaN.Ybg dkey recipient_choice eq_refl _ _ _ Charge Logic.I);repeat split;assumption.
Qed.
Definition YbBO:=tx_key::YbBJ.
Example fees_after_recipient:prefix_target fee_mark YbBO YbAO=Some YbA7.
Proof. reflexivity. Qed.
Example priced_base:prefix_target(Yaeu "base_regular_gas")(strlit "auth_regular_gas"::YbBJ)YbA6=Some Yao0.
Proof. reflexivity. Qed.
Definition YbBP:=24000+YbBG(Yko 1)+16*Yko 1.
Example fixed_terms_value:YbBP=499623410736.
Proof. vm_compute;reflexivity. Qed.
Lemma YbBQ {F} (s:state 64 F)n d r i:YbBK s n d r i ->12000+w2n r+w2n i+w2n d<=YbBP.
Proof.
intros(_&_&_&_&Size&D&R&I);unfold YbBP,YbBG in*.
pose proof(N.Div0.div_le_mono(w2n n+31)(Yko 1+31)32 ltac:(lia));lia.
Qed.
Theorem YbBR {F} (s t:state 64 F)ret count:mapped s ->evaluate(Yanz,s)=(Some(panSem.Return ret),t) ->eval s(YxT 0)=Some(ValWord(n2w 4)) ->eval s(YxT 280)=Some(ValWord count) ->exists charge u last n d r i ws,reached Yanz s YbA7 charge/\reached YbA7 charge Yao0 u/\ evaluate(Yao0,u)=(Some(panSem.Return ret),last) /\YbBK u n d r i/\ Ya u(strlit "auth_regular_gas")(n2w 7816*count)%w/\YbAu s ws/\Ya u access_key(n2w(access_price ws)).
Proof.
intros M E Tag Count;destruct(YbBN _ _ _ M E)as(a&z&n&d&r&i&R&Seg&TxA&Ma&Prices).
destruct(Yhh _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge&last&Path&Rc&Slots&Work).
assert(Ca:code a=Yi)by(rewrite(YlT _ _ _ _ R);apply M).
assert(Cc:code charge=Yi)by(rewrite(YlT _ _ _ _ Rc);apply M).
pose proof(YbBM _ YbAO YbA7 _ _ _ _ _ Ca Cc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Path Seg Work)as Mc.
pose proof(YbA9 charge s(eq_trans(Slots tx_key(or_introl eq_refl))TxA) (eq_trans Mc Ma) (YbH _ _ _ _ Rc))as Fresh.
destruct(YaG YbA4 YbA6 charge last ret eq_refl Work)as(mid&B&Tail).
pose proof(YbA5 _ _ count(eq_trans(Fresh 0)Tag) (eq_trans(Fresh 280)Count)B)as Auth.
assert(Rm:reached YbA7 charge YbA6 mid)by(eapply reached_child;[apply reached_root|apply seq_right_run,B]).
destruct(Yhh _ _ _ _ priced_base _ _ _ _ _ Rm Tail)as(u&fin&BasePath&U&Kept&End).
destruct(YbAx a z ret ltac:(split;[exact Ca|rewrite(YbH _ _ _ _ R);exact(proj2 M)])Seg)as(ws&q&fin2&Receipt&Qpath&_&_&Access&_).
pose proof(YbAy _ _ _ _ _ Qpath _ Path)as ->.
exists charge,u,fin,n,d,r,i,ws;split;[exact Rc|split;[exact U|split;[exact End|split]]].
- eapply YbBL;[|exact Prices];intros key K;rewrite(Kept key(or_intror K)),<-(Slots key(or_intror K)).
cbn[YbBJ List.In]in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with|- FLOOKUP _ ?k=_=>exact(QaN.Ybg k YbA4 eq_refl _ _ _ B Logic.I)end.
- split;[unfold Ya;rewrite(Kept _(or_introl eq_refl));exact Auth|].
assert(Fa:forall off,eval a(YxT off)=eval s(YxT off))by(apply YbA9;[exact TxA|exact Ma|exact(YbH _ _ _ _ R)]).
split;[unfold YbAu in*;destruct Receipt as[(-> &Tag0)|(p&k&Addr&Nn&Rows)];[left;rewrite<-Fa;auto|right;exists p,k;rewrite<-!Fa;split;[exact Addr|split;[exact Nn|]];pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite<-Mem;exact Rows]|].
assert(K:prefix_target(Yaeu "base_regular_gas")[access_key]YbA6=Some Yao0)by reflexivity.
destruct(Yhh _ _ _ _ K _ _ _ _ _ Rm Tail)as(u2&fin2' &Path2&_&KeepA&_).
unfold Ya;rewrite<-(YbAy _ _ _ _ _ Path2 _ BasePath),(KeepA _(or_introl eq_refl)),(QaN.Ybg access_key YbA4 eq_refl _ _ _ B Logic.I);exact Access.
Qed.
Import Qa7U.
Theorem YbBS {F} (s t:state 64 F)ret count:mapped s ->evaluate(Yao8,s)=(Some(panSem.Return ret),t) ->eval s(YxT 0)=Some(ValWord(n2w 4)) ->eval s(YxT 280)=Some(ValWord count) ->exists charge u,reached Yao8 s YbA7 charge/\reached YbA7 charge Yao0 u/\ exists ws,YbAu s ws/\Ya u access_key(n2w(access_price ws)) /\ exists gas,eval s(YxT 144)=Some(ValWord gas) /\ (YbBP+access_price ws+7816*w2n count<dimword 64 ->12000+access_price ws+7816*w2n count<=N.min(w2n gas)16777216).
Proof.
intros M Run Tag Count;pose proof(proj1 M)as C;destruct(YaMi _ _ _ C Run)as(gas&regular&floor&Gas&R&_&Cap&_).
destruct(Yz3 _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&sh&val&mid&end_&Args&L&Site&Calc&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some([(strlit "tx",One);(strlit "sender",One)],(Yanz,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D L)as ->.
set(child:=set_locals ls(dec_clock s))in*.
pose proof(YbA8 s _ _ _ _ _ _ _ Args D C L)as Parm.
assert(Fresh:forall off,eval child(YxT off)=eval s(YxT off))by(apply YbA9;[exact Parm|reflexivity|reflexivity]).
destruct(YbBR child mid val count M Calc(eq_trans(Fresh 0)Tag)(eq_trans(Fresh 280)Count))as(charge&u&z&n&data&recipient&init&ws&Charge&U&Body&Prices&Fee&Receipt&Acc).
destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(v&fin&_&Slots&End).
apply Yvs in End;change(FLOOKUP(locals v)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as Eq.
exists charge,u;split;[exact(reached_trans _ _ _ _ _ _ Site Charge)|split;[exact U|]].
pose proof(YbBQ _ _ _ _ _ Prices)as Small.
destruct Prices as(_&Data&Rec&Init&_).
exists ws;split;[exact Receipt|| (unfold YbAu in*;destruct Receipt as[(-> &Z)|(p&k&P&K&Rows)];[left;rewrite<-Fresh;auto|right;exists p,k;rewrite<-!Fresh;auto])|split;[exact Acc|exists gas;split;[exact Gas|intro Fits]]].
set(access:=n2w(access_price ws):word 64)in*;assert(Access:w2n access=access_price ws)by(unfold access;rewrite w2n_n2w;apply N.mod_small;lia).
assert(Room:12000+w2n recipient+w2n init+w2n data+w2n access+7816*w2n count<dimword 64)by lia.
destruct(YbA3 _ _ _ _ _ _ _ _ Rec Init Data Acc Fee Body)as(fl&Val).
rewrite Eq,R in Val;unfold YaMh in Val;injection Val as Reg _.
clear -Reg Cap Room Access. subst regular. unfold word_add,word_mul in Cap. rewrite !w2n_n2w in Cap.
change(12000 mod dimword 64)with 12000 in Cap. change(7816 mod dimword 64)with 7816 in Cap.
rewrite(N.mod_small(7816*w2n count)_)in Cap by(clear -Room;lia).
rewrite(N.mod_small(12000+w2n recipient)_)in Cap by(clear -Room;lia).
rewrite(N.mod_small(w2n access+7816*w2n count)_)in Cap by(clear -Room;lia).
rewrite(N.mod_small(w2n data+(w2n access+7816*w2n count))_)in Cap by(clear -Room;lia).
rewrite(N.mod_small(w2n init+(w2n data+(w2n access+7816*w2n count)))_)in Cap by(clear -Room;lia).
rewrite N.mod_small in Cap by(clear -Room;lia). lia.
Qed.
End Qa7W.
Module Q7j.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import Qaa QQ.
Import Parameters SourceSemantics.
Import QjB QVa Qdo Qad Qax Qij Qa4 ProtectedGlobal.
Import Q5X.
Definition heap_at {F} (s:state 64 F)p:=FLOOKUP(globals s)heap_key=Some(ValWord p) /\w2n p<=w2n Yy.
Definition YbBT {F} (s t:state 64 F):=forall p,heap_at s p ->exists q,heap_at t q/\w2n p<=w2n q.
Lemma heap_kept {F} (s t:state 64 F):FLOOKUP(globals t)heap_key=FLOOKUP(globals s)heap_key ->YbBT s t.
Proof. intros G p(P&Limit);exists p;split;[split;[rewrite G;exact P|exact Limit]|lia]. Qed.
Lemma YbBU {F} (s u t:state 64 F):YbBT s u ->YbBT u t ->YbBT s t.
Proof. intros A B p P;destruct(A _ P)as(q&Q&L);destruct(B _ Q)as(r&R&H);exists r;split;[exact R|lia]. Qed.
Definition YbBV:=match Yh guestFn_rlp_list_to_slices with DecCall _ _ _ _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YbBW:=check_name heap_key YbB8(strlit "rlp_item_total_unchecked").
Lemma YbBX {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return ret),t) ->YbBT s t.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Body& ->).
assert(Keep:enabled YbB8(strlit "rlp_list_count")=true)by(vm_compute;reflexivity).
rewrite C in L;pose proof(YbB9 _ Keep _ _ _ _ L(set_locals ls(dec_clock s))mid _ C Call)as G.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(argv&pc' &ls' &sh' &result&done_&finish&Args' &L' &Alloc&Tail& ->).
cbn[OPT_MMAP eval]in Args';unfold bound in Args';cbn[set_var set_locals locals]in Args';rewrite FLOOKUP_UPDATE in Args';destruct v as[[w]| |];try discriminate Args';injection Args' as<-.
unfold lookup_code in L';rewrite Cb,Yey in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(w*n2w 16)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 child done_ _ _ Cb Size Alloc)as(old&Read&Room&Lim&Val&Mem&Saved).
lazymatch type of Tail with evaluate(_,?st)=_=>set(post:=st)in*end.
assert(Env:@global_env heap_key F(enabled YbBW))by(apply YbAi,YbB9).
pose proof(YbU heap_key _ Env YbBV ltac:(vm_compute;reflexivity)post finish _(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cb)Tail)as Finish.
intros p(Hp&Ok);change(FLOOKUP(globals mid)heap_key=Some(ValWord old))in Read.
change(FLOOKUP(globals mid)heap_key=FLOOKUP(globals s)heap_key)in G;rewrite G,Hp in Read;injection Read as<-.
exists(Yac p(w*n2w 16)%w);split;[split;[|exact Lim]|specialize(Room Ok);lia].
change(FLOOKUP(globals finish)heap_key=Some(ValWord(Yac p(w*n2w 16)%w)));rewrite Finish.
change(FLOOKUP(globals done_)heap_key=Some(ValWord(Yac p(w*n2w 16)%w)));rewrite Saved,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition row_readers:=check_name heap_key YbB8(strlit "tx_list_item").
Definition YbBY:=strlit "rlp_list_to_slices".
Fixpoint heap_prefix(mark:prog 64->bool) (p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>heap_prefix mark q|Seq a b=>call_global_check heap_key(enabled row_readers)a&&heap_prefix mark b|DecCall _ _ f _ q=>(bool_decide(f=YbBY) ||enabled row_readers f) &&heap_prefix mark q|_=>false end.
Lemma YbBZ {F} mark q(v:state 64 F)p s:caller_path mark q v p s ->heap_prefix mark p=true ->code s=Yi ->YbBT s v.
Proof.
intro Path;induction Path;intros Hcheck C.
- apply heap_kept;reflexivity.
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;exact(IHPath Hcheck C).
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as[Safe Rest].
eapply YbBU;[apply heap_kept;exact(YbU heap_key _(YbAi _ _ _(@YbB9 F))a Safe s mid _ C H0)|].
exact(IHPath Rest(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as[Safe Rest].
destruct H0 as(vs&A&L&Clock).
assert(Grow:YbBT s mid).
{ apply Bool.orb_true_iff in Safe as[Is|Keep].
- apply bool_decide_spec in Is;subst f.
assert(Fn:FLOOKUP Yi YbBY=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(YbBX(set_locals ls(dec_clock s))mid _ C H1).
- rewrite C in L;apply heap_kept.
exact(YbAi _ _ _(@YbB9 F)_ Keep _ _ _ _ L(set_locals ls(dec_clock s))mid _ C H1). }
eapply YbBU;[exact Grow|exact(IHPath Rest(eq_trans(evaluate_code_invariant _ _ _ _ H1)C))].
Qed.
Example decoded_row_grows:heap_prefix(YfK "keys")YBB=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbBa {F} (s t:state 64 F)p i hp:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->heap_at s hp ->evaluate(YBB,s)=(None,t) ->exists count next,memory t(QWx.Ymu p i)=panSem.Word count/\heap_at t next/\w2n hp+32*w2n count<=w2n next.
Proof.
intros M P I Heap E;destruct(YbBF _ _ _ _ M P I E)as(k&count&old&next&Path&Read&Cell&Size&At&End&Limit&Debit).
destruct(YbBZ _ _ _ _ _ Path decoded_row_grows(proj1 M)hp Heap)as(q& (Q&Good) &Lower).
rewrite At in Q;injection Q as<-;specialize(Debit Good).
exists count,next;split;[exact Cell|split;[split;assumption|lia]].
Qed.
Import QWx.
Inductive decoded_rows {F} (p:word 64):state 64 F ->word 64->list N->state 64 F->Prop:= |rows_done s i:decoded_rows p s i[]s|row_written s i u w rest t:evaluate(YBB,dec_clock s)=(None,u) ->memory u(Ymu p i)=panSem.Word w ->decoded_rows p u(i+n2w 1)%w rest t ->decoded_rows p s i(w2n w::rest)t.
Theorem YbBb {F} (s t:state 64 F)p i hp:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->heap_at s hp ->forall n,eval s YBf=Some(ValWord n) ->w2n i<=w2n n ->evaluate(While YS3 YBB,s)=(None,t) ->exists ws next,decoded_rows p s i ws t/\heap_at t next/\w2n hp+32*slots ws<=w2n next/\ w2n i+list.LENGTH ws=w2n n.
Proof.
remember(clock s)as fuel;revert s t i hp Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i hp ->M P I Heap n Count Fits E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s YS3=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(unfold YS3;cbn[eval];rewrite I;fold(eval s YBf);rewrite Count;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as<-;exists[],hp;split;[constructor|split;[exact Heap|cbn[slots fold_right list.LENGTH];lia]]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YBB,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Ys8 YBB eq_refl _ _ _ Step)as Flow;destruct r;contradiction||discriminate E. }
destruct(YbBa(dec_clock s)u p i hp M P I Heap Step)as(count&mid&W&Hm&Debit).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "recs")YBB eq_refl _ _ _ Step Logic.I);exact P).
pose proof(YhI(strlit "i")YBB 1 eq_refl(dec_clock s)i I)as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;pose proof(w2n_lt n);lia).
assert(Cu:eval u YBf=Some(ValWord n))by(unfold YBf in*;cbn[eval]in Count|- *;rewrite(QaN.Ybg(strlit "lst")YBB eq_refl _ _ _ Step Logic.I);exact Count).
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w mid eq_refl(YI _(dec_clock s)_ _ Step M)Pu Next Hm n Cu ltac:(lia)E)as(ws&fin&Rows&Hf&Total&Nr).
exists(w2n count::ws),fin;split;[eapply row_written;eassumption|split;[exact Hf|split;[change(w2n hp+32*(w2n count+slots ws)<=w2n fin);lia|cbn[list.LENGTH];lia]]].
Qed.
Definition YbBc:=Yh guestFn_decode_access_list.
Definition access_loop:=While YS3 YBB.
Inductive row_prefix {F}:state 64 F->word 64->state 64 F->word 64->Prop:= |prefix_empty s i:row_prefix s i s i|prefix_write s i u j v:row_prefix s i u j ->evaluate(YBB,dec_clock u)=(None,v) ->row_prefix s i v(j+n2w 1)%w.
End Q7j.
Module Q6k.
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
Import Qam QN QT.
Open Scope N_scope.
Import Qiv Qa1 QaM Qak QJ.
Local Opaque evaluate Yi.
Import Qax Qaj Qdb.
Section ReturningFrame.
Context {F:Type} (allow:mlstring->bool) (reject:exp 64->bool) (selected:panSem.v 64->Prop).
Hypothesis Env:@read_env F allow.
Hypothesis Reject:forall e,reject e=true ->forall(s:state 64 F)v,eval s e=Some v ->~selected v.
Fixpoint returning_frame(p:prog 64):bool:=if YmY allow p then true else if all_returns reject p then true else match p with Seq a b=>YmY allow a&&returning_frame b|Dec _ _ _ b=>returning_frame b|_=>false end.
Lemma YbBd p:returning_frame p=true ->forall(s t:state 64 F)v,code s=Yi ->evaluate(p,s)=(Some(panSem.Return v),t) ->selected v ->Yx t=Yx s.
Proof.
induction p;cbn[returning_frame];intros Check st fin val C Run Sel;repeat match type of Check with context[if ?b then true else _]=>destruct b eqn:? in Check; [solve[eapply YgH;eassumption|exfalso;eapply(YPp reject(fun v=>~selected v)Reject);eassumption]|]end;try discriminate Check.
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&Body& ->);exact(IHp Check(set_var m v st)u val C Body Sel).
- apply Bool.andb_true_iff in Check as[A B];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:L.
+injection Run as -> ->;exact(YgH _ Env _ A _ _ _ C L).
+rewrite(IHp2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ L)C)Run Sel);exact(YgH _ Env _ A _ _ _ C L).
Qed.
End ReturningFrame.
Definition YbBe(e:exp 64):=match e with panLang.RStruct(Const w::_)=>bool_decide(w=n2w 1)|_=>false end.
Example scalar_item_check:returning_frame Ya8m YbBe(Yh guestFn_rlp_item)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbBf(v:panSem.v 64):=exists tail,v=panSem.RStruct(ValWord(n2w 1)::tail).
Local Lemma YbBg {F} e:YbBe e=true ->forall(s:state 64 F)v,eval s e=Some v ->YbBf v.
Proof.
destruct e;try discriminate;destruct l as[|h tl];try discriminate;destruct h;try discriminate.
cbn[YbBe];intro H;apply bool_decide_spec in H;subst;intros s v E.
cbn[eval OPT_MMAP option.OPTION_BIND]in E;destruct(OPT_MMAP(eval s)tl)as[vs|];[injection E as<-|discriminate E];exists vs;reflexivity.
Qed.
Lemma YbBh {F} (s t:state 64 F)v:code s=Yi ->evaluate(Yh guestFn_rlp_item,s)=(Some(panSem.Return v),t) -> ~YbBf v ->Yx t=Yx s.
Proof. apply(YbBd Ya8m YbBe(fun v=>~YbBf v)Ya8n);[intros e Q u w V No;apply No;exact(YbBg _ Q u _ V)|exact scalar_item_check]. Qed.
Definition scalar_tail:=match Yh guestFn_tx_scalar_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YbBi {F} (s t:state 64 F)out:code s=Yi ->evaluate(Yh guestFn_tx_scalar_item,s)=(Some(panSem.Return out),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YPm _ _ _ _ _ _ _ Body)as(Guard&_).
assert(No:~YbBf val).
{ intros(tail& ->);cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0<? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true)by(apply N.ltb_lt;unfold list.LENGTH;cbn[List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(YbBh(set_locals ls(dec_clock s))_ _ C Call No)as MG.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Pure:YmY no_reads scalar_tail=true)by reflexivity.
pose proof(YgH _(@Yh3 F)_ Pure start u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Finish.
exact(eq_trans Finish MG).
Qed.
End Q6k.
Module Q5z.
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
Import Qam QN QT.
Open Scope N_scope.
Import QeM Qa1 QU QaM Qak Qa5 Qda QJ.
Local Opaque evaluate Yi.
Import QaC QaZ Qfj Qaa QQ Qbb QhC.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QaK QgI Qiw Q0K Qf0 Qar QJP QaA QFs.
Lemma YbBj {F} (s t:state 64 F)arr i:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")i ->evaluate(YaAd,s)=(None,t) ->sourceBase<=w2n(Yg1 arr i 16)<heapEnd.
Proof.
intros M A I E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&mid&last&_&_&Call&Write&_).
lazymatch type of Write with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Write)as(u&First&_);destruct(Yvb _ _ _ _ First)as(value&V).
destruct(Yyk _ _ _ _ V)as(w& ->).
assert(Keep:forall k,k<>strlit "total" ->FLOOKUP(locals start)k=FLOOKUP(locals s)k)by(intros k Ne;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(A':Ya start(strlit "arr")arr)by(unfold Ya;rewrite Keep by discriminate;exact A).
assert(I':Ya start(strlit "i")i)by(unfold Ya;rewrite Keep by discriminate;exact I).
destruct(YbT _ _ _ _ _ _(Yvy _ _ _ _ _ 16 A' I')V First)as(Inside&_).
change(memaddrs mid(Yg1 arr i 16))in Inside.
rewrite(proj1(evaluate_invariants _ _ _ _ Call))in Inside;change(memaddrs s(Yg1 arr i 16))in Inside;rewrite(proj2 M)in Inside.
destruct(YDy _ Inside);lia.
Qed.
Lemma YbBk {F} (s t:state 64 F)arr i count:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")i ->Ya s(strlit "count")count ->evaluate(YaBa,s)=(None,t) ->w2n count<=w2n i+Yye(Yg1 arr i 16)16.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->M A I C E;unfold YaBa in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,I in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Ge];[|lia].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAd,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YaBZ YaAd eq_refl _ _ _ Step)as Flow;destruct r;contradiction||discriminate E. }
pose proof(YbBj(dec_clock s)u arr i M A I Step)as Valid.
destruct(YaGM(dec_clock s)u arr i(proj1 M)A I Step)as(_&Next&_).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaN.Ybg(strlit "arr")YaAd eq_refl _ _ _ Step Logic.I);exact A).
assert(Cu:Ya u(strlit "count")count)by(unfold Ya;rewrite(QaN.Ybg(strlit "count")YaAd eq_refl _ _ _ Step Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
pose proof(IH(clock u)ltac:(lia)u t _ eq_refl(YI _(dec_clock s)_ _ Step M)Au Next Cu E)as Bound.
rewrite Ya9f,N.mul_1_l in Bound;rewrite Yq in Bound by(pose proof(w2n_lt count);lia).
pose proof(Ya26(Yg1 arr i 16)16 ltac:(split;reflexivity||discriminate)Valid);lia.
Qed.
Definition YbBl:=Seq YaBa(panLang.Return(panLang.RStruct[loc "arr";loc "count"])).
Definition YbBm:=Dec(strlit "i")One(Const(n2w 0))(Dec(strlit "off")One(Const(n2w 0))YbBl).
Example writes_path:prefix_target(Yaeu "i") [] (Yh guestFn_rlp_list_to_slices)=Some YbBm.
Proof. reflexivity. Qed.
Lemma YbBn {F} (s t:state 64 F)arr count:mapped s ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return(panSem.RStruct[ValWord arr;ValWord count])),t) ->w2n count<=Yko 16.
Proof.
intros M E;destruct(checked_prefix _ _ _ _ writes_path _ _ _ _ _(reached_root _ s)E)as(b&fin&R&_&B).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&u& [= <-] &U&_).
destruct(returned_decl _ _ _ _ _ _ _ U)as(v&z& [= <-] &Both&_).
lazymatch type of Both with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdO _ _ _ _ _(YaCl _ YaAd eq_refl)Both)as(last&Loop&Ret).
apply Yvs in Ret;cbn[eval OPT_MMAP loc]in Ret.
destruct(FLOOKUP(locals last)(strlit "arr"))as[a|]eqn:A;[|discriminate Ret];destruct(FLOOKUP(locals last)(strlit "count"))as[n|]eqn:N;[|discriminate Ret];injection Ret as -> ->.
assert(Mb:mapped b)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(QaN.Ybg(strlit "arr")YaBa eq_refl _ _ _ Loop Logic.I)in A.
rewrite(QaN.Ybg(strlit "count")YaBa eq_refl _ _ _ Loop Logic.I)in N.
pose proof(YbBk entry last arr(n2w 0)count Mb A I N Loop)as Bound.
change(w2n(n2w 0:word 64))with 0 in Bound;rewrite N.add_0_l in Bound.
eapply N.le_trans;[exact Bound|];unfold Yye,Yko;apply N.le_trans with((heapEnd-sourceBase+(16-1))/16);[apply N.Div0.div_le_mono;lia|lia].
Qed.
Theorem YbBo {F} (s t:state 64 F)hp fp sp out:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count<=Yko 16/\YaGO s t hp fp sp(w2n count).
Proof.
intros M P O E;destruct(YaGP _ _ _ _ _ _ M P O E)as(count& -> &Frame).
pose proof(YbBn _ _ _ _ M E)as Size.
exists count;split;[reflexivity|split;[exact Size|apply Frame;change(w2n count<=1944059872)in Size;change(w2n count*16<2^64);lia]].
Qed.
End Q5z.
Module Q0t.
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
Import Qam QN QT.
Open Scope N_scope.
Import QU QaM Qak Qda QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ Qfj QQ Qaj Qdb QhC.
Import Parameters SourceSemantics.
Import QjB QVa Qdo Qad Qax ProtectedGlobal.
Import Q5X Q7j QWx Qa7 QaO QaK Q6k.
Lemma YbBp p j i off:w2n j<w2n i ->w2n i<=Yko 16 ->off<=16 ->Ymu p j<>(Yg1 p i 24+n2w off)%w.
Proof.
intros Lt Cap Off E;unfold Ymu,Yg1 in E.
replace j with(n2w(w2n j):word 64)in E by apply n2w_w2n.
replace i with(n2w(w2n i):word 64)in E by apply n2w_w2n.
rewrite<-WORD_ADD_ASSOC,!word_mul_n2w,!word_add_n2w in E.
change(Yko 16)with 1944059872 in Cap.
apply(proj1(YdI p(w2n j*24+16) (w2n i*24+off)ltac:(change(dimword 64)with(2^64);lia)ltac:(change(dimword 64)with(2^64);lia)))in E;lia.
Qed.
Lemma YbBq {F} (s t:state 64 F)p i cell addr keys count:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->Ya s(strlit "keys")keys ->eval s YZw=Some(ValWord count) -> (forall off,In off[0;8;16] ->cell<>(Yg1 p i 24+n2w off)%w) ->evaluate(YbB6,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros P I Address Keys Count Sep E;destruct(Yd3 _ _ _ _ _ _ E)as(base&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base)in A;rewrite(Yvy _ _ _ _ _ _ P I)in A;injection A as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Rest)as(u&First&T);destruct(Ya5 _ _ _ _ T)as(v&Second&Remaining).
destruct(Ya5 _ _ _ _ Remaining)as(z&Third&End).
assert(R:Ya start(strlit "rec")(Yg1 p i 24))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya start(strlit "addr")addr)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(Ybr _ _ _ _ First))as Lu;pose proof(proj1(Ybr _ _ _ _ Second))as Lv.
assert(Ru:Ya u(strlit "rec")(Yg1 p i 24))by(unfold Ya;rewrite Lu;exact R).
assert(Rv:Ya v(strlit "rec")(Yg1 p i 24))by(unfold Ya;rewrite Lv;exact Ru).
assert(K:Ya u(strlit "keys")keys)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v YZw=Some(ValWord count))by(rewrite(YbBC v s ltac:(rewrite Lv,Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbT _ _ _(loc "addr")_ addr(Ybj _ _ _(n2w 0)R)Addr First)as(_&_&F0).
destruct(YbT _ _ _(loc "keys")_ keys(Ybj _ _ _(n2w 8)Ru)K Second)as(_&_&F8).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _(n2w 16)Rv)Ct Third)as(_&_&F16).
destruct(Yc5 _ _ _ _ End)as(new&_& ->).
change(memory z cell=memory start cell).
rewrite F16,F8,F0;try reflexivity;apply Sep;cbn;auto.
Qed.
Theorem YbBr {F} (s t:state 64 F)out:code s=Yi ->evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return out),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YPm _ _ _ _ _ _ _ Body)as(Guard&_).
assert(No:~YbBf val).
{ intros(tail& ->);cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0<? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true)by(apply N.ltb_lt;unfold list.LENGTH;cbn[List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(YbBh(set_locals ls(dec_clock s))z _ C Call No)as Pure.
lazymatch type of Body with evaluate(?p,?st)=_=>pose proof(YgH _(@Yh3 F)p eq_refl st u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Tail end.
exact(eq_trans Tail Pure).
Qed.
Import Qr7 QaA Qbe.
Lemma YbBs {F} (s t:state 64 F)keys j a:code s=Yi ->Ya s(strlit "keys")keys ->Ya s(strlit "j")j ->w2n keys+32*w2n j+32<=dimword 64 ->w2n a+8<=w2n keys ->evaluate(YadK,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C Keys J Room Below E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YadN L)as ->.
pose proof(YbBr(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Body)as(u&Copy&Advance);destruct(Yc5 _ _ _ _ Advance)as(x&_& ->).
assert(K:Ya start(strlit "keys")keys)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(I:Ya start(strlit "j")j)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
assert(S:FLOOKUP(locals start)(strlit "k")=Some val)by(unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbP _ _ _ _ _ Copy Logic.I)as(args&fn&params&sh&rv&fin&Args&Look&Run&_& ->).
change(OPT_MMAP(eval start)[indexed_address(strlit "keys")(strlit "j")32;loc "k";Const(n2w 32)]=Some args)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite(Yvy _ _ _ _ _ 32 K I),S in Args;injection Args as<-.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Dst:Ya child(strlit "dst")(Yg1 keys j 32))by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya child(strlit "n")(n2w 32))by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Addr:w2n(Yg1 keys j 32)=w2n keys+32*w2n j).
{ unfold Yg1,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n j*32))by lia;rewrite N.mod_small by lia;lia. }
pose proof(YYC child fin _ 32 rv Dst N ltac:(vm_compute;reflexivity)ltac:(rewrite Addr;lia)Run a ltac:(left;rewrite Addr;lia))as Clean.
exact(eq_trans Clean(f_equal(fun mg=>fst mg a)Data)).
Qed.
Theorem YbBt {F} (s t:state 64 F)keys j count a:code s=Yi ->Ya s(strlit "keys")keys ->Ya s(strlit "j")j ->eval s YZw=Some(ValWord count) ->w2n keys+32*w2n count<=dimword 64 ->w2n a+8<=w2n keys ->evaluate(copy_keys,s)=(None,t) ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t j Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t j ->C K J Count Room Below E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite J in E;fold(eval s YZw)in E;rewrite Count in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n j)(w2n count))as[Lt|Ge];[|injection E as<-;reflexivity].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YadK,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(Ys8 YadK eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
pose proof(YbBs(dec_clock s)u keys j a C K J ltac:(lia)Below Step)as Here.
pose proof(YhI(strlit "j")YadK 1 eq_refl(dec_clock s)j J)as Next;rewrite Step in Next.
assert(Ku:Ya u(strlit "keys")keys)by(unfold Ya;rewrite(QaN.Ybg(strlit "keys")YadK eq_refl _ _ _ Step Logic.I);exact K).
assert(Cu:eval u YZw=Some(ValWord count))by(rewrite(YbBC u(dec_clock s) (QaN.Ybg YbB3 YadK eq_refl _ _ _ Step Logic.I));exact Count).
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
exact(eq_trans(IH(clock u)ltac:(lia)u t _ eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Ku Next Cu Room Below E)Here).
Qed.
Theorem YbBu {F} (s t:state 64 F)p i cell addr hp:mapped s ->heap_at s hp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr -> (forall off,In off[0;8;16] ->cell<>(Yg1 p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->evaluate(YbB5,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M(Hp&Good)P I Address Sep Below E.
destruct(YbBB _ _ M E)as(count&old&next&Count&SizeCap&At&End&Limit&Debit).
rewrite Hp in At;injection At as<-;specialize(Debit Good).
assert(Room:w2n hp+32*w2n count<=dimword 64)by(pose proof(w2n_lt next);lia).
destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YZw;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd8 child mid _ _(proj1 M)Size Call)as(base&Read&_&_& -> &Mem&_).
change(FLOOKUP(globals s)heap_key=Some(ValWord base))in Read;rewrite Hp in Read;injection Read as<-.
rewrite keys_shape in Body;destruct(Yd3 _ _ _ _ _ _ Body)as(v&u& [= <-] &Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Both)as(z&Loop&Finish).
assert(J0:Ya start(strlit "j")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya start(strlit "keys")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start YZw=Some(ValWord count))by(rewrite(YbBC start s ltac:(unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
pose proof(YbBt start z hp _ count _(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))K J0 Ns Room Below Loop)as Clean.
assert(Kept:forall k,QaN.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k)by(intros k Ok;exact(QaN.Ybg k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u cell=memory s cell);rewrite(YbBq z u p i cell addr hp count);try assumption.
- rewrite Clean;exact(f_equal(fun m=>m cell)Mem).
- unfold Ya;rewrite(Kept(strlit "recs")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold Ya;rewrite(Kept(strlit "i")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold Ya;rewrite(Kept(strlit "addr")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold Ya;rewrite(Kept(strlit "keys")eq_refl);exact K.
- rewrite(YbBC z start(Kept YbB3 eq_refl));exact Ns.
Qed.
End Q0t.
Module Qo0.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak Qa5 QJ.
Local Opaque evaluate Yi.
Import QaC QbC QaZ Qfj Qaa QQ QfX Qaj Qdb Qbb QhC.
Import Parameters SourceSemantics.
Import QjB QVa Qdo Qad ProtectedGlobal.
Import Q5X Q7j QWx Qa7 QaO QgI Qiw Qf0 Qar QaA Q5z Q0t QtU QbX.
Definition YbBv {F} (s t:state 64 F)a:=forall hp fp sp,YaH s hp fp sp ->YbD hp fp sp ->w2n a+8<=w2n hp ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Lemma YbBw {F} (s u t:state 64 F)a:YbBv s u a ->YbBv u t a ->YbBv s t a.
Proof.
intros A B hp fp sp Ptr Ok Low;destruct(A _ _ _ Ptr Ok Low)as(q&Q&O&Grow&Mem).
destruct(B _ _ _ Q O ltac:(lia))as(r&R&O' &Grow' &Mem');exists r;split;[exact R|split;[exact O'|split;[lia|congruence]]].
Qed.
Local Lemma YbBx {F} (s t:state 64 F)a:Yx t=Yx s ->YbBv s t a.
Proof.
intros G hp fp sp P O Low;unfold Yx in G;injection G as Mem G.
exists hp;split;[unfold YaH;rewrite G;exact P|split;[exact O|split;[lia|rewrite Mem;reflexivity]]].
Qed.
Lemma YbBy {F}:@frame_call F(strlit "tx_list_item").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_tx_list_item body];rlp_frame_effect(@Y0d F).
Qed.
Lemma YbBz {F}:@frame_call F(strlit "tx_fixed_bytes").
Proof.
apply(YaF6 _[(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One).
- exact YadN.
- unfold Yh;cbn[guestFn_tx_fixed_bytes body];rlp_frame_effect(@Y0d F).
Qed.
Definition prefix_callee f:=bool_decide(f=strlit "rlp_item" \/f=strlit "tx_fixed_bytes" \/f=strlit "tx_list_item" \/f=YbBY).
Lemma YbC0 {F} f(vs:list(panSem.v 64))pc ls sh(s t:state 64 F)v a:prefix_callee f=true ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->mapped s ->evaluate(pc,s)=(Some(panSem.Return v),t) ->YbBv s t a.
Proof.
intros Check L M E hp fp sp P O Low;unfold prefix_callee in Check;apply bool_decide_spec in Check.
destruct Check as[->|[->|[->| ->]]].
all:try solve[assert(Pre:QtU.framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]);first[pose proof(Y0d _ _ _ _ L s s t hp fp sp v Pre E)as Fm|pose proof(YbBz _ _ _ _ L s s t hp fp sp v Pre E)as Fm|pose proof(YbBy _ _ _ _ L s s t hp fp sp v Pre E)as Fm];destruct Fm as(_&_&Ptr& (_&_&Below) &_);exists hp;split;[exact Ptr|split;[exact O|split;[lia|apply Below;destruct O as(_&H&H' &_);lia]]]].
assert(Fn:FLOOKUP Yi YbBY=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YbBo _ _ _ _ _ _ M P O E)as(n&_&Cap&Room&Ptr&Ord& (_&_&Below) &_).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|apply Below;lia]]].
Qed.
Fixpoint prefix_protects(mark:prog 64->bool) (p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>prefix_protects mark q|Seq a b=>YmY no_reads a&&prefix_protects mark b|DecCall _ _ f _ q=>prefix_callee f&&prefix_protects mark q|_=>false end.
Lemma YbC1 {F} mark q(v:state 64 F)p s a:caller_path mark q v p s ->prefix_protects mark p=true ->mapped s ->YbBv s v a.
Proof.
intro Path;induction Path;intros Check M.
- apply YbBx;reflexivity.
- cbn[prefix_protects]in Check;rewrite H in Check;exact(IHPath Check M).
- cbn[prefix_protects]in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as(Safe&Rest).
apply(YbBw _ mid _ _);[apply YbBx;exact(YgH _(@Yh3 F)_ Safe _ _ _(proj1 M)H0)|exact(IHPath Rest(YI _ _ _ _ H0 M))].
- cbn[prefix_protects]in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as(Safe&Rest).
destruct H0 as(vs&Args&L&Cl);rewrite(proj1 M)in L.
apply(YbBw _ mid _ _);[exact(YbC0 _ _ _ _ _(set_locals ls(dec_clock s))mid _ _ Safe L M H1)|exact(IHPath Rest(YI _(set_locals ls(dec_clock s))_ _ H1 M))].
Qed.
Example key_prefix_frame:prefix_protects(YfK "keys")YBB=true.
Proof. reflexivity. Qed.
Fixpoint ends_with_word(mark:prog 64->bool)key known(p:prog 64):bool:=if mark p then known else match p with|Dec x sh _ q|DecCall x sh _ _ q=>ends_with_word mark key(if decide(x=key)then bool_decide(sh=One)else known)q|Seq a b=>ends_with_word mark key(known&&QaN.framed key a)b|_=>false end.
Lemma YbC2 {F} mark key q(v:state 64 F)p s:caller_path mark q v p s ->forall known,ends_with_word mark key known p=true ->(known=true ->exists w,Ya s key w) ->exists w,Ya v key w.
Proof.
intro Path;induction Path;intros known Check Prev;cbn[ends_with_word]in Check.
- destruct q;cbn[ends_with_word]in Check;rewrite H in Check;apply Prev,Check.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key))as[->|Ne].
+intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(YfI _ Sh)as(w& ->).
exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+intro Good;destruct(Prev Good)as(w&W);exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];intro Both;apply Bool.andb_true_iff in Both as(Good&Frame).
destruct(Prev Good)as(w&W);exists w;unfold Ya;rewrite(QaN.Ybg key a Frame _ _ _ H0 Logic.I);exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key))as[->|Ne].
+intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(YfI _ Sh)as(w& ->).
exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+intro Good;destruct(Prev Good)as(w&W);exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W.
Qed.
Example address_at_keys:ends_with_word(YfK "keys")(strlit "addr")false YBB=true.
Proof. change(bool_decide(One=One)=true);apply bool_decide_spec;reflexivity. Qed.
Import Qa7V.
Theorem YbC3 {F} (s t:state 64 F)hp fp sp p i cell:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i -> (forall off,In off[0;8;16] ->cell<>(Yg1 p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->evaluate(YBB,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M Ptr O P I Sep Low E;destruct(YbB2 _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k&last&Path&R&Slots&Body).
destruct(YbC1 _ _ _ _ _ _ Path key_prefix_frame M _ _ _ Ptr O Low)as(h&Pk&Ok&Grow&Clean).
destruct(YbC2 _ _ _ _ _ _ Path false address_at_keys ltac:(discriminate))as(addr&Addr).
assert(Mk:mapped k)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
assert(Heap:heap_at k h)by(split;[apply Pk|exact(proj1(proj2 Ok))]).
assert(Pk':Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
pose proof(YbBu k last p i cell addr h Mk Heap Pk' Ik Addr Sep ltac:(lia)Body)as Kept.
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(end_&Run&Mem);rewrite E in Run;injection Run as<-.
exact(eq_trans(f_equal(fun mg=>fst mg cell)Mem)(eq_trans Kept Clean)).
Qed.
Theorem YbC4 {F} (s t:state 64 F)hp fp sp p i j:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->w2n j<w2n i ->w2n i<=Yko 16 ->w2n(Ymu p j)+8<=w2n hp ->evaluate(YBB,s)=(None,t) ->memory t(Ymu p j)=memory s(Ymu p j).
Proof.
intros M Ptr O P I Lt Cap Low E;apply(YbC3 _ _ _ _ _ _ _ _ M Ptr O P I);[|exact Low|exact E].
intros off[<-|[<-|[<-|[]]]];apply YbBp;assumption||discriminate||reflexivity.
Qed.
Import Qeu.
Lemma YbC5 {F} (s t:state 64 F):code s=Yi ->evaluate(YadK,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->).
pose proof(Yal _ _ _ _ _ _ _ _ _ C YadN L)as ->.
pose proof(YbBr(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Body)as(u&Copy&Advance);destruct(Yc5 _ _ _ _ Advance)as(x&_& ->).
destruct(YbP _ _ _ _ _ Copy Logic.I)as(args&fn&params&sh&rv&fin&Args&Look&Run&_& ->).
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs D Look)as ->.
exact(eq_trans(YOW(set_locals params(dec_clock start))fin _ Cs Run)(f_equal snd Data)).
Qed.
Lemma YbC6 {F} (s t:state 64 F):code s=Yi ->evaluate(copy_keys,s)=(None,t) ->globals t=globals s.
Proof.
remember(clock s)as fuel;revert s t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t ->C E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[|injection E as<-;reflexivity].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YadK,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(Ys8 YadK eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
exact(eq_trans(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)E)(YbC5(dec_clock s)_ C Step)).
Qed.
Lemma YbC7 {F} (s t:state 64 F):evaluate(YbB6,s)=(None,t) ->globals t=globals s.
Proof.
intro E;destruct(Yd3 _ _ _ _ _ _ E)as(b&last&_&Body& ->).
destruct(Ya5 _ _ _ _ Body)as(u&A&T);destruct(Ya5 _ _ _ _ T)as(v&B&Rest).
destruct(Ya5 _ _ _ _ Rest)as(z&D&End);destruct(Yc5 _ _ _ _ End)as(w&_& ->).
exact(eq_trans(proj2(Ybr _ _ _ _ D))(eq_trans(proj2(Ybr _ _ _ _ B))(proj2(Ybr _ _ _ _ A)))).
Qed.
Lemma YbC8 {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(YbB5,s)=(None,t) ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next.
Proof.
intros M P O E;destruct(Yhn _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YZw;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval s YZw)as[[[count]| |]|];try discriminate Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(YAE _ _ _ _(dec_clock s)mid hp fp sp val(proj1 M)P O Look Call)as(-> &Room&Ptr&Ok&_).
rewrite keys_shape in Body;destruct(Yd3 _ _ _ _ _ _ Body)as(w&z&_&Both& ->).
destruct(Ya5 _ _ _ _ Both)as(u&Loop&Finish).
lazymatch type of Loop with evaluate(_,?st)=_=>pose proof(YbC6 st u(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))Loop)as G end.
exists(Yac hp(count*n2w 32)%w);split;[|split;[exact Ok|lia]].
change(YaH z(Yac hp(count*n2w 32)%w)fp sp);unfold YaH;rewrite(YbC7 _ _ Finish),G;exact Ptr.
Qed.
Lemma YbC9 {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->evaluate(YBB,s)=(None,t) ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next.
Proof.
intros M Ptr O E;destruct(YbB2 _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k&last&Path&R&Slots&Body).
assert(Low:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbC1 _ _ _ _ _(n2w 0)Path key_prefix_frame M _ _ _ Ptr O Low)as(h&Pk&Ok&Grow&_).
assert(Mk:mapped k)by(split;[rewrite(YlT _ _ _ _ R);apply M|rewrite(YbH _ _ _ _ R);apply M]).
destruct(YbC8 _ _ _ _ _ Mk Pk Ok Body)as(q&Q&Ord&Larger).
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(end_&Run&Mem);rewrite E in Run;injection Run as<-.
exists q;split;[unfold YaH;rewrite(f_equal snd Mem:globals t=globals last);exact Q|split;[exact Ord|lia]].
Qed.
  Fixpoint stored_widths(m:word 64->word_lab 64) (p:word 64) (idx:N) (ws:list N):Prop:=match ws with| []=>True|x::xs=>(exists w,m(Ymu p(n2w idx))=panSem.Word w/\w2n w=x) /\stored_widths m p(idx+1)xs end.
Theorem YbCA {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->YaH s hp fp sp ->YbD hp fp sp ->w2n i+list.LENGTH ws<=limit ->limit<=Yko 16 -> (forall j,w2n j<limit ->w2n(Ymu p j)+8<=w2n hp) ->stored_widths(memory t)p(w2n i)ws/\ (forall j,w2n j<w2n i ->memory t(Ymu p j)=memory s(Ymu p j)).
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Cap Region.
- split;[exact Logic.I|reflexivity].
- cbn[list.LENGTH]in Size.
assert(Small:Yko 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
destruct(YbC9(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "recs")YBB eq_refl _ _ _ H Logic.I);exact P).
pose proof(YhI(strlit "i")YBB 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
destruct(IHHistory next fp sp limit(YI _(dec_clock s)_ _ H M)Pu Next At Ord ltac:(lia)Cap ltac:(intros j J;specialize(Region j J);lia))as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+split;[exists w;rewrite n2w_w2n,(Earlier i ltac:(lia));auto|exact Tail].
+intros j J;rewrite(Earlier j ltac:(lia));exact(YbC4(dec_clock s)_ _ _ _ _ _ _ M Ptr O P I J ltac:(lia) (Region j ltac:(lia))H).
Qed.
Lemma YbCB p i off:w2n p+w2n i*24+24<=dimword 64 ->off<24 ->w2n(Yg1 p i 24+n2w off)%w=w2n p+w2n i*24+off.
Proof.
intros Room Small;assert(Prod:w2n(i*n2w 24)%w=w2n i*24)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 24:word 64))with 24;apply N.mod_small;lia).
assert(Base:w2n(Yg1 p i 24)=w2n p+w2n i*24).
{ unfold Yg1,word_add;rewrite w2n_n2w,Prod;apply N.mod_small;lia. }
rewrite Yq by(rewrite Base;lia);rewrite Base;reflexivity.
Qed.
Theorem YbCC {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->YaH s hp fp sp ->YbD hp fp sp ->w2n i+list.LENGTH ws<=limit ->w2n p+limit*24<=w2n hp ->forall a,w2n a+8<=w2n p ->memory t a=memory s a.
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Region a Low;[reflexivity|].
cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yq;lia).
destruct(YbC9(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaN.Ybg(strlit "recs")YBB eq_refl _ _ _ H Logic.I);exact P).
pose proof(YhI(strlit "i")YBB 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
rewrite(IHHistory next fp sp limit(YI _(dec_clock s)_ _ H M)Pu Next At Ord ltac:(lia)ltac:(lia)a Low).
apply(YbC3(dec_clock s)_ _ _ _ _ _ _ M Ptr O P I);[|lia|exact H].
intros off Off Eq;assert(Small:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbCB p i off ltac:(lia)Small)as Addr;rewrite<-Eq in Addr;lia.
Qed.
End Qo0.
Module Qa7X.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaK QZ Qfj QQ QjB QaC QbC QaZ.
Definition au_key:=strlit "au".
Definition YbCD off:=increment(strlit "tx")(n2w off).
Definition YbCE off idx:prog 64:=Store(YbCD off)(RField idx(Var Local au_key)).
Definition advance_arg:prog 64:=Assign Local(strlit "k")(increment(strlit "k")(n2w 1)).
Definition YbCF:=Seq(YbCE 272 0)(Seq(YbCE 280 1)advance_arg).
Definition YbCG:=DecCall au_key(Comb[One;One])(strlit "decode_authorizations") [RField 0(Var Local(strlit "aul"));RField 1(Var Local(strlit "aul"))]YbCF.
Definition YbCH:=DecCall(strlit "aul")(Comb[One;One])(strlit "tx_list_item") [Var Local(strlit "arr");Var Local(strlit "k")]YbCG.
Definition YbCI:exp 64:=Cmp asm.Equal(Var Local(strlit "t"))(Const(n2w 4)).
Definition YZz:=If YbCI YbCH Skip.
Definition YbCJ(p:prog 64):=match p with Seq(If _(DecCall key _ _ _ _)_)_=>bool_decide(key=strlit "aul")|_=>false end.
Definition YxM:=Yh guestFn_decode_transaction_rlp.
Definition YbCK:=match prefix_target YbCJ[]YxM with Some(Seq _ q)=>q|_=>Skip end.
Local Opaque evaluate Yi YbCK.
Lemma YbCL {F} (s t:state 64 F)tx:mapped s ->Ya s(strlit "tx")tx ->evaluate(YbCG,s)=(None,t) ->exists count,Yl t tx 280=panSem.Word count/\w2n count<=Yko 16/\7816*w2n count<dimword 64.
Proof.
intros M Tx Run;destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&last&Args&L&Decode&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_authorizations")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_authorizations,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(Yb9p(set_locals ls(dec_clock s))_ _ M Decode)as(arr&count& -> &Size&Room).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya5 _ _ _ _ Body)as(u&A&Tail);destruct(Ya5 _ _ _ _ Tail)as(v&B&End).
assert(Lu:forall key,FLOOKUP(locals u)key=FLOOKUP(locals start)key)by(intro key;exact(QaN.Ybg key(YbCE 272 0)eq_refl _ _ _ A Logic.I)).
assert(Addr:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Val:eval u(RField 1(Var Local au_key))=Some(ValWord count)).
{ cbn[eval];rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbT _ _ _ _ _ _(Ybj u _ _(n2w 280)Addr)Val B)as(_&Saved&_).
destruct(Yc5 _ _ _ _ End)as(nv&_& ->).
exists count;split;[exact Saved|auto].
Qed.
End Qa7X.
