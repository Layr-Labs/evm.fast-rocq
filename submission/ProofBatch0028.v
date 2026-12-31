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
Module QI4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU Qax QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import QbB QaZ QfC Qgn.
Import lemmas.
Import QaO QJ QbB Qko Qa6 QBS.
Definition Yb8I key:=match allocation_tail key YjA with|Some p=>p|None=>panLang.Skip end.
Fixpoint init_fields {F} (orig:state 64 F)q(ws:YaAT) (p:prog 64) :=match ws,p with| [],_=>True| (i,w)::rest,Seq(panLang.Store a e)tail=> (forall u:state 64 F,locals u=locals orig ->eval u a=Some(ValWord(q+n2w i)%w) /\ eval u e=Some(ValWord w)) /\ init_fields orig q rest tail|_,_=>False end.
Lemma Yb8J {F} (orig:state 64 F)q ws p(s t:state 64 F):init_fields orig q ws p ->locals s=locals orig ->evaluate(p,s)=(None,t) ->exists u,locals u=locals orig/\ globals u=globals s/\ (forall a,memory u a=written_value q ws a(memory s a)) /\ evaluate(after_stores(List.length ws)p,u)=(None,t).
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
Definition Yb8K parent node seg len:YaAT:= [(0,parent);(8,node);(16,n2w 2);(24,seg);(32,len)].
Definition Yb8L parent node idx:YaAT:= [(0,parent);(8,node);(16,n2w 3);(32,idx)].
Lemma Yb8M {F} (s:state 64 F)q parent node seg len:Ya s(strlit "fr")q ->Ya s Ybv parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->init_fields s q(Yb8K parent node seg len) (Yb8I(strlit "fr")).
Proof.
unfold Ya,Ybv;intros Q T N S Len.
let prog:=eval hnf in(Yb8I(strlit "fr"))in change(init_fields s q(Yb8K parent node seg len)prog).
cbn[init_fields Yb8K];repeat(split;[trace_field|]);exact I.
Qed.
Lemma Yb8N {F} (s:state 64 F)q parent node idx:Ya s(strlit "fr2")q ->Ya s Ybv parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->init_fields s q(Yb8L parent node idx) (Yb8I(strlit "fr2")).
Proof.
unfold Ya,Ybv;intros Q T N I0.
let prog:=eval hnf in(Yb8I(strlit "fr2"))in change(init_fields s q(Yb8L parent node idx)prog).
cbn[init_fields Yb8L];repeat(split;[trace_field|]);exact I.
Qed.
Fixpoint assignments_only(p:prog 64) :=match p with|Assign Local _ _=>true|Seq a b=>assignments_only a&&assignments_only b|_=>false end.
Lemma Yb8O {F} p:assignments_only p=true ->forall(s t:state 64 F),evaluate(p,s)=(None,t) ->memory t=memory s/\ globals t=globals s.
Proof.
induction p;cbn[assignments_only];intros Ok st t E;try discriminate.
- destruct v;try discriminate;destruct(YcZ _ _ _ _ E)as(? &_& ->);split;reflexivity.
- apply Bool.andb_true_iff in Ok as[A B];destruct(Ya1 _ _ _ _ E)as(u&One&Two);destruct(IHp2 B _ _ Two)as[Mt Gt];rewrite Mt,Gt;exact(IHp1 A _ _ One).
Qed.
Definition Yb8P {F} (s t:state 64 F)q parent ws:=globals t=globals s/\ Ya t Ybv q/\ memory t q=panSem.Word parent/\ (forall a,memory t a=written_value q ws a(memory s a)).
Lemma Yb8Q {F} key ws prog tail(s t:state 64 F)q parent:init_fields s q ws prog ->Ya s key q ->after_stores(List.length ws)prog=Seq(Assign Local Ybv(Var Local key))tail ->assignments_only tail=true ->QaO.framed Ybv tail=true ->List.Forall(fun x:N*word 64=>fst x<dimword 64)ws -> (forall old,offset_value ws 0 old=panSem.Word parent) ->evaluate(prog,s)=(None,t) ->Yb8P s t q parent ws.
Proof.
intros Trace Q Code Assign Frame Fits Zero Run.
destruct(Yb8J s q ws prog s t Trace eq_refl Run)as(u&Loc&G&Mem&Tail).
rewrite Code in Tail;destruct(Ya1 _ _ _ _ Tail)as(mid&Top&End).
destruct(YcZ _ _ _ _ Top)as(v&Read& ->).
cbn[eval]in Read;rewrite Loc,Q in Read;injection Read as<-.
destruct(Yb8O tail Assign _ _ End)as[Mt Gt].
split;[exact(eq_trans Gt G)|].
split;[unfold Ya;rewrite(Ybf Ybv tail Frame _ _ _ End I);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(memory t=memory u)in Mt;rewrite Mt;split;[|exact Mem].
replace q with(q+n2w 0)%w at 1 by apply(proj1 WORD_ADD_0).
rewrite Mem,YVJ;[apply Zero|vm_compute;reflexivity|exact Fits].
Qed.
Theorem Yb8R {F} (s t:state 64 F)q parent node seg len:Ya s(strlit "fr")q ->Ya s Ybv parent ->Ya s(strlit "node")node ->Ya s(strlit "seg")seg ->Ya s(strlit "sl")len ->evaluate(Yb8I(strlit "fr"),s)=(None,t) ->Yb8P s t q parent(Yb8K parent node seg len).
Proof.
intros Q T N S L;eapply(Yb8Q _ _ _ _ s t q parent(Yb8M s q parent node seg len Q T N S L)Q eq_refl);try reflexivity;repeat constructor.
Qed.
Theorem Yb8S {F} (s t:state 64 F)q parent node idx:Ya s(strlit "fr2")q ->Ya s Ybv parent ->Ya s(strlit "node")node ->Ya s(strlit "idx")idx ->evaluate(Yb8I(strlit "fr2"),s)=(None,t) ->Yb8P s t q parent(Yb8L parent node idx).
Proof.
intros Q T N I0;eapply(Yb8Q _ _ _ _ s t q parent(Yb8N s q parent node idx Q T N I0)Q eq_refl);try reflexivity;repeat constructor.
Qed.
End QI4.
Module QfY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QI4 Qa7P Qgn QU QjM Qa6 Qaa QaB QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YzJ(frames:list(word 64)) :=match frames with q::_=>q|[]=>n2w 0 end.
Fixpoint deletion_stack(m:word 64->word_lab 64)low frames:Prop:=match frames with| []=>True|q::rest=>low<=w2n q/\ q<>n2w 0/\ m q=panSem.Word(YzJ rest) /\ deletion_stack m(w2n q+40)rest end.
Lemma Yb8T m m' frames low:deletion_stack m low frames -> (forall a,low<=w2n a ->m' a=m a) ->deletion_stack m' low frames.
Proof.
revert low;induction frames as[|q tail IH];intros low Stack Same;[exact I|].
destruct Stack as(L&NZ&Cell&Rest);cbn[deletion_stack];rewrite Same by exact L.
repeat split;try assumption;apply(IH _ Rest);intros;apply Same;lia.
Qed.
Lemma Yb8U ws(q sp a:word 64)old:List.Forall(fun iw:N*word 64=>fst iw<40)ws ->w2n q+40<=w2n sp ->w2n sp<=w2n a ->written_value q ws a old=old.
Proof.
intros H Room High;revert old;induction H as[|[i w]tail Fits Rest IH];intro old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[Eq|Ne];[|reflexivity].
subst a;cbn[fst]in Fits;rewrite Yo in High by(pose proof(w2n_lt sp);lia);lia.
Qed.
Definition Yb8V(ext:bool) :=if ext then strlit "fr" else strlit "fr2".
Definition YtO ext:=DecCall(Yb8V ext)One(strlit "scratch_alloc") [panLang.Const(n2w 40)] (Yb8I(Yb8V ext)).
Definition push_locals {F} (s:state 64 F) (ext:bool) := (exists node,Ya s(strlit "node")node) /\ if ext then(exists seg len,Ya s(strlit "seg")seg/\ Ya s(strlit "sl")len)else exists idx,Ya s(strlit "idx")idx.
Lemma Yb8W {F} ext(s t:state 64 F)q parent:Ya s(Yb8V ext)q ->Ya s Ybv parent ->push_locals s ext ->evaluate(Yb8I(Yb8V ext),s)=(None,t) ->exists ws,Yb8P s t q parent ws/\ List.Forall(fun iw:N*word 64=>fst iw<40)ws.
Proof.
intros Q T[[node N]Fields]Run;destruct ext.
- destruct Fields as(seg&len&S&L);eexists;split;[exact(Yb8R s t q parent node seg len Q T N S L Run)|repeat constructor].
- destruct Fields as(idx&I0);eexists;split;[exact(Yb8S s t q parent node idx Q T N I0 Run)|repeat constructor].
Qed.
Theorem Yb8X {F} ext(s t:state 64 F)sp fp frames:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->0<w2n fp<=w2n sp ->Ya s Ybv(YzJ frames) ->deletion_stack(memory s) (w2n sp)frames ->push_locals s ext ->evaluate(YtO ext,s)=(None,t) ->exists q,Ya t Ybv q/\ globals t=globals s|+ (strlit "scratch_ptr",ValWord q) /\ w2n fp<=w2n q/\ w2n q+40<=w2n sp/\ deletion_stack(memory t) (w2n q) (q::frames) /\ (forall a,w2n sp<=w2n a ->memory t a=memory s a).
Proof.
intros C Sp Fp Range Top Stack Fields E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&z&u& [= <-] &L&Alloc&Fill& ->).
unfold lookup_code in L;rewrite C,YzO in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(Yy4(n2w 40)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&low&P&F0&Above&Room& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p))in P;rewrite Sp in P;injection P as<-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as<-.
set(q:=YqK(n2w 40)sp)in*.
specialize(Room(proj2 Range));change(w2n q+40<=w2n sp)in Room.
lazymatch type of Fill with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Q:Ya entry(Yb8V ext)q)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Other:forall k w,Yb8V ext<>k ->Ya s k w ->Ya entry k w).
{ intros k w D H;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact H. }
assert(T:Ya entry Ybv(YzJ frames))by(apply Other;[destruct ext;discriminate|exact Top]).
assert(Inputs:push_locals entry ext).
{ destruct Fields as[[n N]F0];split;[exists n;apply Other;[destruct ext;discriminate|exact N]|].
destruct ext;[destruct F0 as(seg&len&S&Sl);exists seg,len;split|destruct F0 as[idx I0];exists idx].
all:apply Other;[discriminate|assumption]. }
destruct(Yb8W ext entry u q _ Q T Inputs Fill)as(ws& (G&New&Parent&Effect) &Off).
assert(High:forall a,w2n sp<=w2n a ->memory u a=memory s a).
{ intros a H;rewrite Effect,Yb8U with(sp:=sp)by assumption;change(memory z a=memory s a);rewrite Mem;reflexivity. }
exists q;split;[apply Ycw;[destruct ext;discriminate|exact New]|].
split;[change(globals u=globals s|+ (strlit "scratch_ptr",ValWord q));rewrite G;exact Gl|split;[exact Above|split;[exact Room|split;[|exact High]]]].
change(deletion_stack(memory u) (w2n q) (q::frames));cbn[deletion_stack].
split;[lia|split;[intro Eq;rewrite Eq in Above;change(w2n fp<=0)in Above;lia|split;[exact Parent|]]].
assert(Rest:deletion_stack(memory u) (w2n sp)frames)by(apply(Yb8T _ _ _ _ Stack High)).
destruct frames;[exact I|];cbn[deletion_stack]in Rest|- *;destruct Rest as[L0 Rest];split;[lia|exact Rest].
Qed.
Import QkS QbB.
Import lemmas.
Fixpoint scratch_sites(p:prog 64) :list(prog 64) :=match p with|DecCall _ _ f _ body=>if bool_decide(f=strlit "scratch_alloc")then p::scratch_sites body else scratch_sites body|Dec _ _ _ body|While _ body=>scratch_sites body|Seq l r|If _ l r=>scratch_sites l++scratch_sites r|_=>[]end.
Lemma Yb8Y {F} (s t:state 64 F)low q frames:Ya s Ybv q ->deletion_stack(memory s)low(q::frames) ->evaluate(Yb8F,s)=(None,t) ->Ya t Ybv(YzJ frames) /\ deletion_stack(memory t) (w2n q+40)frames.
Proof.
intros Top(_&_&Cell&Rest)E.
destruct(YcZ _ _ _ _ E)as(v&Read& ->).
assert(V:v=ValWord(YzJ frames))by(apply(YSw s q 0 _ v Top);[rewrite(proj1 WORD_ADD_0);exact Cell|exact Read]).
subst v;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Rest].
Qed.
End QfY.
Module Ql4.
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
Import QT QU QN Qbb Qaa Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhT Qax QhP Qas Qad QcE Qa7O Qk1 Qd8.
Definition named(k:string) :exp 64:=Var Local(strlit k).
Definition Y6O x y:exp 64:=Op Add[named x;named y].
Lemma Y4M {F} (s:state 64 F)x y a b:Ya s(strlit x)a ->Ya s(strlit y)b ->eval s(Y6O x y)=Some(ValWord(a+b)%w).
Proof.
intros A B;cbn[Y6O named eval extra.OPT_MMAP];rewrite A,B.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Yb8Z {F} dst src len tail(s t:state 64 F)v base n:code s=Yi ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w n)) ->n+32<dimword 64 ->w2n base+n<=dimword 64 ->evaluate(Seq(copy_call dst src len)tail,s)=(Some(panSem.Return v),t) ->exists u,locals u=locals s/\ globals u=globals s/\ code u=Yi/\ YdS s u(w2n base)n/\ evaluate(tail,u)=(Some(panSem.Return v),t).
Proof.
intros C D N Fits Room E.
assert(NR:forall(a b:state 64 F)w,evaluate(copy_call dst src len,a)<>(Some(panSem.Return w),b))by(intros a b w R;exact(YiI(copy_call dst src len)eq_refl _ _ _ R)).
destruct(YdE _ _ _ _ _ NR E)as(u&Copy&Rest).
destruct(copy_call_range s u dst src len base n C D N Fits Room Copy)as(L&Keep).
exists u;split;[exact L|split;[exact(Qk1.globals_check_sound _ YBQ(copy_call dst src len)eq_refl s u _ C Copy)|]].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)|auto].
Qed.
Theorem Yb8a {F} (s t:state 64 F)hp fp sp a b v:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "al") (n2w a) ->Ya s(strlit "bl") (n2w b) ->a+b+32<dimword 64 ->evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return v),t) ->let next:=Yac hp(n2w(a+b))in v=ValWord hp/\ YaH t next fp sp/\ YbA next fp sp/\ w2n hp+a+b<=w2n next/\ YdS s t(w2n hp) (a+b).
Proof.
intros C P O A B Fit E next.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&ptr&allocated&last&Args&L&Run&Copies& ->).
change(extra.OPT_MMAP(eval s) [Y6O "al" "bl"]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Y4M _ _ _ _ _ A B),word_add_n2w in Args;injection Args as<-.
rewrite C in L;destruct(YAp _ _ _ _(dec_clock s)allocated hp fp sp ptr C P O L Run)as(-> &Room&Pt&Ot&Mem).
rewrite w2n_n2w,N.mod_small in Room by lia.
set(entry:=set_var(strlit "out") (ValWord hp) (set_locals(locals s)allocated))in*.
assert(H:Ya entry(strlit "out")hp/\ Ya entry(strlit "al") (n2w a) /\ Ya entry(strlit "bl") (n2w b))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct H as(HP&Al&Bl).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(w2n_lt(Yac hp(n2w(a+b))))as Max.
destruct(Yb8Z(named "out") (named "a") (named "al")_ entry last v hp a Ce HP Al ltac:(lia)ltac:(lia)Copies)as(mid&L1&G1&C1&First&Tail).
assert(Hm:Ya mid(strlit "out")hp/\ Ya mid(strlit "al") (n2w a) /\ Ya mid(strlit "bl") (n2w b))by(unfold Ya;rewrite L1;auto).
destruct Hm as(Hp1&Al1&Bl1).
assert(Base:w2n(hp+n2w a)%w=w2n hp+a)by(apply Yo;lia).
destruct(Yb8Z(Y6O "out" "al") (named "b") (named "bl")_ mid last v _ b C1(Y4M _ _ _ _ _ Hp1 Al1)Bl1 ltac:(lia)ltac:(rewrite Base;lia)Tail)as(done0&L2&G2&C2&Second&Ret).
assert(Hd:Ya done0(strlit "out")hp)by(unfold Ya;rewrite L2;exact Hp1).
destruct(Y8y done0 last(strlit "out")hp v Hd Ret)as(-> & ->).
split;[reflexivity|split;[change(YaH done0 next fp sp);unfold YaH;rewrite G2,G1;exact Pt|split;[exact Ot|split;[unfold next;lia|]]]].
intros addr Range;change(memory done0 addr=memory s addr).
rewrite Second by(rewrite Base;destruct Range;[left|right];lia).
rewrite First by(destruct Range;[left|right];lia).
change(memory allocated addr=memory s addr);rewrite Mem;reflexivity.
Qed.
End Ql4.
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
Import QT QU QaM Qa1 QN Qbb Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE Qa7O Qgn QaH QrZ.
Lemma Yb8b {F} g p tail(s t:state 64 F)v:eval s g=Some(ValWord(n2w 1)) ->ends_path p=true ->evaluate(Seq(If g p panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->evaluate(p,s)=(Some(panSem.Return v),t).
Proof.
intros Guard Ends E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(Yrb _ _ _ _ Guard)in E.
destruct(evaluate(p,s))as[[r|]u]eqn:R;[injection E as -> ->;reflexivity|exfalso;exact(Y9E _ Ends _ _ R)].
Qed.
Lemma Yb8c {F} g p tail(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(Seq(If g p panLang.Skip)tail,s)=evaluate(tail,s).
Proof.
intro Guard;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(Ym2 _ _ _ _ Guard),(evaluate_eqn panLang.Skip);reflexivity.
Qed.
Lemma Yb8d {F} (s t:state 64 F)v:Ya s(strlit "nc") (n2w 0) ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->v=ValWord(n2w 0) /\ memory t=memory s/\ globals t=globals s.
Proof.
intros Child E.
pose proof(branch_guard _ _ _ _ Child:(eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 1))))as Guard.
pose proof(Yb8b _(panLang.Return(panLang.Const(n2w 0)))_ s t v Guard eq_refl E)as R.
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;destruct(_<=?_)in R;[injection R as<- <-;auto|discriminate].
Qed.
Theorem Yb8e {F} (s t:state 64 F)node child v:Ya s(strlit "node")node ->Ya s(strlit "nc")child ->child<>n2w 0 ->memory s child=panSem.Word(n2w 3) ->evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->v=ValWord node/\ globals t=globals s/\ memory t(node+n2w 48)%w=panSem.Word child/\ (forall a,a<>(node+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Node Child NZ Tag E.
assert(G:eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
unfold Yh in E;cbn[guestFn__delete_ext_finish body]in E;rewrite(Yb8c _ _ _ s G)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(vck&u&Read&Body& ->).
change(eval s(panLang.Load One(increment(strlit "nc") (n2w 0)))=Some vck)in Read.
cbn[eval]in Read;rewrite(Ybh s(strlit "nc")child(n2w 0)Child)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;[|discriminate];rewrite(proj1 WORD_ADD_0),Tag in Read;injection Read as<-.
set(entry:=set_var(strlit "ck") (ValWord(n2w 3))s)in*.
assert(K:Ya entry(strlit "ck") (n2w 3) /\ Ya entry(strlit "node")node/\ Ya entry(strlit "nc")child)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct K as(Ck&Nd&Nc).
assert(G3:eval entry(Cmp Equal(Var Local(strlit "ck")) (panLang.Const(n2w 3)))=Some(ValWord(n2w 1)))by exact(branch_guard _ _ _ _ Ck).
lazymatch type of Body with evaluate(Seq(If _ ?p _)_,_)=_=>pose proof(Yb8b _ p _ entry u v G3 eq_refl Body)as R end.
lazymatch type of R with evaluate(Seq ?p _,_)=_=>assert(NR:forall(a b:state 64 F)w,evaluate(p,a)<>(Some(panSem.Return w),b))by(intros a b w S;exact(YiI p eq_refl _ _ _ S))end.
destruct(YdE _ _ _ _ _ NR R)as(z&Write&Ret).
destruct(YbS entry z _(Var Local(strlit "nc"))_ _(Ybh _ _ _ _ Nd)Nc Write)as(_&SetChild&Other).
destruct(Ybl _ _ _ _ Write)as[L Gs].
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite L;exact Nd).
destruct(Y8y z u(strlit "node")node v Nz Ret)as(-> & ->).
split;[reflexivity|exact(conj Gs(conj SetChild Other))].
Qed.
End Qa7Q.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qas Q8t Qad QGo.
Import Parameters.
Lemma Yb8f {F} (args:list(panSem.v 64))pc ls rt(s t:state 64 F)hp fp sp v:lookup_code Yi(strlit "node_new_leaf")args=Some(pc,(ls,rt)) ->code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->Y3l s t hp 64 v.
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
eapply Y3C in E;[exact E|exact C|exact(proj1 P)|exact(proj1(proj2 O))|].
intros key K;cbn[List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;eexists;reflexivity.
Qed.
Definition Yb8g(extension:bool):=if extension then strlit "node_new_ext" else strlit "node_new_leaf".
Definition Yb8h(extension:bool):N:=if extension then 56 else 64.
Lemma Yb8i {F} extension es(s t:state 64 F)hp fp sp v:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(panLang.Call None(Yb8g extension)es,s)=(Some(panSem.Return v),t) ->Y3l s t hp(Yb8h extension)v.
Proof.
intros C P O E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[args|];try discriminate E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;try discriminate E.
destruct(clock s=?0);try discriminate E;rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]z]eqn:Run;try discriminate E;destruct r;try discriminate E.
destruct(negb _);try discriminate E;injection E as -> <-;rewrite C in L;destruct extension.
- exact(YaFz args pc ls rt(dec_clock s)z hp fp sp v L C P O Run).
- exact(Yb8f args pc ls rt(dec_clock s)z hp fp sp v L C P O Run).
Qed.
Lemma Yb8j {F} extension es(s t:state 64 F)hp fp sp v:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(panLang.Call None(Yb8g extension)es,s)=(Some(panSem.Return v),t) ->exists next,v=ValWord hp/\ w2n hp<=w2n next/\ YaH t next fp sp/\ YbA next fp sp/\ YvD s t(w2n fp).
Proof.
intros C P O E;pose proof(Yb8i _ _ s t hp fp sp v C P O E)as Fresh.
destruct(YaG0 _ _ _ _ _ _ _ P O Fresh)as[Pt Ot].
destruct Fresh as(V&Room&Ceiling&G&Other);eexists;split;[exact V|split;[|split;[exact Pt|split;[exact Ot|]]]].
- exact(N.le_trans _ _ _(N.le_add_r _ _)Room).
- intros a H;apply Other;right;destruct O as(_&_&Fp&_);change(w2n Yy)with scratchStart in Ceiling;lia.
Qed.
End Qa7R.
Module QI8.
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
Import QT QU Qa1 QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qas Qad QGo.
Import Parameters.
Import alist.
Import Ql4 Qa7R Qax.
Definition concat_finish:=match Yh guestFn__delete_ext_finish with|Seq _(Dec _ _ _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Definition child_len:exp 64:=panLang.Load One(increment(strlit "nc")(n2w 40)).
Definition Yb8k {F} (s t:state 64 F) (hp fp sp:word 64) :=exists next,w2n hp<=w2n next/\ YaH t next fp sp/\ YbA next fp sp/\ YvD s t(w2n fp).
Lemma Yb8l {F} (s t:state 64 F)g xs ys v:evaluate(Seq(If g(panLang.Call None(Yb8g true)xs)panLang.Skip) (panLang.Call None(Yb8g false)ys),s)=(Some(panSem.Return v),t) -> (evaluate(panLang.Call None(Yb8g true)xs,s)=(Some(panSem.Return v),t)) \/ (evaluate(panLang.Call None(Yb8g false)ys,s)=(Some(panSem.Return v),t)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(panLang.Call None(Yb8g true)xs,s))as[[r|]u]eqn:R;[injection E as -> ->;left;reflexivity|].
exfalso;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
Theorem Yb8m {F} (s t:state 64 F)hp fp sp al bl v:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "sl") (n2w al) ->eval s child_len=Some(ValWord(n2w bl)) ->al+bl+32<dimword 64 ->evaluate(concat_finish,s)=(Some(panSem.Return v),t) ->Yb8k s t hp fp sp.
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
destruct(Yb8a entry z hp fp sp al bl buf C P O Al Bl Fit Cat)as(-> &P1&O1&Room&SeparateBytes).
set(h:=Yac hp(n2w(al+bl)))in*.
destruct(returned_decl _ _ _ _ _ _ _ Finish)as(cl&last&_&Choose& ->).
lazymatch type of Choose with evaluate(_,?st)=_=>set(start:=st)in Choose end.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Cat)C).
destruct(Yb8l start last _ _ _ v Choose)as[Ext|Leaf].
all:first[destruct(Yb8j true _ start last h fp sp v Cs P1 O1 Ext)as(next&_&Rise&P2&O2&High) |destruct(Yb8j false _ start last h fp sp v Cs P1 O1 Leaf)as(next&_&Rise&P2&O2&High)].
all:exists next;split;[lia|split;[exact P2|split;[exact O2|]]];intros addr Above;change(memory last addr=memory s addr);rewrite High by exact Above;change(memory z addr=memory s addr);apply SeparateBytes;right;destruct O1 as(_&H1&Fp1&_);lia.
Qed.
End QI8.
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
Import QT QU QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax Qas Qad.
Import Parameters.
Import alist.
Import Ql4 Qa7R Qax QI8.
Lemma Yb8n {F} (s t:state 64 F)g f es p v:evaluate(Seq(If g(panLang.Call None f es)panLang.Skip)p,s)=(Some(panSem.Return v),t) ->evaluate(panLang.Call None f es,s)=(Some(panSem.Return v),t) \/evaluate(p,s)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(panLang.Call None f es,s))as[[r|]u]eqn:R;[injection E as -> ->;left;reflexivity|].
exfalso;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in R.
destruct(evaluate(pc,_))as[[r|]z];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
Definition Yb8o:=match Yh guestFn__collapse_branch with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq _(Seq(If _(Dec _ _ _(Dec _ _ _(Seq _ alloc)))_)_))))))=>alloc|_=>panLang.Skip end.
Definition Yb8p:=match Yb8o with DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yb8q:exp 64:=panLang.Load One(increment(strlit "child")(n2w 40)).
Lemma Yb8r {F} (s t:state 64 F)hp fp sp bl v:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->eval s Yb8q=Some(ValWord(n2w bl)) ->1+bl+32<dimword 64 ->evaluate(Yb8p,s)=(Some(panSem.Return v),t) ->Yb8k s t hp fp sp.
Proof.
intros C P O B Fit E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&buf&z&u&Args&L&Cat&Choose& ->).
change(extra.OPT_MMAP(eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yb8q]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite B in Args.
destruct(eval s(named "nib"))as[seg|];try discriminate Args;destruct(eval s(panLang.Load One _))as[b|];try discriminate Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al") (n2w 1) /\ Ya entry(strlit "bl")(n2w bl))by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl].
destruct(Yb8a entry z hp fp sp 1 bl buf C P O Al Bl Fit Cat)as(-> &P1&O1&Room&Bytes).
set(h:=Yac hp(n2w(1+bl)))in*.
lazymatch type of Choose with evaluate(_,?st)=_=>set(start:=st)in Choose end.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Cat)C).
destruct(Yb8n start u _ _ _ _ v Choose)as[Leaf|Ext].
all:first[destruct(Yb8j true _ start u h fp sp v Cs P1 O1 Ext)as(next&_&Rise&P2&O2&High) |destruct(Yb8j false _ start u h fp sp v Cs P1 O1 Leaf)as(next&_&Rise&P2&O2&High)].
all:exists next;split;[lia|split;[exact P2|split;[exact O2|]]];intros addr Above;change(memory u addr=memory s addr);rewrite High by exact Above;change(memory z addr=memory s addr);apply Bytes;right;destruct O1 as(_&H1&Fp1&_);lia.
Qed.
End Qa7S.
Module Qec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QUo Qdc QJ QU QeQ QZ QT QN QaN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition Ygh:=Yh guestFn_payload_header.
Definition Yb8s(p:prog 64):=match p with Seq(StoreByte _ _)_=>true|_=>false end.
Definition marked_tail mark p:=match prefix_target mark[]p with Some(Seq _ q)=>q|_=>Skip end.
Definition byte_tail:=marked_tail Yb8s Ygh.
Definition Yb8t:prog 64:=StoreByte(loc "tmp") (Const(n2w 192)).
Example first_byte_site:prefix_target Yb8s[]Ygh=Some(Seq Yb8t byte_tail).
Proof. reflexivity. Qed.
Definition Yb8u offset src:=Store(increment(strlit "h")(n2w offset))(Ykf(strlit "pl")src).
Definition Yb8v(p:prog 64):=match p with Seq(Store _(panLang.Load _(Op _[_;Const n])))_=>bool_decide(n=n2w 88)|_=>false end.
Definition copy_tail:=match marked_tail Yb8v byte_tail with Seq _ q=>q|_=>Skip end.
Definition Yb8w(p:prog 64):=match p with Seq(Call(Some(Some(Global,k),None))_ _)_=>bool_decide(k=strlit "wd_rlp_slices")|_=>false end.
Definition after_alloc:=marked_tail Yb8w copy_tail.
Import lemmas.
Lemma Yb8x {F} a b q(s t:state 64 F)ret:evaluate(Seq(StoreByte a b)q,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(StoreByte a b,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(StoreByte a b,s))as[[out|]u]eqn:B;[|eauto].
intros[= ->_];rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate B.
destruct(mem_store_byte _ _ _ _ _);discriminate B.
Qed.
Definition payload_fields_body:=match Ygh with Dec _ _ _ q=>q|_=>Skip end.
Lemma Yb8y {F} (s t:state 64 F)a b:evaluate(StoreByte a b,s)=(None,t) ->locals t=locals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate.
destruct(mem_store_byte _ _ _ _ _);[intros[= <-];reflexivity|discriminate].
Qed.
Lemma YMu {F} (s:state 64 F)key off v:eval s(Ykf key off)=Some(ValWord v) ->exists ptr,Ya s key ptr/\Yj s ptr off=panSem.Word v.
Proof.
intro L;pose proof L as X;unfold Ykf in X;cbn[eval]in X.
destruct(eval s(increment key(n2w off)))as[[[k]| |]|]eqn:A;try discriminate X.
destruct(YBi _ _ _ _ A)as(ptr&i&P&_);exists ptr;split;[exact P|].
exact(Ym0 _ _ _ _(Ybh _ _ _(n2w off)P)L).
Qed.
End Qec.
Module QHm.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import panProps.
Lemma Yb8z {F} f es(s t:state 64 F):evaluate(panLang.Call None f es,s)<>(None,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate];destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(pc,_))as[[r|]u];[destruct r|];try discriminate;destruct(negb _);discriminate.
Qed.
End QHm.
Module QoY.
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
Import QT QU QaM QN QbB Qbb QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE.
Import Parameters.
Import alist.
Import Ql4 QJ QU QaO QaM QbB QaZ.
Definition Yb90:=match Yh guestFn__collapse_branch with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _)))=>p|_=>panLang.Skip end.
Definition Yb91:=match Yb90 with While _ p=>p|_=>panLang.Skip end.
Definition scan_guard:exp 64:=Cmp Less(named "i")(panLang.Const(n2w 16)).
Definition Yb92 {F} (s:state 64 F) :=exists j,j<16/\ Ya s(strlit "idx")(n2w j).
Lemma Yb93 {F} (s t:state 64 F)i:i<16 ->Ya s(strlit "i")(n2w i) ->Yb92 s ->evaluate(Yb91,s)=(None,t) ->Ya t(strlit "i")(n2w(i+1)) /\Yb92 t.
Proof.
intros Small I B E.
pose proof(YpR(strlit "i")Yb91 1 eq_refl s _ I)as Advance;rewrite E in Advance.
cbn[Yvs]in Advance;rewrite word_add_n2w in Advance;split;[exact Advance|].
destruct(Ya1 _ _ _ _ E)as(u&Pick&Inc).
assert(Idx:Yb92 u).
{ destruct(Yq3 _ _ s u Pick)as[(w&_&_&SetIdx)| ->];[|exact B].
destruct(Ya1 _ _ _ _ SetIdx)as(z&Count&Save).
destruct(YcZ _ _ _ _ Count)as(count&_& ->).
assert(Iz:Ya(set_var(strlit "count")count s)(strlit "i")(n2w i))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite(YMc _ _ _ _ _ Iz Save).
exists i;split;[exact Small|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]. }
destruct Idx as(j&R&J);exists j;split;[exact R|];unfold Ya in J|- *.
lazymatch type of Inc with evaluate(?p,_)=_=>rewrite(Ybf(strlit "idx")p eq_refl _ _ _ Inc Logic.I)end;exact J.
Qed.
Theorem Yb94 {F} (s t:state 64 F)i:i<=16 ->Ya s(strlit "i")(n2w i) ->Yb92 s ->evaluate(Yb90,s)=(None,t) ->Yb92 t.
Proof.
remember(16-i)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel Bound I Idx E;change(evaluate(While scan_guard Yb91,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s scan_guard)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;[injection E as<-;exact Idx|].
assert(Small:i<16).
{ destruct(N.eq_dec i 16)as[->|N];[|lia];unfold scan_guard,named in G;cbn[eval]in G;rewrite I in G;change(Some(ValWord(n2w 0))=Some(ValWord w))in G;injection G as<-;discriminate Z. }
destruct(clock s=?0);[discriminate E|];destruct(evaluate(Yb91,dec_clock s))as[[r|]mid]eqn:B.
- pose proof(YiI Yb91 eq_refl _ _ _ B)as Bad;destruct r;contradiction||discriminate E.
- destruct(Yb93(dec_clock s)mid i Small I Idx B)as(Advance&Next).
exact(IH(16-(i+1))ltac:(lia)mid t(i+1)eq_refl ltac:(lia)Advance Next E).
Qed.
End QoY.
Module Qi2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ QdB.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qfy.
Import string.
Import mlstring.
Import QO9 QT Qe3.
Import Ast.
Import QRM QaO QfC Qa3B Qaa.
Lemma Yb95 {F} g b:(forall(s t:state 64 F)r,evaluate(b,s)=(r,t) ->YaBc r) ->forall(s t:state 64 F)r,evaluate(While g b,s)=(r,t) ->YaBc r.
Proof.
intros Body s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try solve[injection E as<- _;exact Logic.I].
destruct(negb _)in E;[|injection E as<- _;exact Logic.I];destruct(clock s=?0)eqn:Clock;[injection E as<- _;exact Logic.I|];apply N.eqb_neq in Clock.
rewrite fix_clock_evaluate in E;destruct(evaluate(b,dec_clock s))as[[o|]u]eqn:Step.
- pose proof(Body _ _ _ Step)as Flow;destruct o;try contradiction;injection E as<- _;exact Logic.I.
- pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[dec_clock set_clock clock]in Used;exact(IH(clock u)ltac:(lia)u eq_refl t r E).
Qed.
Fixpoint ordinary_or_raise(p:prog 64) :bool:=match p with While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_or_raise q|Seq x y|If _ x y=>ordinary_or_raise x&&ordinary_or_raise y|panLang.Call(Some(_,None))_ _|panLang.Skip|Raise _ _=>true|_=>ordinary_code p end.
Lemma YuF {F} p:ordinary_or_raise p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->YaBc r.
Proof.
induction p;cbn[ordinary_or_raise];intros H st t r E;try solve[exact(YaBd _ H _ _ _ E)|discriminate H].
all:try solve[eapply(Yb95 _ _(IHp H));exact E].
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
Definition YDT:exp 64:=RField 1(Var Local(strlit "lst")).
Definition Yb96:=Cmp Lower(Var Local(strlit "i"))YDT.
Definition Yb97 {F} (s:state 64 F):=1+match eval s(Yq(strlit "lst")(strlit "i"))with|Some(Val(Word w))=>Yxg w 16|_=>0 end.
Local Opaque evaluate.
Definition Yb98 {F} name key(s:state 64 F):=1+match eval s(Yq name key)with|Some(Val(Word w))=>Yxg w 16|_=>0 end.
Lemma Yb99 {F} name key b(s t:state 64 F)i count:framed name b=true ->nested_stride key b=Some 1 ->ordinary_or_raise b=true -> @Yacw F name key b ->mapped s ->Ya s key i ->eval s(RField 1(Var Local name))=Some(ValWord count) ->evaluate(While(Cmp asm.Lower(Var Local key)(RField 1(Var Local name)))b,s)=(None,t) ->w2n count<=w2n i+(Yb98 name key s).
Proof.
intros Frame Inc Fall Inside;remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->M I Count E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s(Cmp asm.Lower(Var Local key)(RField 1(Var Local name)))=Some(ValWord(if w2n i<? w2n count then n2w 1 else n2w 0))).
{ cbn[eval];rewrite I;fold(eval s(RField 1(Var Local name)));rewrite Count;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite G in E;destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Done];[|lia].
destruct(clock s=?0)eqn:Zero;[discriminate E|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in E.
destruct(evaluate(b,dec_clock s))as[o u]eqn:Step.
pose proof(YuF _ Fall _ _ _ Step)as Ordinary.
destruct o as[res|];[destruct res;try contradiction;discriminate E|].
destruct(Inside(dec_clock s)u M Step)as(w&Addr&Room).
destruct(Yacv(dec_clock s)_ _ _ _ I Addr)as(p&Base& ->).
pose proof(YhZ _ _ _ Inc(dec_clock s)i I)as Next;rewrite Step in Next.
pose proof(Yacu _ _ _ _ _ Frame Step Logic.I)as Same.
assert(Cu:eval u(RField 1(Var Local name))=Some(ValWord count))by(cbn[eval]in Count|- *;rewrite(Ybf _ _ Frame _ _ _ Step Logic.I);exact Count).
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock dec_clock set_clock]in Used.
pose proof(IH(clock u)ltac:(lia)u t(i+n2w 1)%w eq_refl(YI _ _ _ _ Step M)Next Cu E)as Rest.
assert(Delta:(Yb98 name key u)<(Yb98 name key s)).
{ unfold Yb98;rewrite(Yact u _ _ _ _ ltac:(rewrite Same;exact Base)Next),Ya9i.
unfold dec_clock in Addr;rewrite eval_set_clock in Addr;rewrite Addr;cbn[ValWord];apply N.add_lt_mono_l,Ya25;[split;reflexivity||discriminate|exact Room]. }
rewrite Yo in Rest by(pose proof(w2n_lt count);lia);lia.
Qed.
Lemma Yb9A {F} b(s t:state 64 F)i count:framed(strlit "lst")b=true ->nested_stride(strlit "i")b=Some 1 ->ordinary_or_raise b=true -> @Yacw F(strlit "lst")(strlit "i")b ->mapped s ->Ya s(strlit "i")i ->eval s YDT=Some(ValWord count) ->evaluate(While Yb96 b,s)=(None,t) ->w2n count<=w2n i+Yb97 s.
Proof. exact(Yb99(strlit "lst")(strlit "i")b s t i count). Qed.
Import QaN Qak Qa4 QJ Qba Qa1 Qep QhO Qaz.
Definition Yb9B:=Yad4 guestFn_decode_authorizations.
Definition Yb9C:=While Yb96 Yb9B.
Definition YTM:prog 64:=panLang.Return(panLang.RStruct[Var Local(strlit "recs");YDT]).
Definition Yb9D:=Dec(strlit "i")One(Const(n2w 0))(Seq Yb9C YTM).
Example decoder_path:prefix_target(YaeT "i") [] (Yh guestFn_decode_authorizations)=Some Yb9D.
Proof. reflexivity. Qed.
Lemma Yb9E {F} (s t:state 64 F)i:Ya s(strlit "i")i ->evaluate(Yb9C,s)=(None,t) ->exists w,eval s YDT=Some(ValWord w).
Proof.
intros I E;unfold Yb9C in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold Yb96 in E;cbn[eval]in E;rewrite I in E;fold(eval s YDT)in E.
destruct(eval s YDT)as[[[w]| |]|];try discriminate E;exists w;reflexivity.
Qed.
Theorem Yb9F {F} (s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_decode_authorizations,s)=(Some(panSem.Return ret),t) ->exists array count,ret=panSem.RStruct[array;ValWord count] /\w2n count<=YjW 16/\7816*w2n count<dimword 64.
Proof.
intros M E;destruct(checked_prefix _ _ _ _ decoder_path _ _ _ _ _(reached_root _ s)E)as(u&last&R&Slots&End).
destruct(returned_decl _ _ _ _ _ _ _ End)as(zero&fin&Z&Tail&_);injection Z as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
assert(Map:mapped entry)by(change(mapped u);split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(No:@YaMh F(fun _=>False)Yb9C)by(apply YaMi;intros a b v Run;exact(YuF Yb9B eq_refl _ _ _ Run)).
destruct(YdE Yb9C YTM entry fin ret No Tail)as(z&Loop&Done).
destruct(Yb9E _ _ _ I Loop)as(count&Count).
pose proof(Yb9A Yb9B entry z(n2w 0)count eq_refl eq_refl eq_refl Yad5 Map I Count Loop)as Bound.
assert(Max:Yb97 entry<=YjW 16).
{ unfold Yb97,YjW;destruct(eval entry(Yq(strlit "lst")(strlit "i")))as[[[w]| |]|];try lia;unfold Yxg;apply N.add_le_mono_l,N.Div0.div_le_mono;lia. }
assert(EndCount:eval z YDT=Some(ValWord count))by(unfold YDT in*;cbn[eval]in Count|- *;rewrite(Ybf(strlit "lst")Yb9C eq_refl _ _ _ Loop Logic.I);exact Count).
apply Yuw in Done;cbn[YTM eval extra.OPT_MMAP]in Done;fold(eval z YDT)in Done;rewrite EndCount in Done.
destruct(FLOOKUP(locals z)(strlit "recs"))as[array|];[|discriminate Done];injection Done as<-.
exists array,count;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0 in Bound.
split;[lia|];change(YjW 16)with 1944059872 in Max;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qi2.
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
Import QT QN Qbb QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import Ql4 QaB QJ QaZ QHm.
Fixpoint exits_or_tail(p:prog 64):bool:=match p with|panLang.Call None _ _|panLang.Return _=>true|Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>exits_or_tail q|If _ l r=>exits_or_tail l&&exits_or_tail r|_=>false end.
Lemma Yb9G {F} p:exits_or_tail p=true ->forall(s t:state 64 F),evaluate(p,s)<>(None,t).
Proof.
induction p;cbn[exits_or_tail];intros Ok st t E;try discriminate Ok.
- destruct(YdV _ _ _ _ _ _ E)as(? & ? &_&R&_);eapply IHp;eassumption.
- destruct(Ya1 _ _ _ _ E)as(? &_&R);eapply IHp2;eassumption.
- apply Bool.andb_true_iff in Ok as[L R];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|];try discriminate E;destruct(negb _);[eapply IHp1|eapply IHp2];eassumption.
- destruct o;[discriminate Ok|exact(Yb8z _ _ _ _ E)].
- destruct(Yhl _ _ _ _ _ _ _ E)as(? & ? & ? & ? & ? & ? & ? &_&_&_&R&_);eapply IHp;eassumption.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];discriminate E.
Qed.
Lemma Yb9H {F} g p q(s t:state 64 F)v:exits_or_tail p=true ->evaluate(Seq(If g p panLang.Skip)q,s)=(Some(panSem.Return v),t) ->evaluate(p,s)=(Some(panSem.Return v),t) \/evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
intros End E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|rewrite evaluate_eqn in E;right;exact E].
destruct(evaluate(p,s))as[[r|]u]eqn:P;[injection E as -> ->;left;reflexivity|exfalso;exact(Yb9G p End s u P)].
Qed.
Definition Yb9I:=match Yh guestFn__collapse_branch with|Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition Yb9J:=match Yb9I with Seq _(Seq(If _ q _)_)=>q|_=>panLang.Skip end.
Definition Yb9K:exp 64:=Op Add[named "node";panLang.Const(n2w 32);Panop Mul[named "idx";panLang.Const(n2w 8)]].
End Qa7T.
Module Qa7U.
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
Import QT QU QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgn.
Definition saved_slot:=panLang.Load One(increment Ybv(n2w 32)).
Definition Yb9L:exp 64:=Op Add[Var Local(strlit "fnode");panLang.Const(n2w 32);Panop Mul[saved_slot;panLang.Const(n2w 8)]].
Definition Yb9M:=panLang.Store Yb9L(Var Local(strlit "res")).
Lemma Yb9N {F} (s:state 64 F)frame slot:Ya s Ybv frame ->memaddrs s(frame+n2w 32)%w ->memory s(frame+n2w 32)%w=panSem.Word slot ->eval s saved_slot=Some(ValWord slot).
Proof.
intros T D Cell;unfold saved_slot;cbn[eval];rewrite(Ybh _ _ _ _ T).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction].
Qed.
End Qa7U.
Module QKh.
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
Import QT QU QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa7P Qgn.
Import Parameters.
Import alist.
Import Ql4 QJ QU Qa7U Qf1.
Definition Yb9O f args:prog 64:=panLang.Call(Some(Some(Local,strlit "res"),None)) (strlit f)args.
Definition Yb9P:=Seq Yb9M(Yb9O "_collapse_branch" [named "fnode"]).
Definition Yb9Q:= [named "fnode";panLang.Load One(increment Ybv(n2w 24));saved_slot;named "res"].
Definition Yb9R:=Yb9O "_delete_ext_finish" Yb9Q.
Definition Yb9S:=Cmp Equal(panLang.Load One(increment Ybv(n2w 16))) (panLang.Const(n2w 2)).
Example unwind_branches:Yb8E=If Yb9S Yb9R Yb9P.
Proof. reflexivity. Qed.
End QKh.
Module Qo3.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ Qf1 Qnz.
Definition frame_credit limit {F} (s:state 64 F):=1+(limit-N.max scratchStart(YNv s "top"))/40.
End Qo3.
Module Qa7V.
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
Import Qep QHc Qa1 QU QaN QJ.
Local Opaque evaluate Yi.
Lemma Yb9T {F} (s t:state 64 F)ret recipient init data access auth:Ya s(strlit "recipient_regular_gas")recipient ->Ya s(strlit "init_code_gas")init ->Ya s(strlit "data_cost")data ->Ya s(strlit "access_list_cost")access ->Ya s(strlit "auth_regular_gas")auth ->evaluate(YanY,s)=(Some(panSem.Return ret),t) ->exists fl,ret=panSem.RStruct[ValWord((n2w 12000+recipient)+(init+(data+(access+auth))))%w;ValWord(n2w 0);fl].
Proof.
intros R I D A H Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(b&z&B&Tail&_).
cbn[eval OPT_MMAP]in B;rewrite R in B;change(Some(ValWord(n2w 12000+(recipient+n2w 0))%w)=Some b)in B.
rewrite(proj1 WORD_ADD_0)in B;injection B as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(reg&end_&V&Rest&_).
cbn[eval OPT_MMAP set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;cbn in V;rewrite I,D,A,H in V.
change(Some(ValWord((n2w 12000+recipient)+(init+(data+(access+(auth+n2w 0)))))%w)=Some reg)in V.
rewrite(proj1 WORD_ADD_0)in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(fl&fin&_&Done&_).
apply Yuw in Done;cbn[eval OPT_MMAP set_var set_locals locals]in Done;rewrite !FLOOKUP_UPDATE in Done;injection Done as<-;eauto.
Qed.
End Qa7V.
Module Q4B.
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
Import QHc QU QaN Qak Qdc QJ.
Local Opaque evaluate Yi.
Definition Yb9U:=match declaration_named(strlit "auth_regular_gas")Y7I with|Some(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition YwQ off:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");Const(n2w off)]):exp 64.
Example auth_branch_shape:Yb9U=If(Cmp asm.Equal(YwQ 0)(Const(n2w 4))) (Assign Local(strlit "auth_regular_gas")(Panop Mul[Const(n2w 7816);YwQ 280]))Skip.
Proof. reflexivity. Qed.
Lemma Yb9V {F} (s t:state 64 F)count:eval s(YwQ 0)=Some(ValWord(n2w 4)) ->eval s(YwQ 280)=Some(ValWord count) ->evaluate(Yb9U,s)=(None,t) ->Ya t(strlit "auth_regular_gas") (n2w 7816*count)%w.
Proof.
intros Tag Amount E;rewrite auth_branch_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
fold(eval s(YwQ 0))in E;rewrite Tag in E.
change(evaluate(Assign Local(strlit "auth_regular_gas")(Panop Mul[Const(n2w 7816);YwQ 280]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP option.OPTION_BIND]in E.
fold(eval s(YwQ 280))in E;rewrite Amount in E.
set(value:=ValWord(n2w 7816*count)%w).
change((if is_valid_value s Local(strlit "auth_regular_gas")value then(None,set_kvar Local(strlit "auth_regular_gas")value s)else(Some(@Error 64),s))=(None,t))in E.
destruct(is_valid_value s Local _ value)eqn:Valid in E;[|discriminate E].
injection E as<-;unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Yb9W:=match declaration_named(strlit "floor_tokens_in_calldata")Y7I with Some p=>p|None=>Skip end.
Definition Yb9X:=Seq Yb9U Yb9W.
Import alist.
Import Qaj.
Definition tx_key:=strlit "tx".
Definition Y2n:=strlit "sender".
Lemma Yb9Y {F} (s:state 64 F)f actuals p ls sh decl shape:OPT_MMAP(eval s)YaeQ=Some actuals ->FLOOKUP Yi f=Some([(tx_key,One);(Y2n,One)],(decl,shape)) ->code s=Yi ->lookup_code(code s)f actuals=Some(p,(ls,sh)) ->FLOOKUP ls tx_key=FLOOKUP(locals s)tx_key.
Proof.
intros A D C L;cbn[YaeQ loc OPT_MMAP eval option.OPTION_BIND]in A.
unfold tx_key,Y2n in*.
destruct(FLOOKUP(locals s)(strlit "tx"))as[v|];[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "sender"))as[w|];[injection A as<-|discriminate A].
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as _<- _|discriminate L].
cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition fee_mark(p:prog 64):=match p with Seq(If _(Assign Local nm _)_)_=>bool_decide(nm=strlit "auth_regular_gas")|_=>false end.
Lemma Yb9Z {F} (a b:state 64 F):FLOOKUP(locals a)tx_key=FLOOKUP(locals b)tx_key ->Yx a=Yx b ->memaddrs a=memaddrs b ->forall off,eval a(YwQ off)=eval b(YwQ off).
Proof.
intros Ptr M Dom off;unfold YwQ;cbn[eval OPT_MMAP option.OPTION_BIND];unfold tx_key in Ptr;rewrite Ptr.
destruct(FLOOKUP(locals b)(strlit "tx"))as[[[x]| |]|];try reflexivity.
cbn[ValWord mem_load mem_load_f is_wf_shape];pose proof(f_equal fst M)as Mem;change(memory a=memory b)in Mem.
rewrite Dom,Mem;reflexivity.
Qed.
End Q4B.
Module Q7v.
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
Import Qep QHc QhO Qa1 QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QbB QaZ Qfy QhI Qaa QQ QfC QcE.
Import Parameters SourceSemantics.
Definition Yb9a:=Yh guestFn_count_tokens_in_data.
Definition Yb9b:exp 64:=Op asm.Add[loc "p";loc "i"].
Definition zero_test:exp 64:=Cmp asm.Equal(LoadByte Yb9b)(Const(n2w 0)).
Definition inc k:prog 64:=Assign Local(strlit k)(increment(strlit k)(n2w 1)).
Definition Yb9c:=Seq(If zero_test(inc "zeros")Skip)(inc "i").
Definition Yb9d:exp 64:=Cmp asm.Lower(loc "i")(loc "n").
Definition Yb9e:=While Yb9d Yb9c.
Lemma Yb9f {F} k(s t:state 64 F)w:Ya s(strlit k)w ->evaluate(inc k,s)=(None,t) ->t=set_var(strlit k)(ValWord(w+n2w 1)%w)s.
Proof. intros H E;destruct(YcZ _ _ _ _ E)as(v&V& ->);rewrite(Ybh _ _ _ _ H)in V;injection V as<-;reflexivity. Qed.
Lemma Yb9g {F} (s t:state 64 F)p i n z:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->Ya s(strlit "zeros")z ->w2n z<=w2n i ->w2n i<w2n n ->evaluate(Yb9c,s)=(None,t) ->exists zz,Ya t(strlit "i")(i+n2w 1)%w/\Ya t(strlit "zeros")zz/\ w2n zz<=w2n i+1/\sourceBase<=w2n(p+i)%w<heapEnd.
Proof.
intros M P I Nn Z Zi Lt E;destruct(Ya1 _ _ _ _ E)as(m&Test&Add).
assert(Addr:eval s Yb9b=Some(ValWord(p+i)%w)).
{ cbn[Yb9b loc eval OPT_MMAP];rewrite P,I;change(Some(ValWord(p+(i+n2w 0))%w)=Some(ValWord(p+i)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Read:exists v,eval s(LoadByte Yb9b)=Some v).
{ pose proof Test as T;rewrite evaluate_eqn in T;cbn[evaluate_body zero_test eval]in T;rewrite Addr in T;cbn[ValWord]in T;cbn[eval];rewrite Addr;cbn[ValWord];destruct(mem_load_byte _ _ _ _);[eauto|discriminate T]. }
destruct Read as(v&V);destruct(Ya7L true _ _ _(proj2 M)V)as(a&A&Range);rewrite Addr in A;injection A as<-.
assert(Im:Ya m(strlit "i")i)by(unfold Ya;rewrite(QaO.Ybf(strlit "i") (If zero_test(inc "zeros")Skip)eq_refl _ _ _ Test Logic.I);exact I).
pose proof(Yb9f _ _ _ _ Im Add)as ->.
destruct(Yq3 _ _ _ _ Test)as[(a&_&_&B)| ->].
- pose proof(Yb9f _ _ _ _ Z B)as ->;exists(z+n2w 1)%w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[rewrite Yo;pose proof(w2n_lt n);lia|exact Range]]].
- exists z;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity||lia.
Qed.
Lemma Yb9h {F} (s t:state 64 F)p i n z:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->Ya s(strlit "zeros")z ->w2n z<=w2n i ->w2n i<=w2n n ->evaluate(Yb9e,s)=(None,t) ->exists zz,Ya t(strlit "zeros")zz/\Ya t(strlit "n")n/\w2n zz<=w2n n/\w2n n<=w2n i+Yxg(p+i)%w 1.
Proof.
remember(clock s)as fuel;revert s t i z Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i z ->M P I Nn Z Zi In E;unfold Yb9e in E;rewrite evaluate_eqn in E;cbn[evaluate_body Yb9d loc eval]in E;rewrite I,Nn in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as<-;exists z;repeat split;assumption||lia. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yb9c,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YiI Yb9c eq_refl _ _ _ Step)as Flow;destruct r;contradiction||discriminate E. }
destruct(Yb9g(dec_clock s)u p i n z M P I Nn Z Zi Lt Step)as(zz&Next&Zz&Fit&Range).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "p")Yb9c eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:Ya u(strlit "n")n)by(unfold Ya;rewrite(QaO.Ybf(strlit "n")Yb9c eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;apply N.eqb_neq in Clock;cbn[clock set_clock dec_clock]in Cl.
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w zz eq_refl(YI _ _ _ _ Step M)Pu Next Nu Zz ltac:(lia)ltac:(lia)E)as(last&Lz&Ln&Small&Budget).
pose proof(Ya25(p+i)%w 1 ltac:(split;reflexivity||discriminate)Range)as Dec.
rewrite WORD_ADD_ASSOC in Budget;exists last;repeat split;assumption||lia.
Qed.
Definition Yb9i:exp 64:=Op asm.Add[loc "zeros";Panop Mul[Op asm.Sub[loc "n";loc "zeros"];Const(n2w 4)]].
Theorem Yb9j {F} (s t:state 64 F)p n ret:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yb9a,s)=(Some(panSem.Return ret),t) ->exists tokens,ret=ValWord tokens/\w2n n<=YjW 1/\w2n n<=w2n tokens<=4*w2n n.
Proof.
intros M P Nn Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(z&u& [= <-] &A&_).
destruct(returned_decl _ _ _ _ _ _ _ A)as(i&v& [= <-] &B&_).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq Yb9e(panLang.Return Yb9i),start)=(Some(panSem.Return ret),v))in B.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(Yb9e,start))as[[r|]last]eqn:Loop.
{ injection B as ->_;exfalso;assert(No:@YaMh F(fun _=>False)Yb9e)by(apply YaMi;intros a b rv H;exact(YiI Yb9c eq_refl _ _ _ H));exact(No _ _ _ Loop). }
assert(Ps:Ya start(strlit "p")p)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ns:Ya start(strlit "n")n)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nn).
assert(Is:Ya start(strlit "i")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Zs:Ya start(strlit "zeros")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yb9h start last p(n2w 0)n(n2w 0)M Ps Is Ns Zs ltac:(lia)ltac:(apply N.le_0_l)Loop)as(zz&Z&Nn' &Le&Bound).
assert(Cap:w2n n<=YjW 1).
{ change(w2n n<=0+Yxg(p+n2w 0)%w 1)in Bound;unfold Yxg in Bound;unfold YjW;rewrite !N.div_1_r in*;lia. }
apply Yuw in B;cbn[Yb9i loc eval OPT_MMAP option.OPTION_BIND]in B;rewrite Z,Nn',Z in B.
change(Some(ValWord(zz+((n-zz)*n2w 4+n2w 0))%w)=Some ret)in B;rewrite(proj1 WORD_ADD_0)in B;injection B as<-.
eexists;split;[reflexivity|split;[exact Cap|]].
assert(Small:4*w2n n<dimword 64)by(change(w2n n<=31104957929)in Cap;change(4*w2n n<2^64);lia).
unfold word_add,word_mul;rewrite !w2n_n2w;rewrite word_sub_w2n by(apply WORD_LS;lia).
change(4 mod dimword 64)with 4;rewrite(N.mod_small((w2n n-w2n zz)*4))by lia;rewrite N.mod_small by lia;lia.
Qed.
Import alist.
Import Qc8 Qaj QcY Q4B.
Definition Yb9k:=match declaration_named(strlit "data_cost")Y7I with Some p=>p|None=>Skip end.
Definition Yb9l:=match Yb9k with Dec _ _ _ b=>b|_=>Skip end.
Theorem Yb9m {F} (s t:state 64 F)ret:mapped s ->evaluate(Y7I,s)=(Some(panSem.Return ret),t) ->exists u last d n,reached Y7I s Yb9l u/\evaluate(Yb9l,u)=(Some(panSem.Return ret),last) /\ FLOOKUP(locals u)tx_key=FLOOKUP(locals s)tx_key/\Yx u=Yx s/\Ya u(strlit "data_n")n/\w2n n<=YjW 1/\Ya u(strlit "data_cost")d/\ w2n d<=16*w2n n.
Proof.
intros M E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ptr&a&P&A&_).
destruct(Yhi _ _ _ P)as(p& ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(len&b&Nn&B&_).
destruct(Yhi _ _ _ Nn)as(n& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Site:reached Y7I s(DecCall(strlit "tokens_in_calldata")One(strlit "count_tokens_in_data") [loc "data";loc "data_n"]Yb9k)start).
{ unfold start;eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact P|reflexivity]]|eapply dec_run;[exact Nn|reflexivity]]. }
destruct(Yzo _ _ _ _ _ _ _ _ _ _ Site B)as(vs&pc&ls&rt&val&mid&end_&Args&Look&Enter&Call&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "count_tokens_in_data")=Some([(strlit "p",One);(strlit "n",One)],(Yb9a,One)))by(vm_compute;reflexivity).
cbn[loc eval OPT_MMAP option.OPTION_BIND]in Args;unfold start in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args;injection Args as<-.
assert(C:code start=Yi)by apply M.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Pc:Ya child(strlit "p")p)by(unfold Ya,child;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:Ya child(strlit "n")n)by(unfold Ya,child;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yb9j child mid _ _ _ M Pc Nc Call)as(tok& -> &Cap&Lo&Hi).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&z&V&Body&_).
cbn[eval OPT_MMAP set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as<-.
assert(At:reached Y7I s Yb9l(set_var(strlit "data_cost")(ValWord(tok*n2w 4)%w)(set_var(strlit "tokens_in_calldata")(ValWord tok)(set_locals(locals start)mid)))).
{ eapply reached_child;[exact Cont|eapply dec_run;[cbn[eval OPT_MMAP set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]]. }
eexists _,z,(tok*n2w 4)%w,n;split;[exact At|split;[exact Body|]].
split;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Ygj no_reads(@YhD F)Yb9a eq_refl child mid _(proj1 M)Call)|].
split;[unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact Cap|split]].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 4:word 64))with 4;rewrite N.mod_small;[lia|change(w2n n<=31104957929)in Cap;change(w2n tok*4<2^64);lia].
Qed.
End Q7v.
Module Q7w.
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
Import QHc QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ.
Definition recipient:=strlit "recipient_regular_gas".
Definition init_code:=strlit "init_code_gas".
Definition recipient_site:=match declaration_named recipient Y7I with Some p=>p|_=>Skip end.
Definition recipient_choice:=match recipient_site with Dec _ _ _(Dec _ _ _(Seq p _))=>p|_=>Skip end.
Definition recipient_test:=match recipient_choice with If g _ _=>g|_=>Const(n2w 0)end.
Definition Yb9n:=match recipient_choice with If _ _ q=>q|_=>Skip end.
Definition Yb9o:=match recipient_site with Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>Skip end.
Definition Yb9p:exp 64:=Panop Mul[Const(n2w 2);Shift ast.Lsr(increment(strlit "data_n")(n2w 31))(Const(n2w 5))].
Lemma Yb9q {F} (s:state 64 F)v:eval s Yb9p=Some v ->exists w,v=ValWord w/\w2n w<2^60.
Proof.
unfold Yb9p;cbn[eval OPT_MMAP option.OPTION_BIND];fold(eval s(increment(strlit "data_n")(n2w 31))).
destruct(eval s(increment(strlit "data_n")(n2w 31)))as[[[x]| |]|];try discriminate.
intro V;change(Some(ValWord((n2w 2)*word_lsr x 5)%w)=Some v)in V;injection V as<-;eexists;split;[reflexivity|].
unfold word_mul;rewrite w2n_n2w,w2n_lsr;change((2*(w2n x/32))mod(2^64)<2^60).
pose proof(w2n_lt x);change(w2n x<2^64)in H;rewrite N.mod_small;lia.
Qed.
Definition Yb9r {F} (s:state 64 F):=exists r i,Ya s recipient r/\Ya s init_code i/\w2n r<=12000/\w2n i<2^60.
Lemma Yb9s {F} (s t:state 64 F):Ya s recipient(n2w 0) ->Ya s init_code(n2w 0) ->evaluate(recipient_choice,s)=(None,t) ->Yb9r t.
Proof.
intros R I E.
change(evaluate(If recipient_test(Seq(Assign Local recipient(Const(n2w 12000)))(Assign Local init_code Yb9p))Yb9n,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(Ya1 _ _ _ _ E)as(u&A&B);destruct(YcZ _ _ _ _ A)as(v& [= <-] & ->).
destruct(YcZ _ _ _ _ B)as(val&V& ->);destruct(Yb9q _ _ V)as(n& -> &Bound).
exists(n2w 12000),n;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try reflexivity;exact Bound.
- destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&_&_&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Rs:Ya start recipient(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
assert(Is:Ya start init_code(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(Il:Ya last init_code(n2w 0))by(unfold Ya;lazymatch type of Body with evaluate(?p,_)=_=>rewrite(QaO.Ybf init_code p eq_refl _ _ _ Body Logic.I)end;exact Is).
assert(Rl:exists n,Ya last recipient n/\ w2n n<=12000).
{ destruct(Yq3 _ _ _ _ Body)as[(a&_&_&Run)| ->];[|exists(n2w 0);split;[exact Rs|vm_compute;discriminate]].
destruct(Ya1 _ _ _ _ Run)as(tmp&A&More);destruct(YcZ _ _ _ _ A)as(v' & [= <-] & ->).
destruct(Yq3 _ _ _ _ More)as[(b&_&_&Add)| ->].
- destruct(YcZ _ _ _ _ Add)as(v' &Sum& ->);cbn[eval OPT_MMAP set_var set_locals locals option.OPTION_BIND]in Sum;rewrite FLOOKUP_UPDATE in Sum;injection Sum as<-.
eexists;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate].
- exists(n2w 3000);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;discriminate]. }
destruct Rl as(n&Nn&Small);exists n,(n2w 0);split;[apply Ycw;[discriminate|exact Nn]|split;[apply Ycw;[discriminate|exact Il]|split;[exact Small|reflexivity]]].
Qed.
End Q7w.
Module Qdj.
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
Import QN QT Qap QaA QbY QmO Qaj QaN QJ Qak QaI.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Lemma Yb9t {F} f args tag key handler(s t:state 64 F)k:ends_in_return handler=true ->let cmd:=Call(Some(None,Some(tag,(key,handler))))f args in evaluate(cmd,s)=(None,t) ->source_work YF cmd s=Some k ->exists pc ls sh value mid j,entry_call s f args pc ls sh/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\ source_work YF pc(set_locals ls(dec_clock s))=Some j/\ Yx t=Yx mid/\k=YF cmd+j.
Proof.
intros NoFall;cbn zeta;intros Run Work;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite YaW in Work;cbn[work_layer]in Work;unfold Yhk in Work.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:C;[destruct r|];try discriminate Run.
- destruct(negb _)eqn:Good in Run;[discriminate Run|];injection Run as<-.
destruct(source_work YF pc(set_locals ls(dec_clock s)))as[j|]eqn:J;[|discriminate Work].
exists pc,ls,sh,v,mid,j;split;[exists vs;auto|split;[exact C|split;[exact J|split;[reflexivity|]]]].
injection Work as<-;lia.
- destruct(bool_decide _)in Run;[|discriminate Run];destruct(FLOOKUP _ _)in Run;[|discriminate Run].
destruct(_&&_)%bool in Run;[|discriminate Run];exfalso;eapply(Yap1 _ NoFall _ _ Run).
Qed.
Local Lemma Yb9u {F} key sh e b(s t:state 64 F)k:evaluate(Dec key sh e b,s)=(None,t) ->source_work YF(Dec key sh e b)s=Some k ->exists v u j,evaluate(b,set_var key v s)=(None,u) /\source_work YF b(set_var key v s)=Some j/\ Yx t=Yx u/\k=YF(Dec key sh e b)+j/\child_run(Dec key sh e b)s b(set_var key v s).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s e)as[v|]eqn:V;[|discriminate E];destruct(bool_decide _)eqn:Shape in E,W;[|discriminate E].
set(st:=set_var key v s);change(set_locals(locals s|+ (key,v))s)with st in*.
destruct(evaluate(b,st))as[r u]eqn:Run;injection E as -> <-.
rewrite<-YaW in W;destruct(source_work YF b st)as[j|]eqn:J;[|discriminate].
exists v,u,j;split;[exact Run|split;[exact J|split;[reflexivity|split;[injection W as<-;reflexivity|apply dec_run;[exact V|apply bool_decide_spec in Shape;exact Shape]]]]].
Qed.
Definition Yb9v:=Yh guestFn_state_snapshot.
Local Lemma Yb9w {F} (s t:state 64 F)rv j:evaluate(Yb9v,s)=(Some(panSem.Return rv),t) ->source_work YF Yb9v s=Some j ->Yx t=Yx s/\j=2.
Proof.
intros E W;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return rv),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-|discriminate E].
unfold Yb9v in W;rewrite YaW in W;change(Some 2=Some j)in W;congruence|| (injection W as<-;split;reflexivity).
Qed.
Local Lemma Yb9x {F} b(s t:state 64 F)k:code s=Yi ->let cmd:=DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]b in evaluate(cmd,s)=(None,t) ->source_work YF cmd s=Some k ->exists(u last:state 64 F)j,code u=Yi/\Yx u=Yx s/\evaluate(b,u)=(None,last) /\ source_work YF b u=Some j/\Yx t=Yx last/\k=3+j/\memaddrs u=memaddrs s/\child_run cmd s b u.
Proof.
intros C;cbn zeta;intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
cbn[OPT_MMAP option.OPTION_BIND]in E,W.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9v,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Clk;[discriminate E|];rewrite fix_clock_evaluate in E.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yb9v,en))as[[r|]mid]eqn:S;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes in E,W;[|discriminate E].
set(u:=set_var(strlit "prep_snapshot")v(set_locals(locals s)mid))in*.
destruct(evaluate(b,u))as[r last]eqn:End_;injection E as -> <-.
destruct(YaD YF Yb9v en)as[p P];destruct(Yb9w _ _ _ _ S P)as(Mem& ->).
destruct(YaD YF b u)as[j J];rewrite P,J in W.
exists u,last,j;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C)|split;[exact Mem|split;[exact End_|split;[exact J|split;[reflexivity|split;[injection W as<-;change(1+(2+j)=3+j);lia|split;[exact(proj1(evaluate_invariants _ _ _ _ S))|]]]]]]].
apply Bool.andb_true_iff in Shapes as[Sh Rt];apply bool_decide_spec in Sh;apply bool_decide_spec in Rt.
eapply continuation_run with(body:=Yb9v) (ls:=ls) (rt:=sh);[exists[];split;[reflexivity|split;[exact L|apply N.eqb_neq,Clk]]|exact S|exact Sh|exact Rt].
Qed.
Definition Yb9y:=match preparation with If g _ _=>g|_=>Const(n2w 0)end.
Definition Yb9z:=match preparation with If _(DecCall _ _ _ _(Dec _ _ e _))_=>e|_=>Const(n2w 0)end.
Definition YkN:=match preparation with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Call(Some(_,Some(_,(_,h))))_ _))))_=>h|_=>Skip end.
Definition YKu:prog 64:=Call(Some(None,Some(strlit "EvmErr",(strlit "perr",YkN))))(strlit "depth0_prepare")[].
Definition YbA0:=Dec(strlit "perr")One(Const(n2w 0))YKu.
Definition YbA1:=Dec(strlit "prep_reservoir")One Yb9z YbA0.
Definition Y8H:=DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]YbA1.
Example prep_shape:preparation=If Yb9y Y8H Skip/\ends_in_return YkN=true.
Proof. split;reflexivity. Qed.
Definition Ya0:=Yh guestFn_depth0_prepare.
Definition YbA2:=YF preparation+3+YF YbA1+YF YbA0+YF YKu.
Definition YbA3:=YF preparation+1.
Theorem YCs {F} (s t:state 64 F)k:code s=Yi ->evaluate(preparation,s)=(None,t) ->source_work YF preparation s=Some k -> (Yx t=Yx s/\k=YbA3) \/exists(entry finish:state 64 F)value j,code entry=Yi/\Yx entry=Yx s/\ evaluate(Ya0,entry)=(Some(panSem.Return value),finish) /\source_work YF Ya0 entry=Some j/\ Yx t=Yx finish/\k=YbA2+j/\memaddrs entry=memaddrs s/\reached preparation s Ya0 entry.
Proof.
intros C E W;rewrite(proj1 prep_shape)in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;destruct(eval s Yb9y)as[[[v]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Test.
2:{ rewrite(evaluate_eqn Skip)in E;injection E as<-;left;split;[reflexivity|injection W as<-;reflexivity]. }
rewrite<-YaW in W;destruct(source_work YF Y8H s)as[a|]eqn:A;[|discriminate W].
injection W as<-;destruct(Yb9x YbA1 s t a C E A)as(u&last&b&Cu&Mu&Run&B&Mt& -> &Dom&Snap).
destruct(Yb9u _ _ _ _ _ _ _ Run B)as(v1&z&c&Run1&P&Ml& -> &Res).
destruct(Yb9u _ _ _ _ _ _ _ Run1 P)as(v2&end_&d&Run2&Q&Mz& -> &Err).
destruct(Yb9t _ _ _ _ _ _ _ _(proj2 prep_shape)Run2 Q)as(pc&ls&sh&value&mid&j& (vs&Args&Look&Clock) &Call&J&End& ->).
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya0,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code(code ?st)_ _=_=>pose proof(Yak st _ _ _ _ _ _ _ _ Cu Fn Look)as Eq end.
subst pc;lazymatch type of Call with evaluate(_,?en)=_=>right;exists en,mid,value,j end.
split;[exact Cu|split;[exact Mu|split;[exact Call|split;[exact J|split;[etransitivity;[exact Mt|etransitivity;[exact Ml|etransitivity;eassumption]]|]]]]].
split;[change(7+(3+(5+(2+(1+j))))=18+j);lia|split;[exact Dom|]].
assert(Arm:reached preparation s Y8H s).
{ rewrite(proj1 prep_shape);pose proof(branch_run Yb9y Y8H Skip s v G)as Ch;rewrite Test in Ch;eapply reached_child;[apply reached_root|exact Ch]. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Arm|exact Snap]|exact Res]|exact Err]|].
eapply called_run with(rt:=sh);exists vs;auto.
Qed.
Theorem YbA4 {F} (s t:state 64 F)k:code s=Yi ->evaluate(preparation,s)=(None,t) ->source_work YF preparation s=Some k -> (Yx t=Yx s/\k=YbA3) \/exists(entry finish:state 64 F)value j,code entry=Yi/\Yx entry=Yx s/\ evaluate(Ya0,entry)=(Some(panSem.Return value),finish) /\source_work YF Ya0 entry=Some j/\ Yx t=Yx finish/\k=YbA2+j.
Proof.
intros C E W;destruct(YCs _ _ _ C E W)as[Skip|(u&v&value&j&Cu&Mu&Run&Work&Mt&Cost&_)].
- left;exact Skip.
- right;exists u,v,value,j;repeat first[assumption|split].
Qed.
End Qdj.
Module QhF.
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
Import Qbq Qa2 ProtectedGlobal Qdj QaI Qap QaA.
  Definition YbA5:=List.map strlit["trap_with";"alloc";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";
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
Definition YbA6:=fmap mlstring bool.
Definition enabled(tab:YbA6)f:=match FLOOKUP tab f with Some b=>b|None=>false end.
Definition check_name key(tab:YbA6)name:=match FLOOKUP Yi name with|Some(_,(p,_))=>tab|+ (name,call_global_check key(enabled tab)p)|None=>tab end.
Definition YGl key:=List.fold_left(check_name key)YbA5 FEMPTY.
Local Opaque Yi evaluate.
Lemma YbA7 {F} key tab name:@global_env key F(enabled tab) ->@global_env key F(enabled(check_name key tab name)).
Proof.
intros Env f;unfold check_name;destruct(FLOOKUP Yi name)as[[args[p sh]]|]eqn:L;[|exact(Env f)].
unfold enabled at 1;rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|N];[|exact(Env f)].
intros Q vs pc ls rt Look;unfold lookup_code in Look;rewrite L in Look;destruct(_&&_)%bool in Look; [injection Look as<- _ _|discriminate Look];exact(YbP key _ Env p Q).
Qed.
Lemma YnB {F} key:@global_env key F(enabled(YGl key)).
Proof.
unfold YGl;apply(Qbq.Ypf(check_name key) (fun tab=>@global_env key F(enabled tab)));[apply YbA7|intros f Bad;discriminate Bad].
Qed.
Example depth_frame_keys:call_global_check(strlit "ev") (enabled(YGl(strlit "ev")))Ya0=true/\ call_global_check(strlit "cur_cont") (enabled(YGl(strlit "cur_cont")))Ya0=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque YGl YbA5 Ya0.
Lemma YMz {F} (s t:state 64 F):code s=Yi ->evaluate(preparation,s)=(None,t) ->forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key Key;destruct(YaD YF preparation s)as(j&J).
destruct(YbA4 _ _ _ C Run J)as[(MG&_)|(u&v&value&k&Cu&Mu&E&W&Mt&_)].
- injection MG as _ G;rewrite G;reflexivity.
- injection Mu as _ Gu;injection Mt as _ Gt;rewrite Gt,<-Gu.
destruct Key as[->| ->].
+exact(YbP _ _(@YnB F _)_(proj1 depth_frame_keys)u v _ Cu E).
+exact(YbP _ _(@YnB F _)_(proj2 depth_frame_keys)u v _ Cu E).
Qed.
End QhF.
Module QWH.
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
Import QhO Qa1 QU QaN Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ QaD Q7w Qfy Q4B Qaa QQ Qc8 QhI QZ QcE.
Import Parameters SourceSemantics.
Definition access_key:=strlit "access_list_cost".
Definition YbA8:=strlit "tokens_in_access_list".
Definition count_address:exp 64:=Op asm.Add[loc "recs";Panop Mul[loc "i";Const(n2w 24)];Const(n2w 16)].
Definition YbA9:=match Yb9o with Dec _ _ _(Dec _ _ _(Seq(If _(Dec _ _ _(Dec _ _ _(Dec _ _ _ l)))_)_))=>l|_=>Skip end.
Definition YbAA:=match YbA9 with While _ b=>b|_=>Skip end.
Example price_loop_form:YbA9=While(Cmp asm.Lower(loc "i")(loc "n"))YbAA.
Proof. reflexivity. Qed.
Definition YlR(p i:word 64):=(p+(i*n2w 24+n2w 16))%w.
Lemma YbAB {F} (s:state 64 F)p i:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->eval s count_address=Some(ValWord(YlR p i)).
Proof. intros P I;cbn[count_address loc eval OPT_MMAP];rewrite P,I;unfold YlR;reflexivity. Qed.
Lemma priced_row {F} (s t:state 64 F)p i a b:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s access_key(n2w a) ->Ya s YbA8(n2w b) ->evaluate(YbAA,s)=(None,t) ->exists ns,sourceBase<=w2n(YlR p i)<heapEnd/\memory s(YlR p i)=panSem.Word ns/\Ya t(strlit "i")(i+n2w 1)%w/\ Ya t access_key(n2w(a+(2900+2000*w2n ns))) /\Ya t YbA8(n2w(b+(80+128*w2n ns))) /\memory t=memory s.
Proof.
intros M P I A B E;destruct(YdV _ _ _ _ _ _ E)as(v&last&V&Body& ->).
change(eval s(panLang.Load One count_address)=Some v)in V;destruct(Yhi _ _ _ V)as(ns& ->).
pose proof(Ym0 _ _ _ _(YbAB _ _ _ P I)V)as Cell.
destruct(Ya7L false count_address s _(proj2 M)V)as(addr&Addr&Inside);rewrite(YbAB _ _ _ P I)in Addr;injection Addr as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Body)as(u&Raw&More);destruct(Ya1 _ _ _ _ More)as(z&Tok&Advance).
destruct(YcZ _ _ _ _ Raw)as(v&R& ->);destruct(YcZ _ _ _ _ Tok)as(w&T& ->).
cbn[eval OPT_MMAP set_var set_locals locals]in R;unfold start in R;cbn[set_var set_locals locals]in R;rewrite !FLOOKUP_UPDATE in R;rewrite A in R.
change(Some(ValWord(n2w a+(n2w 2900+(ns*n2w 2000+n2w 0)))%w)=Some v)in R;injection R as<-.
unfold start in T;cbn[eval OPT_MMAP set_var set_locals locals]in T;rewrite !FLOOKUP_UPDATE in T;rewrite B in T.
change(Some(ValWord(n2w b+(n2w 80+(ns*n2w 128+n2w 0)))%w)=Some w)in T;injection T as<-.
destruct(YcZ _ _ _ _ Advance)as(x&Inc& ->);unfold start in Inc;cbn[eval OPT_MMAP set_var set_locals locals]in Inc;rewrite !FLOOKUP_UPDATE in Inc;rewrite I in Inc.
change(Some(ValWord(i+(n2w 1+n2w 0))%w)=Some x)in Inc;injection Inc as<-.
exists ns;split;[exact Inside|split;[exact Cell|]];repeat rewrite(proj1 WORD_ADD_0).
split;[apply Ycw;[discriminate|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]|].
split;[apply Ycw;[discriminate|]|split;[apply Ycw;[discriminate|]|reflexivity]];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite !N.mul_comm with(m:=w2n ns);rewrite<-!word_add_n2w,<-!word_mul_n2w,n2w_w2n;reflexivity.
Qed.
Inductive counted_rows(m:word 64->word_lab 64) (p:word 64) (limit:N):N->list N->Prop:= |YbAC:counted_rows m p limit limit[] |rows_next j w ws:j<limit ->sourceBase<=w2n(YlR p(n2w j))<heapEnd ->m(YlR p(n2w j))=panSem.Word w ->counted_rows m p limit(j+1)ws ->counted_rows m p limit j(w2n w::ws).
Definition slots(ws:list N):=fold_right N.add 0 ws.
Definition YbAD ws:=2900*list.LENGTH ws+2000*slots ws.
Definition YbAE ws:=80*list.LENGTH ws+128*slots ws.
Definition access_price ws:=YbAD ws+16*YbAE ws.
Lemma YbAF ws:access_price ws=4180*list.LENGTH ws+4048*slots ws.
Proof. unfold access_price,YbAD,YbAE;lia. Qed.
Lemma priced_loop {F} (s t:state 64 F)p i n a b:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "n")n ->Ya s access_key(n2w a) ->Ya s YbA8(n2w b) ->w2n i<=w2n n ->evaluate(YbA9,s)=(None,t) ->exists ws,counted_rows(memory s)p(w2n n)(w2n i)ws/\ Ya t access_key(n2w(a+YbAD ws)) /\Ya t YbA8(n2w(b+YbAE ws)).
Proof.
remember(clock s)as fuel;revert s t i a b Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i a b ->M P I Nn A B In E;rewrite price_loop_form,evaluate_eqn in E;cbn[evaluate_body eval loc]in E;rewrite I,Nn in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as<-;exists[];split;[replace(w2n i)with(w2n n)by lia;constructor|];change(YbAD[])with 0;change(YbAE[])with 0;rewrite !N.add_0_r;auto. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YbAA,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YiI YbAA eq_refl _ _ _ Step)as Flow;destruct r;contradiction||discriminate E. }
destruct(priced_row(dec_clock s)u p i a b M P I A B Step)as(w&Inside&Read&Next&Raw&Tok&Mem).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")YbAA eq_refl _ _ _ Step Logic.I);exact P).
assert(Nu:Ya u(strlit "n")n)by(unfold Ya;rewrite(QaO.Ybf(strlit "n")YbAA eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;pose proof(w2n_lt n);lia).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w _ _ eq_refl(YI _(dec_clock s)_ _ Step M)Pu Next Nu Raw Tok ltac:(lia)E)as(ws&Rows&EndA&EndB).
exists(w2n w::ws);split.
- constructor;[exact Lt|rewrite n2w_w2n;exact Inside|rewrite n2w_w2n;exact Read|rewrite<-Inc;change(memory u=memory s)in Mem;rewrite<-Mem;exact Rows].
- unfold YbAD,YbAE,slots in*;cbn[list.LENGTH fold_right];split;lazymatch goal with|- Ya _ ?key(n2w ?k)=>lazymatch goal with H:Ya t key(n2w ?v) |- _=>replace k with v by lia;exact H end end.
Qed.
Definition YbAG:=match Yb9o with Dec _ _ _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>Skip end.
Definition YbAH:=Cmp asm.NotEqual(YwQ 0)(Const(n2w 0)).
Definition YbAI:prog 64:=Assign Local access_key(Op asm.Add[Var Local access_key;Panop Mul[Var Local YbA8;Const(n2w 16)]]).
Definition YbAJ {F} (s:state 64 F)ws:= (ws=[] /\eval s(YwQ 0)=Some(ValWord(n2w 0))) \/exists p n,eval s(YwQ 208)=Some(ValWord p) /\eval s(YwQ 216)=Some(ValWord n) /\ counted_rows(memory s)p(w2n n)0 ws.
Lemma YbAK {F} (s t:state 64 F):mapped s ->Ya s access_key(n2w 0) ->Ya s YbA8(n2w 0) ->evaluate(YbAG,s)=(None,t) ->exists p n ws,eval s(YwQ 208)=Some(ValWord p) /\eval s(YwQ 216)=Some(ValWord n) /\ counted_rows(memory s)p(w2n n)0 ws/\Ya t access_key(n2w(YbAD ws)) /\Ya t YbA8(n2w(YbAE ws)).
Proof.
intros M A B E;destruct(YdV _ _ _ _ _ _ E)as(pv&u&P&U& ->);destruct(Yhi _ _ _ P)as(p& ->).
destruct(YdV _ _ _ _ _ _ U)as(nv&v&Nn&V& ->);destruct(Yhi _ _ _ Nn)as(n& ->).
destruct(YdV _ _ _ _ _ _ V)as(iv&last& [= <-] &Loop& ->).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Ns:eval s(YwQ 216)=Some(ValWord n)).
{ change(eval(set_var(strlit "recs")(ValWord p)s)(YwQ 216)=Some(ValWord n))in Nn;rewrite(Yb9Z(set_var(strlit "recs")(ValWord p)s)s ltac:(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)eq_refl eq_refl)in Nn;exact Nn. }
assert(Prices:exists ws,counted_rows(memory s)p(w2n n)0 ws/\Ya last access_key(n2w(YbAD ws)) /\Ya last YbA8(n2w(YbAE ws))).
{ apply(priced_loop start last p(n2w 0)n 0 0);try exact Loop;try exact M;try apply N.le_0_l;unfold Ya,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A||exact B||reflexivity. }
destruct Prices as(ws&Rows&Raw&Tok);exists p,n,ws;split;[exact P|split;[exact Ns|split;[exact Rows|]]].
split;repeat(apply Ycw;[discriminate|]);assumption.
Qed.
Definition YbAL:=Dec(strlit "auth_regular_gas")One(Const(n2w 0))Yb9X.
Example access_segment_shape:Yb9o=Dec access_key One(Const(n2w 0))(Dec YbA8 One(Const(n2w 0)) (Seq(If YbAH YbAG Skip)(Seq YbAI YbAL))).
Proof. reflexivity. Qed.
Theorem YbAM {F} (s t:state 64 F)ret:mapped s ->evaluate(Yb9o,s)=(Some(panSem.Return ret),t) ->exists ws charge last,YbAJ s ws/\caller_path fee_mark Yb9X charge Yb9o s/\reached Yb9o s Yb9X charge/\ evaluate(Yb9X,charge)=(Some(panSem.Return ret),last) /\Ya charge access_key(n2w(access_price ws)) /\ Ya charge YbA8(n2w(YbAE ws)).
Proof.
intros M E;rewrite access_segment_shape in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(a&end_& [= <-] &A&_).
destruct(returned_decl _ _ _ _ _ _ _ A)as(b&z& [= <-] &B&_).
lazymatch type of B with evaluate(_,?st)=_=>set(start:=st)in*end.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(If YbAH YbAG Skip,start))as[[r0|]mid]eqn:Branch.
{ injection B as ->_;exfalso;eapply(YNX(fun _=>false) (fun _=>False)ltac:(intros;discriminate) (If YbAH YbAG Skip)eq_refl);exact Branch. }
rename B into More0.
destruct(YaE YbAI _ _ _ _ eq_refl More0)as(after&Pay&Tail).
assert(Fields:forall off,eval start(YwQ off)=eval s(YwQ off)).
{ apply Yb9Z;[unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity]. }
assert(ZeroA:Ya start access_key(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(ZeroB:Ya start YbA8(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Priced:exists ws,YbAJ s ws/\Ya mid access_key(n2w(YbAD ws)) /\Ya mid YbA8(n2w(YbAE ws))).
{ pose proof Branch as Test;rewrite evaluate_eqn in Test;cbn[evaluate_body YbAH eval]in Test;fold(eval start(YwQ 0))in Test.
destruct(eval start(YwQ 0))as[[[tag]| |]|]eqn:Tag;try discriminate Test.
cbn[ValWord asm.word_cmp]in Test;destruct(bool_decide(tag=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;subst tag;change(evaluate(Skip,start)=(None,mid))in Test;rewrite evaluate_eqn in Test;injection Test as<-.
exists[];split;[left;split;[reflexivity|rewrite<-Fields;exact Tag]|split;assumption].
- change(evaluate(YbAG,start)=(None,mid))in Test;destruct(YbAK start mid M ZeroA ZeroB Test)as(p&n&ws&P&Nn&Rows&Raw&Tok).
exists ws;split;[right;exists p,n;rewrite<-!Fields;auto|auto]. }
destruct Priced as(ws&Receipt&Raw&Tok).
pose proof Pay as Paid;destruct(YcZ _ _ _ _ Pay)as(v&V& ->);cbn[eval OPT_MMAP]in V;rewrite Raw,Tok in V.
change(Some(ValWord(n2w(YbAD ws)+(n2w(YbAE ws)*n2w 16+n2w 0))%w)=Some v)in V.
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w,N.mul_comm in V;injection V as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last& [= <-] &End&_).
eexists ws,_,last;split;[exact Receipt|split;[|split;[|split;[exact End|]]]].
- rewrite access_segment_shape;unfold start in*.
eapply after_dec;[reflexivity|reflexivity|reflexivity|];eapply after_dec;[reflexivity|reflexivity|reflexivity|].
eapply after_seq;[reflexivity|exact Branch|];eapply after_seq;[reflexivity|exact Paid|].
eapply after_dec;[reflexivity|reflexivity|reflexivity|];apply at_mark;reflexivity.
- rewrite access_segment_shape.
eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Paid)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Branch)].
unfold start;eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[apply reached_root|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
- split;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tok||reflexivity.
Qed.
Lemma YbAN {F} mark q(u:state 64 F)p s:caller_path mark q u p s ->forall v,caller_path mark q v p s ->u=v.
Proof.
induction 1;intros v0 Path;inversion Path;subst;try congruence;apply IHcaller_path;repeat match goal with|A:eval ?s ?e=Some ?x,B:eval ?s ?e=Some ?y|- _=>rewrite A in B;injection B as<- |A:evaluate(?p,?s)=(?r,?x),B:evaluate(?p,?s)=(?r,?y) |- _=>rewrite A in B;injection B as<- end;try assumption.
unfold entry_call in*.
repeat match goal with H:exists _,_|- _=>destruct H as(? & ? & ? & ?)end.
repeat match goal with|A:OPT_MMAP ?f ?es=Some ?x,B:OPT_MMAP ?f ?es=Some ?y|- _=>rewrite A in B;injection B as<- |A:lookup_code ?c ?f ?vs=Some _,B:lookup_code ?c ?f ?vs=Some _|- _=>rewrite A in B;injection B as<- <- ?Hsh|A:evaluate(?p,?s)=(Some(panSem.Return ?x),?u),B:evaluate(?p,?s)=(Some(panSem.Return ?y),?z) |- _=>rewrite A in B;injection B as<- <- end;assumption.
Qed.
Lemma YbAO p j:YlR p(n2w(j+1))=(YlR p(n2w j)+n2w 24)%w.
Proof. unfold YlR;rewrite<-word_add_n2w;stack_removeProof.wring. Qed.
Lemma YbAP m p limit j ws:counted_rows m p limit j ws ->list.LENGTH ws<=Yxg(YlR p(n2w j))24.
Proof.
induction 1;[apply N.le_0_l|];cbn[list.LENGTH];rewrite YbAO in IHcounted_rows.
pose proof(Ya25(YlR p(n2w j))24 ltac:(split;reflexivity||discriminate)H0);lia.
Qed.
Lemma YbAQ {F} (s:state 64 F)ws:YbAJ s ws ->list.LENGTH ws<=YjW 24.
Proof.
intros[(-> &_)|(p&n&_&_&Rows)];[apply N.le_0_l|].
pose proof(YbAP _ _ _ _ _ Rows)as H;eapply N.le_trans;[exact H|].
unfold YjW,Yxg;apply N.le_trans with((heapEnd-sourceBase+(24-1))/24);[apply N.Div0.div_le_mono;lia|lia].
Qed.
End QWH.
Module Qa7W.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaO.
Open Scope N_scope.
Import QaN.
Lemma YbAR {F} mark keys p target:prefix_target mark keys p=Some target ->forall(root:prog 64) (start s t:state 64 F),reached root start p s ->evaluate(p,s)=(None,t) ->exists u last,caller_path mark target u p s/\ reached root start target u/\ YB0 keys s u/\ evaluate(target,u)=(None,last).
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
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(Ybf _ _ Fr _ _ _ A Logic.I)|exact H].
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
End Qa7W.
Module Q6F.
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
Import QU QaN Qak Qa4 Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qfy QQ Qfv Qbq Qba QhI.
Import Parameters SourceSemantics.
Import Qi2 QYB QRM Qad Qax Qdb QhF Qa2 ProtectedGlobal Qbq.
Definition heap_key:=strlit "heap_ptr".
Definition YbAS:=strlit "slots".
Definition YXi:exp 64:=RField 1(Var Local YbAS).
Definition YbAT:exp 64:=Panop Mul[YXi;Const(n2w 32)].
Definition key_tail:=match find_binding(strlit "keys")YGX with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition YbAU:=DecCall(strlit "keys")One(strlit "alloc")[YbAT]key_tail.
Definition copy_keys:=While(Cmp asm.Lower(loc "j")YXi)Yacx.
Definition YbAV:=match key_tail with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Example keys_shape:key_tail=Dec(strlit "j")One(Const(n2w 0))(Seq copy_keys YbAV).
Proof. reflexivity. Qed.
Definition YbAW:=map strlit["trap_with";"rlp_fail";"rlp_read_length";"rlp_item_header";"scratch_alloc";"scratch_mark";"scratch_release";
"_rlp_validate_items_body";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"tx_fixed_bytes";"memcpy"].
Definition YbAX:=fold_left(check_name heap_key)YbAW FEMPTY.
Lemma YbAY {F}:@global_env heap_key F(enabled YbAX).
Proof. unfold YbAX;apply(Ypf(check_name heap_key)(fun tab=>@global_env heap_key F(enabled tab)));[apply YbA7|intros f Bad;discriminate Bad]. Qed.
Example keys_keep_heap:call_global_check heap_key(enabled YbAX)key_tail=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbAZ {F} (s t:state 64 F)count:mapped s ->eval s YXi=Some(ValWord count) ->evaluate(key_tail,s)=(None,t) ->w2n count<=YjW 16.
Proof.
intros M Nn E;rewrite keys_shape in E;destruct(YdV _ _ _ _ _ _ E)as(v&u& [= <-] &Body&_).
destruct(Ya1 _ _ _ _ Body)as(z&Loop&_).
set(start:=set_var(strlit "j")(ValWord(n2w 0))s)in*.
assert(I:Ya start(strlit "j")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Count:eval start YXi=Some(ValWord count))by(unfold YXi,start in*;cbn[eval set_var set_locals locals]in*;rewrite FLOOKUP_UPDATE;exact Nn).
pose proof(Yb99 YbAS(strlit "j")Yacx start z(n2w 0)count eq_refl eq_refl eq_refl Yad3 M I Count Loop)as Bound.
change(w2n(n2w 0:word 64))with 0 in Bound;unfold Yb98 in Bound;unfold YjW.
destruct(eval start(Yq YbAS(strlit "j")))as[[[w]| |]|];try lia;unfold Yxg in Bound;rewrite N.add_0_l in Bound;apply(N.le_trans _ _ _ Bound),N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Theorem YbAa {F} (s t:state 64 F):mapped s ->evaluate(YbAU,s)=(None,t) ->exists count old next,eval s YXi=Some(ValWord count) /\w2n count<=YjW 16/\ FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\ w2n next<=w2n Yy/\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M E;destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&L&Call&Body& ->).
cbn[YbAT OPT_MMAP eval]in Args;fold(eval s YXi)in Args;destruct(eval s YXi)as[[[count]| |]|]eqn:Count;try discriminate Args;injection Args as<-.
pose proof(proj1 M)as C;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU child mid _ val C Size Call)as(old&At&Room&Limit& -> &Mem&G).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Ms:mapped start)by exact(YI _ child _ _ Call M).
assert(Nn:eval start YXi=Some(ValWord count)).
{ unfold YXi,start in*;cbn[eval set_var set_locals locals]in Count|- *;rewrite FLOOKUP_UPDATE;exact Count. }
pose proof(YbAZ _ _ _ Ms Nn Body)as Cap.
pose proof(YbP heap_key _(@YbAY F)key_tail keys_keep_heap start last _(proj1 Ms)Body)as Kept.
exists count,old,(Yac old(count*n2w 32)%w);split;[reflexivity|split;[exact Cap|split;[exact At|split;[|split;[exact Limit|]]]]].
- change(FLOOKUP(globals last)heap_key=Some(ValWord(Yac old(count*n2w 32)%w)));rewrite Kept;change(FLOOKUP(globals mid)heap_key=Some(ValWord(Yac old(count*n2w 32)%w)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- intro Ok;specialize(Room Ok);unfold word_mul in Room;rewrite w2n_n2w in Room;change(w2n(n2w 32:word 64))with 32 in Room.
rewrite N.mod_small in Room by(change(w2n count<=1944059872)in Cap;change(w2n count*32<2^64);lia);rewrite N.mul_comm;exact Room.
Qed.
Import QWH QaH QaM.
Lemma YbAb {F} (a b:state 64 F):FLOOKUP(locals a)YbAS=FLOOKUP(locals b)YbAS ->eval a YXi=eval b YXi.
Proof. intro G;cbn[YXi eval];rewrite G;reflexivity. Qed.
Lemma YbAc {F} (s t:state 64 F)p i count:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->eval s YXi=Some(ValWord count) ->evaluate(YbAV,s)=(None,t) ->memory t(YlR p i)=panSem.Word count.
Proof.
intros P I Count E;destruct(YdV _ _ _ _ _ _ E)as(addr&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some addr)in A;rewrite(Yvc _ _ _ _ _ _ P I)in A;injection A as<-.
destruct(Ya1 _ _ _ _ Rest)as(u&W&T);destruct(Ya1 _ _ _ _ T)as(v&X&Remaining).
destruct(Ya1 _ _ _ _ Remaining)as(z&Y&End).
assert(Loc:forall key,FLOOKUP(locals v)key=FLOOKUP(locals(set_var(strlit "rec")(ValWord(YgW p i 24))s))key)by(intro key;rewrite(proj1(Ybl _ _ _ _ X)),(proj1(Ybl _ _ _ _ W));reflexivity).
assert(Ptr:Ya v(strlit "rec")(YgW p i 24))by(unfold Ya;rewrite Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Value:eval v YXi=Some(ValWord count))by(rewrite(YbAb v s ltac:(rewrite Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w 16)Ptr)Value Y)as(_&Write&_).
destruct(YcZ _ _ _ _ End)as(new&_& ->).
unfold YgW in Write;rewrite<-WORD_ADD_ASSOC in Write;exact Write.
Qed.
Theorem YbAd {F} (s t:state 64 F)p i:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->evaluate(YbAU,s)=(None,t) ->exists count old next,eval s YXi=Some(ValWord count) /\memory t(YlR p i)=panSem.Word count/\w2n count<=YjW 16/\ FLOOKUP(globals s)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\ w2n next<=w2n Yy/\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(YbAa _ _ M E)as(count&old&next&Count&Cap&At&Final&Limit&Debit).
exists count,old,next;split;[exact Count|split;[|auto]].
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&_&_&_&Body& ->).
rewrite keys_shape in Body;destruct(YdV _ _ _ _ _ _ Body)as(j&u&_&More& ->).
destruct(Ya1 _ _ _ _ More)as(z&Loop&End).
lazymatch type of Loop with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Same:forall k,k<>strlit "j" ->k<>strlit "keys" ->QaO.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
{ intros k J K Frame;rewrite(QaO.Ybf k copy_keys Frame _ _ _ Loop Logic.I).
unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);[congruence|];destruct(decide _);congruence. }
apply(YbAc z u p i count);try exact End.
- unfold Ya;rewrite(Same(strlit "recs")ltac:(discriminate)ltac:(discriminate)eq_refl);exact P.
- unfold Ya;rewrite(Same(strlit "i")ltac:(discriminate)ltac:(discriminate)eq_refl);exact I.
- rewrite(YbAb z s(Same YbAS ltac:(discriminate)ltac:(discriminate)eq_refl));exact Count.
Qed.
Import Qa7W.
Example key_row_path:prefix_target(Yfu "keys")[strlit "recs";strlit "i"]YGX=Some YbAU.
Proof. reflexivity. Qed.
Theorem YbAe {F} (s t:state 64 F)p i:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->evaluate(YGX,s)=(None,t) ->exists at_keys count old next,caller_path(Yfu "keys")YbAU at_keys YGX s/\ eval at_keys YXi=Some(ValWord count) /\memory t(YlR p i)=panSem.Word count/\ w2n count<=YjW 16/\FLOOKUP(globals at_keys)heap_key=Some(ValWord old) /\FLOOKUP(globals t)heap_key=Some(ValWord next) /\ w2n next<=w2n Yy/\(w2n old<=w2n Yy ->w2n old+32*w2n count<=w2n next).
Proof.
intros M P I E;destruct(YbAR _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k&last&Path&R&Slots&Body).
assert(Mk:mapped k)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Pk:Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
destruct(YbAd _ _ _ _ Mk Pk Ik Body)as(count&old&next&Count&Cell&Bound&At&End&Limit&Debit).
destruct(Ysm _ _ _ _ _ Path _ _ Body)as(exit&Exit&MG);rewrite E in Exit;injection Exit as<-.
pose proof(f_equal fst MG)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd MG)as G;change(globals t=globals last)in G.
exists k,count,old,next;rewrite Mem,G;repeat split;try assumption.
Qed.
End Q6F.
Module Qa7X.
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
Import Qep QHc QhO Qa1 QU QaN Qak Qa4 QJ QAN.
Local Opaque evaluate Yi.
Import QbB QaZ QaD Q7v Q7w Qfy Q4B Qaa QQ Qfv Qaj QcY Qrn Qbq Qba QWH.
Definition YbAf n:=2*((n+31)/32).
Lemma YbAg {F} (s:state 64 F)n v:Ya s(strlit "data_n")n ->w2n n<=YjW 1 ->eval s Yb9p=Some v ->exists w,v=ValWord w/\w2n w=YbAf(w2n n).
Proof.
intros Nn Cap V;cbn[Yb9p eval OPT_MMAP option.OPTION_BIND]in V;rewrite(Ybh _ _ _ _ Nn)in V.
change(Some(ValWord(n2w 2*word_lsr(n+n2w 31)5)%w)=Some v)in V;injection V as<-.
eexists;split;[reflexivity|];unfold word_mul;rewrite w2n_n2w,w2n_lsr,Yo.
- change((2*((w2n n+31)/32))mod(2^64)=2*((w2n n+31)/32));apply N.mod_small;change(w2n n<=31104957929)in Cap;lia.
- change(w2n n<=31104957929)in Cap;change(w2n n+31<2^64);lia.
Qed.
Lemma YbAh {F} (s t:state 64 F)n:Ya s(strlit "data_n")n ->w2n n<=YjW 1 ->Ya s init_code(n2w 0) ->evaluate(recipient_choice,s)=(None,t) ->exists i,Ya t init_code i/\ w2n i<=YbAf(w2n n).
Proof.
intros Nn Cap Zero E.
change(evaluate(If recipient_test(Seq(Assign Local recipient(Const(n2w 12000)))(Assign Local init_code Yb9p))Yb9n,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E.
- destruct(Ya1 _ _ _ _ E)as(m&A&B).
assert(Nm:Ya m(strlit "data_n")n)by(unfold Ya;rewrite(QaO.Ybf(strlit "data_n") (Assign Local recipient(Const(n2w 12000)))eq_refl _ _ _ A Logic.I);exact Nn).
destruct(YcZ _ _ _ _ B)as(v&Val& ->).
destruct(YbAg _ _ _ Nm Cap Val)as(i& -> &Cost).
exists i;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
- exists(n2w 0);split;[unfold Ya;rewrite(QaO.Ybf init_code Yb9n eq_refl _ _ _ E Logic.I);exact Zero|apply N.le_0_l].
Qed.
Definition dkey:=strlit "data_cost".
Definition nkey:=strlit "data_n".
Definition YbAi:=[recipient;init_code;dkey;nkey].
Definition YbAj {F} (s:state 64 F)n d r i:=Ya s nkey n/\Ya s dkey d/\Ya s recipient r/\Ya s init_code i/\ w2n n<=YjW 1/\w2n d<=16*w2n n/\w2n r<=12000/\w2n i<=YbAf(w2n n).
Lemma YbAk {F} (a b:state 64 F)n d r i:YB0 YbAi a b ->YbAj a n d r i ->YbAj b n d r i.
Proof.
intros S(Nn&D&R&I&Rest);unfold YbAj,Ya;rewrite(S nkey ltac:(cbv[YbAi];right;right;right;left;reflexivity)),(S dkey ltac:(cbv[YbAi];right;right;left;reflexivity)),(S recipient(or_introl eq_refl)),(S init_code(or_intror(or_introl eq_refl)));auto.
Qed.
Example data_recipient_path:prefix_target(YaeT "recipient_regular_gas")[nkey;dkey;tx_key]Yb9l=Some recipient_site.
Proof. reflexivity. Qed.
Local Lemma YbAl {F} mark p q(s t u last:state 64 F)ret:code s=Yi ->code u=Yi ->Ymo YaMl p=true ->Ymo YaMl q=true ->caller_path mark q u p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->evaluate(q,u)=(Some(panSem.Return ret),last) ->Yx u=Yx s.
Proof.
intros C Cu P Q Path E Tail;destruct(Ysm _ _ _ _ _ Path _ _ Tail)as(z&Z&Same);rewrite E in Z;injection Z as<-.
assert(Env:@read_env F YaMl)by exact(Ypf YaEw(@read_env F) (@YaEx F)_ _(@YhD F)).
rewrite<-(Ygj _ Env q Q _ _ _ Cu Tail),<-Same;exact(Ygj _ Env p P _ _ _ C E).
Qed.
Theorem YbAm {F} (s t:state 64 F)ret:mapped s ->evaluate(Y7I,s)=(Some(panSem.Return ret),t) ->exists after last n d r i,reached Y7I s Yb9o after/\evaluate(Yb9o,after)=(Some(panSem.Return ret),last) /\FLOOKUP(locals after)tx_key=FLOOKUP(locals s)tx_key/\Yx after=Yx s/\YbAj after n d r i.
Proof.
intros M Run;destruct(Yb9m _ _ _ M Run)as(a&z&d&n&R&A&TxA&MemA&Nn&Cap&D&Cost).
destruct(Yg9 _ _ _ _ data_recipient_path _ _ _ _ _ R A)as(entry&fin&Path&At&Slots&Site).
destruct(returned_decl _ _ _ _ _ _ _ Site)as(v&mid& [= <-] &B&_).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last& [= <-] &Body&_).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(YaE recipient_choice Yb9o start last ret eq_refl Body)as(after&Charge&Tail).
assert(R0:Ya start recipient(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya start init_code(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N0:Ya start nkey n)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Slots nkey(or_introl eq_refl));exact Nn).
assert(D0:Ya start dkey d)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;rewrite(Slots dkey(or_intror(or_introl eq_refl)));exact D).
destruct(Yb9s _ _ R0 I0 Charge)as(r&_i&Rec&_&Small&_).
destruct(YbAh _ _ _ N0 Cap I0 Charge)as(i&Init&Ceil).
exists after,last,n,d,r,i;split.
- eapply reached_child;[|apply seq_right_run,Charge].
eapply reached_child;[|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
eapply reached_child;[exact At|apply(dec_run _ One(Const(n2w 0))_ _(ValWord(n2w 0)));reflexivity].
- split;[exact Tail|].
split;[unfold start in*;rewrite(QaO.Ybf tx_key recipient_choice eq_refl _ _ _ Charge Logic.I);cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,(Slots tx_key(or_intror(or_intror(or_introl eq_refl))));exact TxA|].
assert(Ca:code a=Yi)by(rewrite(Ymf _ _ _ _ R);exact(proj1 M)).
assert(Ce:code entry=Yi)by(rewrite(Ymf _ _ _ _ At);exact(proj1 M)).
pose proof(YbAl _ Yb9l recipient_site a z entry fin ret Ca Ce ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Path A Site)as MemE.
assert(Env:@read_env F YaMl)by exact(Ypf YaEw(@read_env F) (@YaEx F)_ _(@YhD F)).
split;[rewrite(Ygj _ Env recipient_choice ltac:(vm_compute;reflexivity)start after _ Ce Charge);exact(eq_trans MemE MemA)|].
unfold YbAj,Ya;rewrite(QaO.Ybf nkey recipient_choice eq_refl _ _ _ Charge Logic.I),(QaO.Ybf dkey recipient_choice eq_refl _ _ _ Charge Logic.I);repeat split;assumption.
Qed.
Definition YbAn:=tx_key::YbAi.
Example fees_after_recipient:prefix_target fee_mark YbAn Yb9o=Some Yb9X.
Proof. reflexivity. Qed.
Example priced_base:prefix_target(YaeT "base_regular_gas")(strlit "auth_regular_gas"::YbAi)Yb9W=Some YanY.
Proof. reflexivity. Qed.
Definition YbAo:=24000+YbAf(YjW 1)+16*YjW 1.
Example fixed_terms_value:YbAo=499623410736.
Proof. vm_compute;reflexivity. Qed.
Lemma YbAp {F} (s:state 64 F)n d r i:YbAj s n d r i ->12000+w2n r+w2n i+w2n d<=YbAo.
Proof.
intros(_&_&_&_&Size&D&R&I);unfold YbAo,YbAf in*.
pose proof(N.Div0.div_le_mono(w2n n+31)(YjW 1+31)32 ltac:(lia));lia.
Qed.
Theorem YbAq {F} (s t:state 64 F)ret count:mapped s ->evaluate(Y7I,s)=(Some(panSem.Return ret),t) ->eval s(YwQ 0)=Some(ValWord(n2w 4)) ->eval s(YwQ 280)=Some(ValWord count) ->exists charge u last n d r i ws,reached Y7I s Yb9X charge/\reached Yb9X charge YanY u/\ evaluate(YanY,u)=(Some(panSem.Return ret),last) /\YbAj u n d r i/\ Ya u(strlit "auth_regular_gas")(n2w 7816*count)%w/\YbAJ s ws/\Ya u access_key(n2w(access_price ws)).
Proof.
intros M E Tag Count;destruct(YbAm _ _ _ M E)as(a&z&n&d&r&i&R&Seg&TxA&Ma&Prices).
destruct(Yg9 _ _ _ _ fees_after_recipient _ _ _ _ _ R Seg)as(charge&last&Path&Rc&Slots&Work).
assert(Ca:code a=Yi)by(rewrite(Ymf _ _ _ _ R);apply M).
assert(Cc:code charge=Yi)by(rewrite(Ymf _ _ _ _ Rc);apply M).
pose proof(YbAl _ Yb9o Yb9X _ _ _ _ _ Ca Cc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Path Seg Work)as Mc.
pose proof(Yb9Z charge s(eq_trans(Slots tx_key(or_introl eq_refl))TxA) (eq_trans Mc Ma) (YbJ _ _ _ _ Rc))as Fresh.
destruct(YaE Yb9U Yb9W charge last ret eq_refl Work)as(mid&B&Tail).
pose proof(Yb9V _ _ count(eq_trans(Fresh 0)Tag) (eq_trans(Fresh 280)Count)B)as Auth.
assert(Rm:reached Yb9X charge Yb9W mid)by(eapply reached_child;[apply reached_root|apply seq_right_run,B]).
destruct(Yg9 _ _ _ _ priced_base _ _ _ _ _ Rm Tail)as(u&fin&BasePath&U&Kept&End).
destruct(YbAM a z ret ltac:(split;[exact Ca|rewrite(YbJ _ _ _ _ R);exact(proj2 M)])Seg)as(ws&q&fin2&Receipt&Qpath&_&_&Access&_).
pose proof(YbAN _ _ _ _ _ Qpath _ Path)as ->.
exists charge,u,fin,n,d,r,i,ws;split;[exact Rc|split;[exact U|split;[exact End|split]]].
- eapply YbAk;[|exact Prices];intros key K;rewrite(Kept key(or_intror K)),<-(Slots key(or_intror K)).
cbn[YbAi List.In]in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with|- FLOOKUP _ ?k=_=>exact(QaO.Ybf k Yb9U eq_refl _ _ _ B Logic.I)end.
- split;[unfold Ya;rewrite(Kept _(or_introl eq_refl));exact Auth|].
assert(Fa:forall off,eval a(YwQ off)=eval s(YwQ off))by(apply Yb9Z;[exact TxA|exact Ma|exact(YbJ _ _ _ _ R)]).
split;[unfold YbAJ in*;destruct Receipt as[(-> &Tag0)|(p&k&Addr&Nn&Rows)];[left;rewrite<-Fa;auto|right;exists p,k;rewrite<-!Fa;split;[exact Addr|split;[exact Nn|]];pose proof(f_equal fst Ma)as Mem;change(memory a=memory s)in Mem;rewrite<-Mem;exact Rows]|].
assert(K:prefix_target(YaeT "base_regular_gas")[access_key]Yb9W=Some YanY)by reflexivity.
destruct(Yg9 _ _ _ _ K _ _ _ _ _ Rm Tail)as(u2&fin2' &Path2&_&KeepA&_).
unfold Ya;rewrite<-(YbAN _ _ _ _ _ Path2 _ BasePath),(KeepA _(or_introl eq_refl)),(QaO.Ybf access_key Yb9U eq_refl _ _ _ B Logic.I);exact Access.
Qed.
Import Qa7V.
Theorem YbAr {F} (s t:state 64 F)ret count:mapped s ->evaluate(Yang,s)=(Some(panSem.Return ret),t) ->eval s(YwQ 0)=Some(ValWord(n2w 4)) ->eval s(YwQ 280)=Some(ValWord count) ->exists charge u,reached Yang s Yb9X charge/\reached Yb9X charge YanY u/\ exists ws,YbAJ s ws/\Ya u access_key(n2w(access_price ws)) /\ exists gas,eval s(YwQ 144)=Some(ValWord gas) /\ (YbAo+access_price ws+7816*w2n count<dimword 64 ->12000+access_price ws+7816*w2n count<=N.min(w2n gas)16777216).
Proof.
intros M Run Tag Count;pose proof(proj1 M)as C;destruct(YaMp _ _ _ C Run)as(gas&regular&floor&Gas&R&_&Cap&_).
destruct(Yzo _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&sh&val&mid&end_&Args&L&Site&Calc&Cont&Tail).
assert(D:FLOOKUP Yi(strlit "calculate_intrinsic_cost")=Some([(strlit "tx",One);(strlit "sender",One)],(Y7I,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
set(child:=set_locals ls(dec_clock s))in*.
pose proof(Yb9Y s _ _ _ _ _ _ _ Args D C L)as Parm.
assert(Fresh:forall off,eval child(YwQ off)=eval s(YwQ off))by(apply Yb9Z;[exact Parm|reflexivity|reflexivity]).
destruct(YbAq child mid val count M Calc(eq_trans(Fresh 0)Tag)(eq_trans(Fresh 280)Count))as(charge&u&z&n&data&recipient&init&ws&Charge&U&Body&Prices&Fee&Receipt&Acc).
destruct(checked_prefix _ _ _ _ validated_return _ _ _ _ _ Cont Tail)as(v&fin&_&Slots&End).
apply Yuw in End;change(FLOOKUP(locals v)(strlit "ic")=Some ret)in End.
rewrite(Slots _(or_introl eq_refl))in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as Eq.
exists charge,u;split;[exact(reached_trans _ _ _ _ _ _ Site Charge)|split;[exact U|]].
pose proof(YbAp _ _ _ _ _ Prices)as Small.
destruct Prices as(_&Data&Rec&Init&_).
exists ws;split;[exact Receipt|| (unfold YbAJ in*;destruct Receipt as[(-> &Z)|(p&k&P&K&Rows)];[left;rewrite<-Fresh;auto|right;exists p,k;rewrite<-!Fresh;auto])|split;[exact Acc|exists gas;split;[exact Gas|intro Fits]]].
set(access:=n2w(access_price ws):word 64)in*;assert(Access:w2n access=access_price ws)by(unfold access;rewrite w2n_n2w;apply N.mod_small;lia).
assert(Room:12000+w2n recipient+w2n init+w2n data+w2n access+7816*w2n count<dimword 64)by lia.
destruct(Yb9T _ _ _ _ _ _ _ _ Rec Init Data Acc Fee Body)as(fl&Val).
rewrite Eq,R in Val;unfold YaMo in Val;injection Val as Reg _.
clear -Reg Cap Room Access. subst regular. unfold word_add,word_mul in Cap. rewrite !w2n_n2w in Cap.
change(12000 mod dimword 64)with 12000 in Cap. change(7816 mod dimword 64)with 7816 in Cap.
rewrite(N.mod_small(7816*w2n count)_)in Cap by(clear -Room;lia).
rewrite(N.mod_small(12000+w2n recipient)_)in Cap by(clear -Room;lia).
rewrite(N.mod_small(w2n access+7816*w2n count)_)in Cap by(clear -Room;lia).
rewrite(N.mod_small(w2n data+(w2n access+7816*w2n count))_)in Cap by(clear -Room;lia).
rewrite(N.mod_small(w2n init+(w2n data+(w2n access+7816*w2n count)))_)in Cap by(clear -Room;lia).
rewrite N.mod_small in Cap by(clear -Room;lia). lia.
Qed.
End Qa7X.
Module Q7U.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import Qaa QQ.
Import Parameters SourceSemantics.
Import Qi2 QYB QdB Qad Qax QhF Qa2 ProtectedGlobal.
Import Q6F.
Definition heap_at {F} (s:state 64 F)p:=FLOOKUP(globals s)heap_key=Some(ValWord p) /\w2n p<=w2n Yy.
Definition YbAs {F} (s t:state 64 F):=forall p,heap_at s p ->exists q,heap_at t q/\w2n p<=w2n q.
Lemma heap_kept {F} (s t:state 64 F):FLOOKUP(globals t)heap_key=FLOOKUP(globals s)heap_key ->YbAs s t.
Proof. intros G p(P&Limit);exists p;split;[split;[rewrite G;exact P|exact Limit]|lia]. Qed.
Lemma YbAt {F} (s u t:state 64 F):YbAs s u ->YbAs u t ->YbAs s t.
Proof. intros A B p P;destruct(A _ P)as(q&Q&L);destruct(B _ Q)as(r&R&H);exists r;split;[exact R|lia]. Qed.
Definition YbAu:=match Yh guestFn_rlp_list_to_slices with DecCall _ _ _ _(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition YbAv:=check_name heap_key YbAX(strlit "rlp_item_total_unchecked").
Lemma YbAw {F} (s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return ret),t) ->YbAs s t.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&v&mid&last&Args&L&Call&Body& ->).
assert(Keep:enabled YbAX(strlit "rlp_list_count")=true)by(vm_compute;reflexivity).
rewrite C in L;pose proof(YbAY _ Keep _ _ _ _ L(set_locals ls(dec_clock s))mid _ C Call)as G.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(argv&pc' &ls' &sh' &result&done_&finish&Args' &L' &Alloc&Tail& ->).
cbn[OPT_MMAP eval]in Args';unfold bound in Args';cbn[set_var set_locals locals]in Args';rewrite FLOOKUP_UPDATE in Args';destruct v as[[w]| |];try discriminate Args';injection Args' as<-.
unfold lookup_code in L';rewrite Cb,Yex in L';destruct(_&&_)%bool in L';[injection L' as<- <- <-|discriminate L'].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(w*n2w 16)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU child done_ _ _ Cb Size Alloc)as(old&Read&Room&Lim&Val&Mem&Saved).
lazymatch type of Tail with evaluate(_,?st)=_=>set(post:=st)in*end.
assert(Env:@global_env heap_key F(enabled YbAv))by(apply YbA7,YbAY).
pose proof(YbP heap_key _ Env YbAu ltac:(vm_compute;reflexivity)post finish _(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cb)Tail)as Finish.
intros p(Hp&Ok);change(FLOOKUP(globals mid)heap_key=Some(ValWord old))in Read.
change(FLOOKUP(globals mid)heap_key=FLOOKUP(globals s)heap_key)in G;rewrite G,Hp in Read;injection Read as<-.
exists(Yac p(w*n2w 16)%w);split;[split;[|exact Lim]|specialize(Room Ok);lia].
change(FLOOKUP(globals finish)heap_key=Some(ValWord(Yac p(w*n2w 16)%w)));rewrite Finish.
change(FLOOKUP(globals done_)heap_key=Some(ValWord(Yac p(w*n2w 16)%w)));rewrite Saved,FLOOKUP_UPDATE;reflexivity.
Qed.
Definition row_readers:=check_name heap_key YbAX(strlit "tx_list_item").
Definition YbAx:=strlit "rlp_list_to_slices".
Fixpoint heap_prefix(mark:prog 64->bool) (p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>heap_prefix mark q|Seq a b=>call_global_check heap_key(enabled row_readers)a&&heap_prefix mark b|DecCall _ _ f _ q=>(bool_decide(f=YbAx) ||enabled row_readers f) &&heap_prefix mark q|_=>false end.
Lemma YbAy {F} mark q(v:state 64 F)p s:caller_path mark q v p s ->heap_prefix mark p=true ->code s=Yi ->YbAs s v.
Proof.
intro Path;induction Path;intros Hcheck C.
- apply heap_kept;reflexivity.
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;exact(IHPath Hcheck C).
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as[Safe Rest].
eapply YbAt;[apply heap_kept;exact(YbP heap_key _(YbA7 _ _ _(@YbAY F))a Safe s mid _ C H0)|].
exact(IHPath Rest(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
- cbn[heap_prefix]in Hcheck;rewrite H in Hcheck;apply Bool.andb_true_iff in Hcheck as[Safe Rest].
destruct H0 as(vs&A&L&Clock).
assert(Grow:YbAs s mid).
{ apply Bool.orb_true_iff in Safe as[Is|Keep].
- apply bool_decide_spec in Is;subst f.
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(YbAw(set_locals ls(dec_clock s))mid _ C H1).
- rewrite C in L;apply heap_kept.
exact(YbA7 _ _ _(@YbAY F)_ Keep _ _ _ _ L(set_locals ls(dec_clock s))mid _ C H1). }
eapply YbAt;[exact Grow|exact(IHPath Rest(eq_trans(evaluate_code_invariant _ _ _ _ H1)C))].
Qed.
Example decoded_row_grows:heap_prefix(Yfu "keys")YGX=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbAz {F} (s t:state 64 F)p i hp:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->heap_at s hp ->evaluate(YGX,s)=(None,t) ->exists count next,memory t(QWH.YlR p i)=panSem.Word count/\heap_at t next/\w2n hp+32*w2n count<=w2n next.
Proof.
intros M P I Heap E;destruct(YbAe _ _ _ _ M P I E)as(k&count&old&next&Path&Read&Cell&Size&At&End&Limit&Debit).
destruct(YbAy _ _ _ _ _ Path decoded_row_grows(proj1 M)hp Heap)as(q& (Q&Good) &Lower).
rewrite At in Q;injection Q as<-;specialize(Debit Good).
exists count,next;split;[exact Cell|split;[split;assumption|lia]].
Qed.
Import QWH.
Inductive decoded_rows {F} (p:word 64):state 64 F ->word 64->list N->state 64 F->Prop:= |rows_done s i:decoded_rows p s i[]s|row_written s i u w rest t:evaluate(YGX,dec_clock s)=(None,u) ->memory u(YlR p i)=panSem.Word w ->decoded_rows p u(i+n2w 1)%w rest t ->decoded_rows p s i(w2n w::rest)t.
Theorem YbB0 {F} (s t:state 64 F)p i hp:mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->heap_at s hp ->forall n,eval s YDT=Some(ValWord n) ->w2n i<=w2n n ->evaluate(While Yb96 YGX,s)=(None,t) ->exists ws next,decoded_rows p s i ws t/\heap_at t next/\w2n hp+32*slots ws<=w2n next/\ w2n i+list.LENGTH ws=w2n n.
Proof.
remember(clock s)as fuel;revert s t i hp Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i hp ->M P I Heap n Count Fits E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s Yb96=Some(ValWord(if w2n i<? w2n n then n2w 1 else n2w 0)))by(unfold Yb96;cbn[eval];rewrite I;fold(eval s YDT);rewrite Count;cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;reflexivity).
rewrite G in E;destruct(N.ltb_spec(w2n i)(w2n n))as[Lt|Ge].
2:{ injection E as<-;exists[],hp;split;[constructor|split;[exact Heap|cbn[slots fold_right list.LENGTH];lia]]. }
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YGX,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YuF YGX eq_refl _ _ _ Step)as Flow;destruct r;contradiction||discriminate E. }
destruct(YbAz(dec_clock s)u p i hp M P I Heap Step)as(count&mid&W&Hm&Debit).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")YGX eq_refl _ _ _ Step Logic.I);exact P).
pose proof(YhZ(strlit "i")YGX 1 eq_refl(dec_clock s)i I)as Next;rewrite Step in Next.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;pose proof(w2n_lt n);lia).
assert(Cu:eval u YDT=Some(ValWord n))by(unfold YDT in*;cbn[eval]in Count|- *;rewrite(QaO.Ybf(strlit "lst")YGX eq_refl _ _ _ Step Logic.I);exact Count).
destruct(IH(clock u)ltac:(lia)u t(i+n2w 1)%w mid eq_refl(YI _(dec_clock s)_ _ Step M)Pu Next Hm n Cu ltac:(lia)E)as(ws&fin&Rows&Hf&Total&Nr).
exists(w2n count::ws),fin;split;[eapply row_written;eassumption|split;[exact Hf|split;[change(w2n hp+32*(w2n count+slots ws)<=w2n fin);lia|cbn[list.LENGTH];lia]]].
Qed.
Definition YbB1:=Yh guestFn_decode_access_list.
Definition access_loop:=While Yb96 YGX.
Inductive row_prefix {F}:state 64 F->word 64->state 64 F->word 64->Prop:= |prefix_empty s i:row_prefix s i s i|prefix_write s i u j v:row_prefix s i u j ->evaluate(YGX,dec_clock u)=(None,v) ->row_prefix s i v(j+n2w 1)%w.
End Q7U.
Module Q6Q.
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
Import QhO Qa1 QaN Qak QJ.
Local Opaque evaluate Yi.
Import Qax Qaj QcY.
Section ReturningFrame.
Context {F:Type} (allow:mlstring->bool) (reject:exp 64->bool) (selected:panSem.v 64->Prop).
Hypothesis Env:@read_env F allow.
Hypothesis Reject:forall e,reject e=true ->forall(s:state 64 F)v,eval s e=Some v ->~selected v.
Fixpoint returning_frame(p:prog 64):bool:=if Ymo allow p then true else if all_returns reject p then true else match p with Seq a b=>Ymo allow a&&returning_frame b|Dec _ _ _ b=>returning_frame b|_=>false end.
Lemma YbB2 p:returning_frame p=true ->forall(s t:state 64 F)v,code s=Yi ->evaluate(p,s)=(Some(panSem.Return v),t) ->selected v ->Yx t=Yx s.
Proof.
induction p;cbn[returning_frame];intros Check st fin val C Run Sel;repeat match type of Check with context[if ?b then true else _]=>destruct b eqn:? in Check; [solve[eapply Ygj;eassumption|exfalso;eapply(YNX reject(fun v=>~selected v)Reject);eassumption]|]end;try discriminate Check.
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&_&Body& ->);exact(IHp Check(set_var m v st)u val C Body Sel).
- apply Bool.andb_true_iff in Check as[A B];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st))as[[r|]u]eqn:L.
+injection Run as -> ->;exact(Ygj _ Env _ A _ _ _ C L).
+rewrite(IHp2 B _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ L)C)Run Sel);exact(Ygj _ Env _ A _ _ _ C L).
Qed.
End ReturningFrame.
Definition YbB3(e:exp 64):=match e with panLang.RStruct(Const w::_)=>bool_decide(w=n2w 1)|_=>false end.
Example scalar_item_check:returning_frame Ya8p YbB3(Yh guestFn_rlp_item)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbB4(v:panSem.v 64):=exists tail,v=panSem.RStruct(ValWord(n2w 1)::tail).
Local Lemma YbB5 {F} e:YbB3 e=true ->forall(s:state 64 F)v,eval s e=Some v ->YbB4 v.
Proof.
destruct e;try discriminate;destruct l as[|h tl];try discriminate;destruct h;try discriminate.
cbn[YbB3];intro H;apply bool_decide_spec in H;subst;intros s v E.
cbn[eval OPT_MMAP option.OPTION_BIND]in E;destruct(OPT_MMAP(eval s)tl)as[vs|];[injection E as<-|discriminate E];exists vs;reflexivity.
Qed.
Lemma YbB6 {F} (s t:state 64 F)v:code s=Yi ->evaluate(Yh guestFn_rlp_item,s)=(Some(panSem.Return v),t) -> ~YbB4 v ->Yx t=Yx s.
Proof. apply(YbB2 Ya8p YbB3(fun v=>~YbB4 v)Ya8q);[intros e Q u w V No;apply No;exact(YbB5 _ Q u _ V)|exact scalar_item_check]. Qed.
Definition scalar_tail:=match Yh guestFn_tx_scalar_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YbB7 {F} (s t:state 64 F)out:code s=Yi ->evaluate(Yh guestFn_tx_scalar_item,s)=(Some(panSem.Return out),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YNV _ _ _ _ _ _ _ Body)as(Guard&_).
assert(No:~YbB4 val).
{ intros(tail& ->);cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0<? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true)by(apply N.ltb_lt;unfold list.LENGTH;cbn[List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(YbB6(set_locals ls(dec_clock s))_ _ C Call No)as MG.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
assert(Pure:Ymo no_reads scalar_tail=true)by reflexivity.
pose proof(Ygj _(@YhD F)_ Pure start u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Finish.
exact(eq_trans Finish MG).
Qed.
End Q6Q.
Module Q52.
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
Import Qep Qa1 QU QaN Qak Qa4 Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QaZ Qfy Qaa QQ Qba QhI.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaH Qgv QhP QZ8 QfC Qas QO9 Qaz QGo.
Lemma YbB8 {F} (s t:state 64 F)arr i:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")i ->evaluate(YaAh,s)=(None,t) ->sourceBase<=w2n(YgW arr i 16)<heapEnd.
Proof.
intros M A I E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&mid&last&_&_&Call&Write&_).
lazymatch type of Write with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Write)as(u&First&_);destruct(Yug _ _ _ _ First)as(value&V).
destruct(Yx1 _ _ _ _ V)as(w& ->).
assert(Keep:forall k,k<>strlit "total" ->FLOOKUP(locals start)k=FLOOKUP(locals s)k)by(intros k Ne;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(A':Ya start(strlit "arr")arr)by(unfold Ya;rewrite Keep by discriminate;exact A).
assert(I':Ya start(strlit "i")i)by(unfold Ya;rewrite Keep by discriminate;exact I).
destruct(YbS _ _ _ _ _ _(Yvc _ _ _ _ _ 16 A' I')V First)as(Inside&_).
change(memaddrs mid(YgW arr i 16))in Inside.
rewrite(proj1(evaluate_invariants _ _ _ _ Call))in Inside;change(memaddrs s(YgW arr i 16))in Inside;rewrite(proj2 M)in Inside.
destruct(YCt _ Inside);lia.
Qed.
Lemma YbB9 {F} (s t:state 64 F)arr i count:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")i ->Ya s(strlit "count")count ->evaluate(YaBe,s)=(None,t) ->w2n count<=w2n i+Yxg(YgW arr i 16)16.
Proof.
remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->M A I C E;unfold YaBe in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,I in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n i)(w2n count))as[Lt|Ge];[|lia].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAh,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(YaBd YaAh eq_refl _ _ _ Step)as Flow;destruct r;contradiction||discriminate E. }
pose proof(YbB8(dec_clock s)u arr i M A I Step)as Valid.
destruct(YaGR(dec_clock s)u arr i(proj1 M)A I Step)as(_&Next&_).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf(strlit "arr")YaAh eq_refl _ _ _ Step Logic.I);exact A).
assert(Cu:Ya u(strlit "count")count)by(unfold Ya;rewrite(QaO.Ybf(strlit "count")YaAh eq_refl _ _ _ Step Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Step)as Cl;cbn[clock set_clock dec_clock]in Cl.
pose proof(IH(clock u)ltac:(lia)u t _ eq_refl(YI _(dec_clock s)_ _ Step M)Au Next Cu E)as Bound.
rewrite Ya9i,N.mul_1_l in Bound;rewrite Yo in Bound by(pose proof(w2n_lt count);lia).
pose proof(Ya25(YgW arr i 16)16 ltac:(split;reflexivity||discriminate)Valid);lia.
Qed.
Definition YbBA:=Seq YaBe(panLang.Return(panLang.RStruct[loc "arr";loc "count"])).
Definition YbBB:=Dec(strlit "i")One(Const(n2w 0))(Dec(strlit "off")One(Const(n2w 0))YbBA).
Example writes_path:prefix_target(YaeT "i") [] (Yh guestFn_rlp_list_to_slices)=Some YbBB.
Proof. reflexivity. Qed.
Lemma YbBC {F} (s t:state 64 F)arr count:mapped s ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return(panSem.RStruct[ValWord arr;ValWord count])),t) ->w2n count<=YjW 16.
Proof.
intros M E;destruct(checked_prefix _ _ _ _ writes_path _ _ _ _ _(reached_root _ s)E)as(b&fin&R&_&B).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&u& [= <-] &U&_).
destruct(returned_decl _ _ _ _ _ _ _ U)as(v&z& [= <-] &Both&_).
lazymatch type of Both with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdE _ _ _ _ _(YaCp _ YaAh eq_refl)Both)as(last&Loop&Ret).
apply Yuw in Ret;cbn[eval OPT_MMAP loc]in Ret.
destruct(FLOOKUP(locals last)(strlit "arr"))as[a|]eqn:A;[|discriminate Ret];destruct(FLOOKUP(locals last)(strlit "count"))as[n|]eqn:N;[|discriminate Ret];injection Ret as -> ->.
assert(Mb:mapped b)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(I:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite(QaO.Ybf(strlit "arr")YaBe eq_refl _ _ _ Loop Logic.I)in A.
rewrite(QaO.Ybf(strlit "count")YaBe eq_refl _ _ _ Loop Logic.I)in N.
pose proof(YbB9 entry last arr(n2w 0)count Mb A I N Loop)as Bound.
change(w2n(n2w 0:word 64))with 0 in Bound;rewrite N.add_0_l in Bound.
eapply N.le_trans;[exact Bound|];unfold Yxg,YjW;apply N.le_trans with((heapEnd-sourceBase+(16-1))/16);[apply N.Div0.div_le_mono;lia|lia].
Qed.
Theorem YbBD {F} (s t:state 64 F)hp fp sp out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\w2n count<=YjW 16/\YaGT s t hp fp sp(w2n count).
Proof.
intros M P O E;destruct(YaGU _ _ _ _ _ _ M P O E)as(count& -> &Frame).
pose proof(YbBC _ _ _ _ M E)as Size.
exists count;split;[reflexivity|split;[exact Size|apply Frame;change(w2n count<=1944059872)in Size;change(w2n count*16<2^64);lia]].
Qed.
End Q52.
Module Q1g.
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
Import QU QaN Qak Qdc QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qfy QQ Qaj QcY QhI.
Import Parameters SourceSemantics.
Import Qi2 QYB QdB Qad Qax ProtectedGlobal.
Import Q6F Q7U QWH Qa6 QaM QaH Q6Q.
Lemma YbBE p j i off:w2n j<w2n i ->w2n i<=YjW 16 ->off<=16 ->YlR p j<>(YgW p i 24+n2w off)%w.
Proof.
intros Lt Cap Off E;unfold YlR,YgW in E.
replace j with(n2w(w2n j):word 64)in E by apply n2w_w2n.
replace i with(n2w(w2n i):word 64)in E by apply n2w_w2n.
rewrite<-WORD_ADD_ASSOC,!word_mul_n2w,!word_add_n2w in E.
change(YjW 16)with 1944059872 in Cap.
apply(proj1(Ydy p(w2n j*24+16) (w2n i*24+off)ltac:(change(dimword 64)with(2^64);lia)ltac:(change(dimword 64)with(2^64);lia)))in E;lia.
Qed.
Lemma YbBF {F} (s t:state 64 F)p i cell addr keys count:Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr ->Ya s(strlit "keys")keys ->eval s YXi=Some(ValWord count) -> (forall off,In off[0;8;16] ->cell<>(YgW p i 24+n2w off)%w) ->evaluate(YbAV,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros P I Address Keys Count Sep E;destruct(YdV _ _ _ _ _ _ E)as(base&last&A&Rest& ->).
change(eval s(indexed_address(strlit "recs")(strlit "i")24)=Some base)in A;rewrite(Yvc _ _ _ _ _ _ P I)in A;injection A as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Rest)as(u&First&T);destruct(Ya1 _ _ _ _ T)as(v&Second&Remaining).
destruct(Ya1 _ _ _ _ Remaining)as(z&Third&End).
assert(R:Ya start(strlit "rec")(YgW p i 24))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Addr:Ya start(strlit "addr")addr)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Address).
pose proof(proj1(Ybl _ _ _ _ First))as Lu;pose proof(proj1(Ybl _ _ _ _ Second))as Lv.
assert(Ru:Ya u(strlit "rec")(YgW p i 24))by(unfold Ya;rewrite Lu;exact R).
assert(Rv:Ya v(strlit "rec")(YgW p i 24))by(unfold Ya;rewrite Lv;exact Ru).
assert(K:Ya u(strlit "keys")keys)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(Ct:eval v YXi=Some(ValWord count))by(rewrite(YbAb v s ltac:(rewrite Lv,Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity));exact Count).
destruct(YbS _ _ _(loc "addr")_ addr(Ybh _ _ _(n2w 0)R)Addr First)as(_&_&F0).
destruct(YbS _ _ _(loc "keys")_ keys(Ybh _ _ _(n2w 8)Ru)K Second)as(_&_&F8).
destruct(YbS _ _ _ _ _ _(Ybh _ _ _(n2w 16)Rv)Ct Third)as(_&_&F16).
destruct(YcZ _ _ _ _ End)as(new&_& ->).
change(memory z cell=memory start cell).
rewrite F16,F8,F0;try reflexivity;apply Sep;cbn;auto.
Qed.
Theorem YbBG {F} (s t:state 64 F)out:code s=Yi ->evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return out),t) ->Yx t=Yx s.
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(YNV _ _ _ _ _ _ _ Body)as(Guard&_).
assert(No:~YbB4 val).
{ intros(tail& ->);cbn[eval set_var set_locals locals]in Guard;rewrite FLOOKUP_UPDATE in Guard;destruct(decide(strlit "it"=strlit "it"));[|congruence].
assert(Len:(0<? list.LENGTH(ValWord(n2w 1:word 64)::tail))=true)by(apply N.ltb_lt;unfold list.LENGTH;cbn[List.length];lia).
rewrite Len in Guard;discriminate Guard. }
pose proof(YbB6(set_locals ls(dec_clock s))z _ C Call No)as Pure.
lazymatch type of Body with evaluate(?p,?st)=_=>pose proof(Ygj _(@YhD F)p eq_refl st u _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Body)as Tail end.
exact(eq_trans Tail Pure).
Qed.
Import QqB Qaz Qbb.
Lemma YbBH {F} (s t:state 64 F)keys j a:code s=Yi ->Ya s(strlit "keys")keys ->Ya s(strlit "j")j ->w2n keys+32*w2n j+32<=dimword 64 ->w2n a+8<=w2n keys ->evaluate(Yacx,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C Keys J Room Below E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yad0 L)as ->.
pose proof(YbBG(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Body)as(u&Copy&Advance);destruct(YcZ _ _ _ _ Advance)as(x&_& ->).
assert(K:Ya start(strlit "keys")keys)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Keys).
assert(I:Ya start(strlit "j")j)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
assert(S:FLOOKUP(locals start)(strlit "k")=Some val)by(unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbM _ _ _ _ _ Copy Logic.I)as(args&fn&params&sh&rv&fin&Args&Look&Run&_& ->).
change(OPT_MMAP(eval start)[indexed_address(strlit "keys")(strlit "j")32;loc "k";Const(n2w 32)]=Some args)in Args.
cbn[OPT_MMAP eval loc]in Args;rewrite(Yvc _ _ _ _ _ 32 K I),S in Args;injection Args as<-.
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Dst:Ya child(strlit "dst")(YgW keys j 32))by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya child(strlit "n")(n2w 32))by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Addr:w2n(YgW keys j 32)=w2n keys+32*w2n j).
{ unfold YgW,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n j*32))by lia;rewrite N.mod_small by lia;lia. }
pose proof(YXV child fin _ 32 rv Dst N ltac:(vm_compute;reflexivity)ltac:(rewrite Addr;lia)Run a ltac:(left;rewrite Addr;lia))as Clean.
exact(eq_trans Clean(f_equal(fun mg=>fst mg a)Data)).
Qed.
Theorem YbBI {F} (s t:state 64 F)keys j count a:code s=Yi ->Ya s(strlit "keys")keys ->Ya s(strlit "j")j ->eval s YXi=Some(ValWord count) ->w2n keys+32*w2n count<=dimword 64 ->w2n a+8<=w2n keys ->evaluate(copy_keys,s)=(None,t) ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t j Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t j ->C K J Count Room Below E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn[evaluate_body loc eval]in E;rewrite J in E;fold(eval s YXi)in E;rewrite Count in E.
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;destruct(N.ltb_spec(w2n j)(w2n count))as[Lt|Ge];[|injection E as<-;reflexivity].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yacx,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(YuF Yacx eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
pose proof(YbBH(dec_clock s)u keys j a C K J ltac:(lia)Below Step)as Here.
pose proof(YhZ(strlit "j")Yacx 1 eq_refl(dec_clock s)j J)as Next;rewrite Step in Next.
assert(Ku:Ya u(strlit "keys")keys)by(unfold Ya;rewrite(QaO.Ybf(strlit "keys")Yacx eq_refl _ _ _ Step Logic.I);exact K).
assert(Cu:eval u YXi=Some(ValWord count))by(rewrite(YbAb u(dec_clock s) (QaO.Ybf YbAS Yacx eq_refl _ _ _ Step Logic.I));exact Count).
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
exact(eq_trans(IH(clock u)ltac:(lia)u t _ eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Ku Next Cu Room Below E)Here).
Qed.
Theorem YbBJ {F} (s t:state 64 F)p i cell addr hp:mapped s ->heap_at s hp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->Ya s(strlit "addr")addr -> (forall off,In off[0;8;16] ->cell<>(YgW p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->evaluate(YbAU,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M(Hp&Good)P I Address Sep Below E.
destruct(YbAa _ _ M E)as(count&old&next&Count&SizeCap&At&End&Limit&Debit).
rewrite Hp in At;injection At as<-;specialize(Debit Good).
assert(Room:w2n hp+32*w2n count<=dimword 64)by(pose proof(w2n_lt next);lia).
destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YXi;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(child:=st)in*end.
assert(Size:Ya child(strlit "n")(count*n2w 32)%w)by(unfold child,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU child mid _ _(proj1 M)Size Call)as(base&Read&_&_& -> &Mem&_).
change(FLOOKUP(globals s)heap_key=Some(ValWord base))in Read;rewrite Hp in Read;injection Read as<-.
rewrite keys_shape in Body;destruct(YdV _ _ _ _ _ _ Body)as(v&u& [= <-] &Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Both)as(z&Loop&Finish).
assert(J0:Ya start(strlit "j")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya start(strlit "keys")hp)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ns:eval start YXi=Some(ValWord count))by(rewrite(YbAb start s ltac:(unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity));exact Count).
pose proof(YbBI start z hp _ count _(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))K J0 Ns Room Below Loop)as Clean.
assert(Kept:forall k,QaO.framed k copy_keys=true ->FLOOKUP(locals z)k=FLOOKUP(locals start)k)by(intros k Ok;exact(QaO.Ybf k copy_keys Ok _ _ _ Loop Logic.I)).
change(memory u cell=memory s cell);rewrite(YbBF z u p i cell addr hp count);try assumption.
- rewrite Clean;exact(f_equal(fun m=>m cell)Mem).
- unfold Ya;rewrite(Kept(strlit "recs")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P.
- unfold Ya;rewrite(Kept(strlit "i")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact I.
- unfold Ya;rewrite(Kept(strlit "addr")eq_refl);unfold start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Address.
- unfold Ya;rewrite(Kept(strlit "keys")eq_refl);exact K.
- rewrite(YbAb z start(Kept YbAS eq_refl));exact Ns.
Qed.
End Q1g.
Module QnP.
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
Import QU QaN Qak Qa4 QJ.
Local Opaque evaluate Yi.
Import QaB QbB QaZ Qfy Qaa QQ Qfv Qaj QcY Qba QhI.
Import Parameters SourceSemantics.
Import Qi2 QYB QdB Qad ProtectedGlobal.
Import Q6F Q7U QWH Qa6 QaM Qgv QhP QfC Qas Qaz Q52 Q1g QtE QbJ.
Definition YbBK {F} (s t:state 64 F)a:=forall hp fp sp,YaH s hp fp sp ->YbA hp fp sp ->w2n a+8<=w2n hp ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Lemma YbBL {F} (s u t:state 64 F)a:YbBK s u a ->YbBK u t a ->YbBK s t a.
Proof.
intros A B hp fp sp Ptr Ok Low;destruct(A _ _ _ Ptr Ok Low)as(q&Q&O&Grow&Mem).
destruct(B _ _ _ Q O ltac:(lia))as(r&R&O' &Grow' &Mem');exists r;split;[exact R|split;[exact O'|split;[lia|congruence]]].
Qed.
Local Lemma YbBM {F} (s t:state 64 F)a:Yx t=Yx s ->YbBK s t a.
Proof.
intros G hp fp sp P O Low;unfold Yx in G;injection G as Mem G.
exists hp;split;[unfold YaH;rewrite G;exact P|split;[exact O|split;[lia|rewrite Mem;reflexivity]]].
Qed.
Lemma YbBN {F}:@frame_call F(strlit "tx_list_item").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_tx_list_item) (Comb[One;One])).
- vm_compute;reflexivity.
- unfold Yh;cbn[guestFn_tx_list_item body];rlp_frame_effect(@YYk F).
Qed.
Lemma YbBO {F}:@frame_call F(strlit "tx_fixed_bytes").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_tx_fixed_bytes)One).
- exact Yad0.
- unfold Yh;cbn[guestFn_tx_fixed_bytes body];rlp_frame_effect(@YYk F).
Qed.
Definition prefix_callee f:=bool_decide(f=strlit "rlp_item" \/f=strlit "tx_fixed_bytes" \/f=strlit "tx_list_item" \/f=YbAx).
Lemma YbBP {F} f(vs:list(panSem.v 64))pc ls sh(s t:state 64 F)v a:prefix_callee f=true ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->mapped s ->evaluate(pc,s)=(Some(panSem.Return v),t) ->YbBK s t a.
Proof.
intros Check L M E hp fp sp P O Low;unfold prefix_callee in Check;apply bool_decide_spec in Check.
destruct Check as[->|[->|[->| ->]]].
all:try solve[assert(Pre:QtE.framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]);first[pose proof(YYk _ _ _ _ L s s t hp fp sp v Pre E)as Fm|pose proof(YbBO _ _ _ _ L s s t hp fp sp v Pre E)as Fm|pose proof(YbBN _ _ _ _ L s s t hp fp sp v Pre E)as Fm];destruct Fm as(_&_&Ptr& (_&_&Below) &_);exists hp;split;[exact Ptr|split;[exact O|split;[lia|apply Below;destruct O as(_&H&H' &_);lia]]]].
assert(Fn:FLOOKUP Yi YbAx=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YbBD _ _ _ _ _ _ M P O E)as(n&_&Cap&Room&Ptr&Ord& (_&_&Below) &_).
eexists;split;[exact Ptr|split;[exact Ord|split;[lia|apply Below;lia]]].
Qed.
Fixpoint prefix_protects(mark:prog 64->bool) (p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>prefix_protects mark q|Seq a b=>Ymo no_reads a&&prefix_protects mark b|DecCall _ _ f _ q=>prefix_callee f&&prefix_protects mark q|_=>false end.
Lemma YbBQ {F} mark q(v:state 64 F)p s a:caller_path mark q v p s ->prefix_protects mark p=true ->mapped s ->YbBK s v a.
Proof.
intro Path;induction Path;intros Check M.
- apply YbBM;reflexivity.
- cbn[prefix_protects]in Check;rewrite H in Check;exact(IHPath Check M).
- cbn[prefix_protects]in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as(Safe&Rest).
apply(YbBL _ mid _ _);[apply YbBM;exact(Ygj _(@YhD F)_ Safe _ _ _(proj1 M)H0)|exact(IHPath Rest(YI _ _ _ _ H0 M))].
- cbn[prefix_protects]in Check;rewrite H in Check;apply Bool.andb_true_iff in Check as(Safe&Rest).
destruct H0 as(vs&Args&L&Cl);rewrite(proj1 M)in L.
apply(YbBL _ mid _ _);[exact(YbBP _ _ _ _ _(set_locals ls(dec_clock s))mid _ _ Safe L M H1)|exact(IHPath Rest(YI _(set_locals ls(dec_clock s))_ _ H1 M))].
Qed.
Example key_prefix_frame:prefix_protects(Yfu "keys")YGX=true.
Proof. reflexivity. Qed.
Fixpoint ends_with_word(mark:prog 64->bool)key known(p:prog 64):bool:=if mark p then known else match p with|Dec x sh _ q|DecCall x sh _ _ q=>ends_with_word mark key(if decide(x=key)then bool_decide(sh=One)else known)q|Seq a b=>ends_with_word mark key(known&&QaO.framed key a)b|_=>false end.
Lemma YbBR {F} mark key q(v:state 64 F)p s:caller_path mark q v p s ->forall known,ends_with_word mark key known p=true ->(known=true ->exists w,Ya s key w) ->exists w,Ya v key w.
Proof.
intro Path;induction Path;intros known Check Prev;cbn[ends_with_word]in Check.
- destruct q;cbn[ends_with_word]in Check;rewrite H in Check;apply Prev,Check.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key))as[->|Ne].
+intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(YfC _ Sh)as(w& ->).
exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+intro Good;destruct(Prev Good)as(w&W);exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];intro Both;apply Bool.andb_true_iff in Both as(Good&Frame).
destruct(Prev Good)as(w&W);exists w;unfold Ya;rewrite(QaO.Ybf key a Frame _ _ _ H0 Logic.I);exact W.
- rewrite H in Check;eapply IHPath;[exact Check|];destruct(decide(k=key))as[->|Ne].
+intro Sh;apply bool_decide_spec in Sh;subst sh;destruct(YfC _ Sh)as(w& ->).
exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+intro Good;destruct(Prev Good)as(w&W);exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W.
Qed.
Example address_at_keys:ends_with_word(Yfu "keys")(strlit "addr")false YGX=true.
Proof. change(bool_decide(One=One)=true);apply bool_decide_spec;reflexivity. Qed.
Import Qa7W.
Theorem YbBS {F} (s t:state 64 F)hp fp sp p i cell:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i -> (forall off,In off[0;8;16] ->cell<>(YgW p i 24+n2w off)%w) ->w2n cell+8<=w2n hp ->evaluate(YGX,s)=(None,t) ->memory t cell=memory s cell.
Proof.
intros M Ptr O P I Sep Low E;destruct(YbAR _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k&last&Path&R&Slots&Body).
destruct(YbBQ _ _ _ _ _ _ Path key_prefix_frame M _ _ _ Ptr O Low)as(h&Pk&Ok&Grow&Clean).
destruct(YbBR _ _ _ _ _ _ Path false address_at_keys ltac:(discriminate))as(addr&Addr).
assert(Mk:mapped k)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
assert(Heap:heap_at k h)by(split;[apply Pk|exact(proj1(proj2 Ok))]).
assert(Pk':Ya k(strlit "recs")p)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact P).
assert(Ik:Ya k(strlit "i")i)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact I).
pose proof(YbBJ k last p i cell addr h Mk Heap Pk' Ik Addr Sep ltac:(lia)Body)as Kept.
destruct(Ysm _ _ _ _ _ Path _ _ Body)as(end_&Run&Mem);rewrite E in Run;injection Run as<-.
exact(eq_trans(f_equal(fun mg=>fst mg cell)Mem)(eq_trans Kept Clean)).
Qed.
Theorem YbBT {F} (s t:state 64 F)hp fp sp p i j:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->w2n j<w2n i ->w2n i<=YjW 16 ->w2n(YlR p j)+8<=w2n hp ->evaluate(YGX,s)=(None,t) ->memory t(YlR p j)=memory s(YlR p j).
Proof.
intros M Ptr O P I Lt Cap Low E;apply(YbBS _ _ _ _ _ _ _ _ M Ptr O P I);[|exact Low|exact E].
intros off[<-|[<-|[<-|[]]]];apply YbBE;assumption||discriminate||reflexivity.
Qed.
Import Qd8.
Lemma YbBU {F} (s t:state 64 F):code s=Yi ->evaluate(Yacx,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Yad0 L)as ->.
pose proof(YbBG(set_locals ls(dec_clock s))_ _ C Call)as Data.
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Body)as(u&Copy&Advance);destruct(YcZ _ _ _ _ Advance)as(x&_& ->).
destruct(YbM _ _ _ _ _ Copy Logic.I)as(args&fn&params&sh&rv&fin&Args&Look&Run&_& ->).
assert(Cs:code start=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
assert(D:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cs D Look)as ->.
exact(eq_trans(YOk(set_locals params(dec_clock start))fin _ Cs Run)(f_equal snd Data)).
Qed.
Lemma YbBV {F} (s t:state 64 F):code s=Yi ->evaluate(copy_keys,s)=(None,t) ->globals t=globals s.
Proof.
remember(clock s)as fuel;revert s t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t ->C E;unfold copy_keys in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[|injection E as<-;reflexivity].
destruct(clock s=?0)eqn:Clock;[discriminate E|];apply N.eqb_neq in Clock;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yacx,dec_clock s))as[[res|]u]eqn:Step.
{ pose proof(YuF Yacx eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock set_clock dec_clock]in Used.
exact(eq_trans(IH(clock u)ltac:(lia)u t eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)E)(YbBU(dec_clock s)_ C Step)).
Qed.
Lemma YbBW {F} (s t:state 64 F):evaluate(YbAV,s)=(None,t) ->globals t=globals s.
Proof.
intro E;destruct(YdV _ _ _ _ _ _ E)as(b&last&_&Body& ->).
destruct(Ya1 _ _ _ _ Body)as(u&A&T);destruct(Ya1 _ _ _ _ T)as(v&B&Rest).
destruct(Ya1 _ _ _ _ Rest)as(z&D&End);destruct(YcZ _ _ _ _ End)as(w&_& ->).
exact(eq_trans(proj2(Ybl _ _ _ _ D))(eq_trans(proj2(Ybl _ _ _ _ B))(proj2(Ybl _ _ _ _ A)))).
Qed.
Lemma YbBX {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YbAU,s)=(None,t) ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next.
Proof.
intros M P O E;destruct(Yhl _ _ _ _ _ _ _ E)as(args&pc&ls&sh&val&mid&last&Args&Look&Call&Body& ->).
change(OPT_MMAP(eval s)[Panop Mul[YXi;Const(n2w 32)]]=Some args)in Args;cbn[OPT_MMAP eval]in Args;destruct(eval s YXi)as[[[count]| |]|];try discriminate Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(YAp _ _ _ _(dec_clock s)mid hp fp sp val(proj1 M)P O Look Call)as(-> &Room&Ptr&Ok&_).
rewrite keys_shape in Body;destruct(YdV _ _ _ _ _ _ Body)as(w&z&_&Both& ->).
destruct(Ya1 _ _ _ _ Both)as(u&Loop&Finish).
lazymatch type of Loop with evaluate(_,?st)=_=>pose proof(YbBV st u(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))Loop)as G end.
exists(Yac hp(count*n2w 32)%w);split;[|split;[exact Ok|lia]].
change(YaH z(Yac hp(count*n2w 32)%w)fp sp);unfold YaH;rewrite(YbBW _ _ Finish),G;exact Ptr.
Qed.
Lemma YbBY {F} (s t:state 64 F)hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(YGX,s)=(None,t) ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next.
Proof.
intros M Ptr O E;destruct(YbAR _ _ _ _ key_row_path _ _ _ _(reached_root _ s)E)as(k&last&Path&R&Slots&Body).
assert(Low:w2n(n2w 0:word 64)+8<=w2n hp)by(change(8<=w2n hp);pose proof(proj1 O)as H;unfold sourceBase in H;lia).
destruct(YbBQ _ _ _ _ _(n2w 0)Path key_prefix_frame M _ _ _ Ptr O Low)as(h&Pk&Ok&Grow&_).
assert(Mk:mapped k)by(split;[rewrite(Ymf _ _ _ _ R);apply M|rewrite(YbJ _ _ _ _ R);apply M]).
destruct(YbBX _ _ _ _ _ Mk Pk Ok Body)as(q&Q&Ord&Larger).
destruct(Ysm _ _ _ _ _ Path _ _ Body)as(end_&Run&Mem);rewrite E in Run;injection Run as<-.
exists q;split;[unfold YaH;rewrite(f_equal snd Mem:globals t=globals last);exact Q|split;[exact Ord|lia]].
Qed.
  Fixpoint stored_widths(m:word 64->word_lab 64) (p:word 64) (idx:N) (ws:list N):Prop:=match ws with| []=>True|x::xs=>(exists w,m(YlR p(n2w idx))=panSem.Word w/\w2n w=x) /\stored_widths m p(idx+1)xs end.
Theorem YbBZ {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->YaH s hp fp sp ->YbA hp fp sp ->w2n i+list.LENGTH ws<=limit ->limit<=YjW 16 -> (forall j,w2n j<limit ->w2n(YlR p j)+8<=w2n hp) ->stored_widths(memory t)p(w2n i)ws/\ (forall j,w2n j<w2n i ->memory t(YlR p j)=memory s(YlR p j)).
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Cap Region.
- split;[exact Logic.I|reflexivity].
- cbn[list.LENGTH]in Size.
assert(Small:YjW 16<dimword 64)by(vm_compute;reflexivity).
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;lia).
destruct(YbBY(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")YGX eq_refl _ _ _ H Logic.I);exact P).
pose proof(YhZ(strlit "i")YGX 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
destruct(IHHistory next fp sp limit(YI _(dec_clock s)_ _ H M)Pu Next At Ord ltac:(lia)Cap ltac:(intros j J;specialize(Region j J);lia))as(Tail&Earlier).
rewrite Inc in Tail,Earlier;split.
+split;[exists w;rewrite n2w_w2n,(Earlier i ltac:(lia));auto|exact Tail].
+intros j J;rewrite(Earlier j ltac:(lia));exact(YbBT(dec_clock s)_ _ _ _ _ _ _ M Ptr O P I J ltac:(lia) (Region j ltac:(lia))H).
Qed.
Lemma YbBa p i off:w2n p+w2n i*24+24<=dimword 64 ->off<24 ->w2n(YgW p i 24+n2w off)%w=w2n p+w2n i*24+off.
Proof.
intros Room Small;assert(Prod:w2n(i*n2w 24)%w=w2n i*24)by(unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 24:word 64))with 24;apply N.mod_small;lia).
assert(Base:w2n(YgW p i 24)=w2n p+w2n i*24).
{ unfold YgW,word_add;rewrite w2n_n2w,Prod;apply N.mod_small;lia. }
rewrite Yo by(rewrite Base;lia);rewrite Base;reflexivity.
Qed.
Theorem YbBb {F} p(s t:state 64 F)i ws:decoded_rows p s i ws t ->forall hp fp sp limit,mapped s ->Ya s(strlit "recs")p ->Ya s(strlit "i")i ->YaH s hp fp sp ->YbA hp fp sp ->w2n i+list.LENGTH ws<=limit ->w2n p+limit*24<=w2n hp ->forall a,w2n a+8<=w2n p ->memory t a=memory s a.
Proof.
intro History;induction History;intros hp fp sp limit M P I Ptr O Size Region a Low;[reflexivity|].
cbn[list.LENGTH]in Size;pose proof(w2n_lt hp)as Fit.
assert(Inc:w2n(i+n2w 1)%w=w2n i+1)by(apply Yo;lia).
destruct(YbBY(dec_clock s)_ _ _ _ M Ptr O H)as(next&At&Ord&Grow).
assert(Pu:Ya u(strlit "recs")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "recs")YGX eq_refl _ _ _ H Logic.I);exact P).
pose proof(YhZ(strlit "i")YGX 1 eq_refl(dec_clock s)i I)as Next;rewrite H in Next.
rewrite(IHHistory next fp sp limit(YI _(dec_clock s)_ _ H M)Pu Next At Ord ltac:(lia)ltac:(lia)a Low).
apply(YbBS(dec_clock s)_ _ _ _ _ _ _ M Ptr O P I);[|lia|exact H].
intros off Off Eq;assert(Small:off<24)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
pose proof(YbBa p i off ltac:(lia)Small)as Addr;rewrite<-Eq in Addr;lia.
Qed.
End QnP.
Module Q9j.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaH QZ Qfy QQ Qi2 QaB QbB QaZ.
Definition au_key:=strlit "au".
Definition YbBc off:=increment(strlit "tx")(n2w off).
Definition YbBd off idx:prog 64:=Store(YbBc off)(RField idx(Var Local au_key)).
Definition advance_arg:prog 64:=Assign Local(strlit "k")(increment(strlit "k")(n2w 1)).
Definition YbBe:=Seq(YbBd 272 0)(Seq(YbBd 280 1)advance_arg).
Definition YbBf:=DecCall au_key(Comb[One;One])(strlit "decode_authorizations") [RField 0(Var Local(strlit "aul"));RField 1(Var Local(strlit "aul"))]YbBe.
Definition YbBg:=DecCall(strlit "aul")(Comb[One;One])(strlit "tx_list_item") [Var Local(strlit "arr");Var Local(strlit "k")]YbBf.
Definition YbBh:exp 64:=Cmp asm.Equal(Var Local(strlit "t"))(Const(n2w 4)).
Definition YXp:=If YbBh YbBg Skip.
Definition YbBi(p:prog 64):=match p with Seq(If _(DecCall key _ _ _ _)_)_=>bool_decide(key=strlit "aul")|_=>false end.
Definition YzL:=Yh guestFn_decode_transaction_rlp.
Definition YbBj:=match prefix_target YbBi[]YzL with Some(Seq _ q)=>q|_=>Skip end.
Local Opaque evaluate Yi YbBj.
Lemma YbBk {F} (s t:state 64 F)tx:mapped s ->Ya s(strlit "tx")tx ->evaluate(YbBf,s)=(None,t) ->exists count,Yj t tx 280=panSem.Word count/\w2n count<=YjW 16/\7816*w2n count<dimword 64.
Proof.
intros M Tx Run;destruct(Yhl _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&last&Args&L&Decode&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_authorizations")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_authorizations,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(Yb9F(set_locals ls(dec_clock s))_ _ M Decode)as(arr&count& -> &Size&Room).
lazymatch type of Body with evaluate(_,?st)=_=>set(start:=st)in*end.
destruct(Ya1 _ _ _ _ Body)as(u&A&Tail);destruct(Ya1 _ _ _ _ Tail)as(v&B&End).
assert(Lu:forall key,FLOOKUP(locals u)key=FLOOKUP(locals start)key)by(intro key;exact(QaO.Ybf key(YbBd 272 0)eq_refl _ _ _ A Logic.I)).
assert(Addr:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Val:eval u(RField 1(Var Local au_key))=Some(ValWord count)).
{ cbn[eval];rewrite Lu;unfold start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbS _ _ _ _ _ _(Ybh u _ _(n2w 280)Addr)Val B)as(_&Saved&_).
destruct(YcZ _ _ _ _ End)as(nv&_& ->).
exists count;split;[exact Saved|auto].
Qed.
End Q9j.
Module QaP.
Import Base Classical.
Import words.
Import panSem.
Open Scope N_scope.
  Definition Yxe:=word 64 ->word_lab 64.
Definition footprint:=word 64 ->Prop.
Definition Yiy(a b:footprint) :=forall x,a x ->b x ->False.
Record heap_assertion:= {
cells:footprint;holds:Yxe ->Prop;holds_local:forall m m', (forall a,cells a ->m' a=m a) ->holds m ->holds m' }.
Definition Yi6(addr:word 64) (value:word_lab 64):heap_assertion.
Proof.
refine {|cells:=fun a=>a=addr;holds:=fun m=>m addr=value|}.
intros m m' Same H;rewrite(Same addr eq_refl);exact H.
Defined.
Definition YbBl(p q:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells p a \/cells q a;holds:=fun m=>Yiy(cells p)(cells q) /\holds p m/\holds q m|}.
intros m m' Same(D&P&Q);split;[exact D|split].
- apply(holds_local p m m');[intros a H;apply Same;left;exact H|exact P].
- apply(holds_local q m m');[intros a H;apply Same;right;exact H|exact Q].
Defined.
Definition YvP(w:footprint) (m m':Yxe):=forall a,~w a ->m' a=m a.
Lemma Y5k(p:heap_assertion)w m m':YvP w m m' ->Yiy(cells p)w ->holds p m ->holds p m'.
Proof. intros W D;apply holds_local;intros a Read;apply W;exact(D a Read). Qed.
Definition YbBm(base:word 64):footprint:=fun a=>w2n base<w2n a+8.
Definition owned_below(p:heap_assertion)(base:word 64):=forall a,cells p a ->w2n a+8<=w2n base.
Lemma YbBn(p:heap_assertion)base m m': (forall a,w2n a+8<=w2n base ->m' a=m a) ->owned_below p base ->holds p m ->holds p m'.
Proof.
intros W Below;apply(Y5k p(YbBm base)m m');[intros a H;apply W;unfold YbBm in H;lia|].
intros a H;unfold YbBm;specialize(Below a H);lia.
Qed.
End QaP.
