From Candidate Require Import ProofBatch0002 ProofBatch0000 ProofBatch0001.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit ByteCodec HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require BitmapImageFacts SourceMemoryInstallation.

Module Qae.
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
Import QlH QZ QU QoV QT QN.
Open Scope N_scope.

Import QaZ.

Import alignment.
Definition Yz:word 64:=n2w 2952790016.
Definition Yab(p n:word 64) :=align 3(p+(n+n2w 7))%w.
Lemma YaAI p n:w2n p<=w2n Yz ->w2n n<=w2n(Yz-p)%w ->
w2n p+w2n n<=w2n(Yab p n).
Proof.
intros P Narg;rewrite word_sub_w2n in Narg by(apply WORD_LS;assumption).
change(w2n Yz)with 2952790016 in*;unfold Yab;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Lemma YaAJ {F} (s t:state 64 F)p q value:
Ya s(strlit "p")p ->Ya s(strlit "q")q ->
evaluate(Seq(Assign Global(strlit "heap_ptr") (Var Local(strlit "q")))
(panLang.Return(Var Local(strlit "p"))),s)=(Some(panSem.Return value),t) ->
value=ValWord p/\ memory t=memory s/\ globals t=globals s|+ (strlit "heap_ptr",ValWord q).
Proof.
intros P Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Q in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_kvar set_global globals locals set_globals]in E.
rewrite P in E;destruct(_<=?_)in E;[injection E as<- <-;auto|discriminate E].
Qed.
Lemma YdT {F} (s t:state 64 F)bytes value:
code s=Yi ->Ya s(strlit "n")bytes ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return value),t) ->
exists p,let q:=Yab p bytes in
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p) /\
(w2n p<=w2n Yz ->w2n p+w2n bytes<=w2n q) /\ w2n q<=w2n Yz/\
value=ValWord p/\ memory t=memory s/\ globals t=globals s|+ (strlit "heap_ptr",ValWord q).
Proof.
intros C Narg E;unfold Yh in E;cbn[guestFn_alloc body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&u&P0&U& ->).
apply Y2m in U;[|exact C];destruct U as[first D].
destruct(YOa _ _ _ first)as(avail&n&Diff&Size&space).
destruct(Ya8X _ _ _ _ Diff)as(lim&p&Lim&P& ->).
injection Lim as<-;cbn[eval set_var set_locals locals]in P,Size;rewrite FLOOKUP_UPDATE in P,Size.
change(Some pv=Some(ValWord p))in P;injection P as ->.
change(FLOOKUP(locals s) (strlit "n")=Some(ValWord n))in Size;rewrite Narg in Size;injection Size as<-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(qv&v&Q&V& ->).
cbn[eval extra.OPT_MMAP set_var set_locals locals]in Q;rewrite !FLOOKUP_UPDATE in Q;cbn in Q;rewrite Narg in Q.
assert(qv=ValWord(Yab p bytes)).
{ unfold Yab;rewrite align_bitwise_and;injection Q as<-;reflexivity. }
subst qv;apply Y2m in V;[|exact C];destruct V as[second R].
destruct(YOa _ _ _ second)as(upper&next&Ub&Next&order);injection Ub as<-.
cbn[eval set_var set_locals locals]in Next;rewrite FLOOKUP_UPDATE in Next;injection Next as<-.
exists p;cbn zeta;split;[exact P0|split;[intro safe;apply YaAI;assumption|split;[exact order|]]].
apply(YaAJ _ _ p(Yab p bytes)_)in R;[exact R| |];unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qae.

Module Qaw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qae QZ.
Definition scalar_field(names:list decname) (e:exp 64) :=
match e with Const _=>true|Var Local x=>List.existsb(fun k=>bool_decide(k=x))names|_=>false end.
Definition YCa {F} names(s:state 64 F) :=forall k,List.In k names ->exists w,FLOOKUP(locals s)k=Some(Val w).
Lemma YaAK {F} names e(s:state 64 F) :
scalar_field names e=true ->YCa names s ->exists w,eval s e=Some(Val w).
Proof.
destruct e;cbn[scalar_field];try discriminate.
- intros;exists(panSem.Word w);reflexivity.
- destruct v;[|discriminate];intros M V;apply List.existsb_exists in M as[k[inside eq]].
apply bool_decide_spec in eq;subst;eapply V;exact inside.
Qed.
Fixpoint init_fields key names size(p:prog 64) :=
match p with
|Seq(Store(Op Add[Var Local k;Const off])e)tail=>
bool_decide(k=key) && (w2n off+8<=?size) &&scalar_field names e&&init_fields key names size tail
|panLang.Return(Var Local k)=>bool_decide(k=key)
|_=>false end.
Lemma YaAL {F} a e tail(s t:state 64 F)addr w value:
eval s a=Some(ValWord addr) ->eval s e=Some(Val w) ->
evaluate(Seq(Store a e)tail,s)=(Some(panSem.Return value),t) ->
exists u,locals u=locals s/\ globals u=globals s/\
(forall x,x<>addr ->memory u x=memory s x) /\ evaluate(tail,u)=(Some(panSem.Return value),t).
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Store _ _))in E;cbn[evaluate_body]in E;rewrite A,V in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec(pred_set.IN addr(memaddrs s)))eqn:B;[|discriminate].
exists(set_memory(combin.UPDATE addr w(memory s))s);split;[reflexivity|split;[reflexivity|split;[|exact E]]];intros x X;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Definition Yxa(base:word 64)size(addr:word 64) :=w2n addr<w2n base \/w2n base+size<=w2n addr.
Lemma YaAM {F} key names size p:
init_fields key names size p=true ->forall(s t:state 64 F)base value,
Ya s key base ->YCa names s ->w2n base+size<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return value),t) ->
value=ValWord base/\ globals t=globals s/\ (forall x,Yxa base size x ->memory t x=memory s x).
Proof.
revert p;fix IH 1;intros p check s t base value W S room E;destruct p;cbn[init_fields]in check;try discriminate.
- destruct p1;try discriminate;destruct e;try discriminate;destruct b;try discriminate.
destruct l as[|ea[|eb[|ec rest]]];try discriminate;destruct ea;try discriminate;destruct v;try discriminate;destruct eb;try discriminate.
repeat rewrite Bool.andb_true_iff in check;destruct check as[[[name offset]scalar]more];apply bool_decide_spec in name;subst.
apply N.leb_le in offset;destruct(YaAK _ _ _ scalar S)as(v&V).
assert(addr:eval s(Op Add[Var Local key;Const w])=Some(ValWord(base+w)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite W;change(Some(ValWord(base+(w+n2w 0))%w)=Some(ValWord(base+w)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YaAL _ _ _ _ _ _ _ _ addr V E)as(u&Lu&Gu&mem&R).
assert(Wu:Ya u key base)by(unfold Ya;rewrite Lu;exact W).
assert(Su:YCa names u)by(intros k K;rewrite Lu;apply S,K).
destruct(IH _ more u t base value Wu Su room R)as(-> &G&M);split;[reflexivity|split;[congruence|]].
intros x O;rewrite(M _ O);apply mem;intros ->;unfold Yxa in O.
assert(P:w2n(base+w)%w=w2n base+w2n w)by(unfold word_add;rewrite w2n_n2w,N.mod_small;lia);lia.
- destruct e;try discriminate;destruct v;try discriminate;apply bool_decide_spec in check;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite W in E;destruct(_<=?_);[injection E as<- <-;repeat split|discriminate].
Qed.

Lemma Ya8 {F} name sh f es p(s t:state 64 F)out:
evaluate(DecCall name sh f es p,s)=(Some(panSem.Return out),t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\
lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val(set_locals(locals s)z))=(Some(panSem.Return out),u) /\ t=YcQ s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool;[|discriminate]. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption||reflexivity.
Qed.

Lemma Yew:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition Y01 {F} (s t:state 64 F)base size value:=
value=ValWord base/\ w2n base+size<=w2n(Yab base(n2w size)) /\
w2n(Yab base(n2w size))<=w2n Yz/\
globals t=globals s|+ (strlit "heap_ptr",ValWord(Yab base(n2w size))) /\
forall x,Yxa base size x ->memory t x=memory s x.
Lemma YaAN {F} key names size p:
~List.In key names ->size<dimword 64 ->init_fields key names size p=true ->
forall(s t:state 64 F)base value,code s=Yi ->
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->
YCa names s ->
evaluate(DecCall key One(strlit "alloc") [Const(n2w size)]p,s)=(Some(panSem.Return value),t) ->
Y01 s t base size value.
Proof.
intros new small checks s t base value C H safe S E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ptr&u&v&args&L&init&fields& ->).
cbn[extra.OPT_MMAP eval]in args;injection args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
apply(YdT _ _(n2w size)_)in init;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w size:word 64))) (strlit "n")=Some(ValWord(n2w size)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct init as(p0&start&room&ceiling& -> &mem&glob).
change(FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord p0))in start;rewrite H in start;injection start as<-.
specialize(room safe);rewrite w2n_n2w,N.mod_small in room by exact small.
set(entry:=set_var key(ValWord base) (set_locals(locals s)u))in fields.
assert(W:Ya entry key base)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(V:YCa names entry).
{ intros k K;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[eq|];[subst;contradiction|exact(S _ K)]. }
pose proof(w2n_lt Yz)as cap.
destruct(YaAM _ _ _ _ checks entry v base value W V ltac:(lia)fields)as(-> &G&M).
unfold Y01;repeat split;try assumption.
- change(globals v=globals s|+ (strlit "heap_ptr",ValWord(Yab base(n2w size))));rewrite G;exact glob.
- intros x outside;change(memory v x=memory s x);rewrite(M x outside);change(memory u x=memory s x);rewrite mem;reflexivity.
Qed.
Definition YaAO(d:decl 64) :=match Yh d with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma YaAP {F} (s t:state 64 F)base value:code s=Yi ->
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->
YCa[strlit "hash"]s ->evaluate(Yh guestFn_node_new_hashed,s)=(Some(panSem.Return value),t) ->
Y01 s t base 32 value.
Proof. apply(YaAN(strlit "nd") [strlit "hash"]32(YaAO guestFn_node_new_hashed));[intros[bad|bad];discriminate||contradiction|vm_compute;reflexivity|reflexivity]. Qed.
Lemma YaAQ {F} (s t:state 64 F)base value:code s=Yi ->
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->
YCa(List.map strlit["nib";"nlen";"vptr";"vlen"])s ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return value),t) ->Y01 s t base 64 value.
Proof. apply(YaAN(strlit "nd")_ 64(YaAO guestFn_node_new_leaf));[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity]. Qed.
Lemma YaAR {F} (s t:state 64 F)base value:code s=Yi ->
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->
YCa(List.map strlit["nib";"nlen";"child"])s ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return value),t) ->Y01 s t base 56 value.
Proof. apply(YaAN(strlit "nd")_ 56(YaAO guestFn_node_new_ext));[cbn;intuition discriminate|vm_compute;reflexivity|reflexivity]. Qed.


Import Q8i.
Theorem YaAS {F} (s t:state 64 F)base size value lo hi top fs:
Y01 s t base size value ->w2n Yz<=lo ->hi<=dimword 64 ->
witness_chain(memory s)lo hi top fs ->witness_chain(memory t)lo hi top fs.
Proof.
intros(_&allocated&ceiling&_&outside)floor limit chain.
apply(YH9 fs(memory s) (memory t)lo lo hi top);try assumption;try lia.
intros a range;apply outside;right;lia.
Qed.
End Qaw.

Module Qa6.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i QaG QaK Qaw QZ.
Fixpoint allocation_tail(key:decname) (p:prog 64) :option(prog 64) :=
match p with
|DecCall dst _ fn _ tail=>if bool_decide(dst=key/\ fn=strlit "scratch_alloc")then Some tail else allocation_tail key tail
|Dec _ _ _ q=>allocation_tail key q
|Seq a b|If _ a b=>match allocation_tail key a with Some q=>Some q|None=>allocation_tail key b end
|_=>None end.
Definition Y5b key:=match allocation_tail key(Yh guestFn__decode_step)with Some p=>p|None=>panLang.Skip end.
Definition YaAT:=list(N*word 64).
Fixpoint store_trace {F} (s:state 64 F)base result(writes:YaAT) (p:prog 64) :Prop:=
match writes,p with
| [],panLang.Return e=>forall u:state 64 F,locals u=locals s ->eval u e=Some result
| (i,w)::rest,Seq(Store a e)tail=>
(forall u:state 64 F,locals u=locals s ->eval u a=Some(ValWord(base+n2w i)%w) /\ eval u e=Some(ValWord w)) /\
store_trace s base result rest tail
|_,_=>False end.
Fixpoint written_value base(writes:YaAT) (a:word 64) (old:word_lab 64) :=
match writes with
| []=>old
| (i,w)::rest=>written_value base rest a(if decide(a=(base+n2w i)%w)then panSem.Word w else old)
end.
Lemma YaAU {F} (orig s t:state 64 F)base result writes p v:
locals s=locals orig ->store_trace orig base result writes p ->
evaluate(p,s)=(Some(panSem.Return v),t) ->
v=result/\ globals t=globals s/\ forall a,memory t a=written_value base writes a(memory s a).
Proof.
revert p s;induction writes as[|[i w]rest IH];intros p s L;destruct p;cbn[store_trace];try contradiction.
- intros V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(V _ L)in E;destruct(_<=?_)in E;[injection E as<- <-;auto|discriminate].
- destruct p1;try contradiction;intros[values trace]E;destruct(values _ L)as[addr value].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Store _ _))in E;cbn[evaluate_body]in E;rewrite addr,value in E.
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec(pred_set.IN(base+n2w i)%w(memaddrs s)));[|discriminate].
destruct(IH p2(set_memory(combin.UPDATE(base+n2w i)%w(panSem.Word w) (memory s))s)L trace E)as(-> &G&M);split;[reflexivity|split;[exact G|]].
intro a;rewrite(M a);cbn[written_value set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _), (decide _);congruence.
Qed.
Lemma Ydn(base:word 64)x y:x<dimword 64 ->y<dimword 64 ->
(base+n2w x)%w=(base+n2w y)%w<->x=y.
Proof.
intros X Y;split;[intro E|intros ->;reflexivity].
assert(n2w x=n2w y:>word 64)by(replace(n2w x:word 64)with((base+n2w x)-base)%w by stack_removeProof.wring;
rewrite E;stack_removeProof.wring).
apply(f_equal w2n)in H;rewrite !w2n_n2w,!N.mod_small in H by assumption;exact H.
Qed.
Fixpoint offset_value(writes:YaAT)i(old:word_lab 64) :=
match writes with[]=>old| (j,w)::rest=>offset_value rest i(if i=?j then panSem.Word w else old)end.
Lemma YTz writes base i old:i<dimword 64 ->List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
written_value base writes(base+n2w i)%w old=offset_value writes i old.
Proof.
intros I H;revert old;induction H as[|[j w]rest J R IH];intros old;[reflexivity|].
cbn[written_value offset_value];rewrite IH;destruct(decide _)as[eq|ne],(N.eqb_spec i j);try reflexivity.
- apply Ydn in eq;assumption||contradiction.
- subst;contradiction.
Qed.

Definition Yv0(q:word 64) :panSem.v 64:=panSem.RStruct[ValWord(n2w 1);ValWord q].
Definition YaAV br arr p n:YaAT:= [(8,n2w 2);(16,br);(24,arr);(32,n2w 0);(40,n2w 0);(48,p);(56,n)].
Definition YaAW arr p n np nl:YaAT:= [(8,n2w 1);(24,arr);(48,p);(56,n);(64,np);(72,nl)].
Ltac trace_field:=
intros u L;cbn[eval extra.OPT_MMAP];rewrite L;
repeat match goal with H:FLOOKUP _ _=Some _|- context[FLOOKUP ?ls ?k]=>progress rewrite H end;
try split;reflexivity.
Lemma YaAX {F} (s:state 64 F)q br arr p n:
Ya s(strlit "rec2")q ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
store_trace s q(Yv0 q) (YaAV br arr p n) (Y5b(strlit "rec2")).
Proof.
unfold Ya;intros Q B A P Narg;
cbv[Y5b allocation_tail Yh guestFn__decode_step body YaAV store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.
Lemma YaAY {F} (s:state 64 F)q arr p n np nl flag:
Ya s(strlit "rec")q ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->
Ya s(strlit "n")n ->FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
store_trace s q(Yv0 q) (YaAW arr p n np nl) (Y5b(strlit "rec")).
Proof.
unfold Ya;intros Q A P Narg CN;
cbv[Y5b allocation_tail Yh guestFn__decode_step body YaAW store_trace];
repeat(split;[trace_field|]);trace_field.
Qed.

Lemma YaAZ ws q a old:
List.Forall(fun x:N*word 64=>fst x<88)ws ->w2n q+88<=dimword 64 ->Yxa q 88 a ->
written_value q ws a old=old.
Proof.
intros fields room O;revert old;induction fields as[|[i w]rest bound next IH];intros old;[reflexivity|].
cbn[written_value];rewrite IH;destruct(decide _)as[->|];[|reflexivity].
unfold Yxa in O;cbn[fst]in bound;rewrite Yq in O by lia;lia.
Qed.
Definition YaAa {F} (s t:state 64 F)q value f:=
value=Yv0 q/\ globals t=globals s/\ YMl(memory t)q f/\
forall a,Yxa q 88 a ->memory t a=memory s a.
Lemma YaAb {F} (s t:state 64 F)q value f ws program:
store_trace s q(Yv0 q)ws program ->List.Forall(fun x:N*word 64=>fst x<88)ws ->
(forall old,offset_value ws 8 old=panSem.Word(match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 2 end)) ->
(match f with ExtensionFrame=>True|BranchFrame i=>i<16/\ forall old,offset_value ws 32 old=panSem.Word(n2w i)end) ->
w2n q+88<=dimword 64 ->evaluate(program,s)=(Some(panSem.Return value),t) ->YaAa s t q value f.
Proof.
intros trace small kind index room E;destruct(YaAU _ _ _ _ _ _ _ _ eq_refl trace E)as(-> &G&M).
assert(fit:List.Forall(fun x:N*word 64=>fst x<dimword 64)ws).
{ eapply List.Forall_impl;[|exact small];intros x H;exact(N.lt_trans(fst x)88(dimword 64)H ltac:(vm_compute;reflexivity)). }
assert(K:memory t(q+n2w 8)%w=panSem.Word(match f with ExtensionFrame=>n2w 1|BranchFrame _=>n2w 2 end)).
{ rewrite M,YTz;[apply kind|vm_compute;reflexivity|exact fit]. }
split;[reflexivity|split;[exact G|split]].
- destruct f;[exact K|];destruct index as[bound index];split;[exact bound|split;[exact K|]].
rewrite M,YTz;[apply index|vm_compute;reflexivity|exact fit].
- intros a O;rewrite M;apply YaAZ;assumption.
Qed.
Theorem YaAc {F} (s t:state 64 F)q br arr p n v:
Ya s(strlit "rec2")q ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->w2n q+88<=dimword 64 ->
evaluate(Y5b(strlit "rec2"),s)=(Some(panSem.Return v),t) ->YaAa s t q v(BranchFrame 0).
Proof.
intros Q B A P Narg;apply(YaAb _ _ _ _ _ _ _(YaAX _ _ _ _ _ _ Q B A P Narg));
[repeat constructor|reflexivity|split;[vm_compute;reflexivity|reflexivity]].
Qed.
Theorem YaAd {F} (s t:state 64 F)q arr p n np nl flag v:
Ya s(strlit "rec")q ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->
Ya s(strlit "n")n ->FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->
w2n q+88<=dimword 64 ->evaluate(Y5b(strlit "rec"),s)=(Some(panSem.Return v),t) ->YaAa s t q v ExtensionFrame.
Proof.
intros Q A P Narg CN;apply(YaAb _ _ _ _ _ _ _(YaAY _ _ _ _ _ _ _ _ Q A P Narg CN));
[repeat constructor|reflexivity|exact Logic.I].
Qed.
End Qa6.

Module Qwl.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Definition YaAe:=
match Yh guestFn_rlp_list_to_slices with
|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _(DecCall _ _ _ _ p))_))))=>p
|_=>panLang.Skip end.
Definition Yoc(arr i:word 64) :=Ygp arr i 16.
Definition descriptor {F} (s:state 64 F)arr i start len:=
memory s(Yoc arr i)=panSem.Word start/\ memory s(Yoc arr i+n2w 8)%w=panSem.Word len.
Lemma YaAf {F} (s t:state 64 F)arr i p off len:
Ya s(strlit "arr")arr ->Ya s(strlit "i")i ->
Ya s(strlit "p")p ->Ya s(strlit "off")off ->Ya s(strlit "total")len ->
evaluate(YaAe,s)=(None,t) ->
descriptor t arr i(p+off)%w len/\
Ya t(strlit "off") (off+len)%w/\ Ya t(strlit "i") (i+n2w 1)%w/\ globals t=globals s/\
forall a,a<>Yoc arr i ->a<>(Yoc arr i+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Arr I P O Len E.
destruct(Ya4 _ _ _ _ E)as(u&W1&Next).
destruct(Ya4 _ _ _ _ Next)as(z&W2&Tail).
destruct(Ya4 _ _ _ _ Tail)as(v&Off&Inc).
destruct(Ybj _ _ _ _ W1)as(Lu&Gu).
destruct(Ybj _ _ _ _ W2)as(Lz&Gz).
pose proof(Yus _ _ _ _ _ 16 Arr I)as Addr.
pose proof(Ya7q _ _ _ _ _ P O)as Src.
destruct(YbH _ _ _ _ _ _ Addr Src W1)as(_&First&Other1).
assert(Addr8:eval u(Op Add[Var Local(strlit "arr");Panop Mul[Var Local(strlit "i");Const(n2w 16)];Const(n2w 8)])=Some(ValWord(Yoc arr i+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Lu,Arr,I;unfold Yoc,Ygp.
change(Some(ValWord(arr+(i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+i*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity. }
assert(T:Ya u(strlit "total")len)by(unfold Ya;rewrite Lu;exact Len).
destruct(YbH _ _ _(Var Local(strlit "total"))_ _ Addr8 T W2)as(_&Second&Other2).
assert(Oz:Ya z(strlit "off")off)by(unfold Ya;rewrite Lz,Lu;exact O).
assert(Tz:Ya z(strlit "total")len)by(unfold Ya;rewrite Lz;exact T).
destruct(YcX _ _ _ _ Off)as(val&Eval& ->);rewrite(Ya7q _ _ _ _ _ Oz Tz)in Eval;injection Eval as<-.
assert(Iv:Ya(set_var(strlit "off") (ValWord(off+len)%w)z) (strlit "i")i).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lu;exact I. }
destruct(YcX _ _ _ _ Inc)as(val&Eval& ->);change(eval(set_var(strlit "off") (ValWord(off+len)%w)z) (increment(strlit "i") (n2w 1))=Some val)in Eval;rewrite(Ybd _ _ _(n2w 1)Iv)in Eval;injection Eval as<-.
assert(distinct:Yoc arr i<>(Yoc arr i+n2w 8)%w).
{ intro H;assert(bad:0=8)by(apply(proj1(Ydn(Yoc arr i)0 8 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)));rewrite(proj1 WORD_ADD_0);exact H);discriminate. }
unfold descriptor,Ya;cbn[set_var set_locals locals memory globals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try exact Second;try congruence.
- rewrite Other2 by exact distinct;exact First.
- intros a D1 D2;rewrite Other2,Other1 by assumption;reflexivity.
Qed.

Definition YuF {F} (s:state 64 F)arr(count lo hi:N) :=
forall j,j<count ->exists p n,descriptor s arr(n2w j)p n/\
lo<=w2n p/\ 0<w2n n/\ w2n p+w2n n<=hi.

Lemma Yzs arr j k:
Yoc arr(n2w j)=(arr+n2w(j*16))%w/\
(Yoc arr(n2w j)+n2w k)%w=(arr+n2w(j*16+k))%w.
Proof.
unfold Yoc,Ygp;rewrite word_mul_n2w;split;[reflexivity|].
rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity.
Qed.

Theorem YaAg {F} (s t:state 64 F)arr i p off len lo hi:
YuF s arr i lo hi ->
(i+1)*16<=dimword 64 ->hi<dimword 64 ->lo<=w2n p ->0<w2n len ->
w2n p+w2n off+w2n len<=hi ->
Ya s(strlit "arr")arr ->Ya s(strlit "i") (n2w i) ->
Ya s(strlit "p")p ->Ya s(strlit "off")off ->Ya s(strlit "total")len ->
evaluate(YaAe,s)=(None,t) ->YuF t arr(i+1)lo hi.
Proof.
intros prefix capacity cap low nz upper A I P O L E.
destruct(YaAf _ _ _ _ _ _ _ A I P O L E)as(written&_&_&_&untouched).
intros j lt;destruct(N.eq_dec j i)as[->|ne].
- exists(p+off)%w,len;split;[exact written|];unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
- destruct(prefix j ltac:(lia))as(src&size& [addr length] &bounds).
exists src,size;split;[|exact bounds];unfold descriptor.
split;rewrite untouched;try assumption;
rewrite ?(proj2(Yzs arr j 8)),?(proj2(Yzs arr i 8)),
?(proj1(Yzs arr j 8)),?(proj1(Yzs arr i 8));
intro EQ;apply Ydn in EQ;lia.
Qed.
End Qwl.

Module Q3M.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD.
Definition YaAh:=
match Yh guestFn_rlp_list_to_slices with
|DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ p)_))))=>p
|_=>panLang.Skip end.

Lemma YaAi:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=
Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate YaAe.
Lemma YaAj {F} : @Y1y F(strlit "rlp_item_total_unchecked").
Proof. eapply(Ya8j Ya8o);[exact YaAi|apply Ya8p|vm_compute;reflexivity]. Qed.

Definition YaAk {F} (s:state 64 F)addr len:=
forall pc ls rt v z,lookup_code Yi(strlit "rlp_item_total_unchecked") [ValWord addr]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->v=ValWord len.

Theorem YaAl {F} (s t:state 64 F)arr i p off len lo hi:
code s=Yi ->YaAk s(p+off)%w len ->
YuF s arr i lo hi -> (i+1)*16<=dimword 64 ->
hi<dimword 64 ->lo<=w2n p ->0<w2n len ->w2n p+w2n off+w2n len<=hi ->
Ya s(strlit "arr")arr ->Ya s(strlit "i") (n2w i) ->
Ya s(strlit "p")p ->Ya s(strlit "off")off ->
evaluate(YaAh,s)=(None,t) ->
YuF t arr(i+1)lo hi/\ Ya t(strlit "off") (off+len)%w/\
Ya t(strlit "i") (n2w i+n2w 1)%w/\ globals t=globals s/\
(forall a,a<>Yoc arr(n2w i) ->a<>(Yoc arr(n2w i)+n2w 8)%w ->memory t a=memory s a).
Proof.
intros C Read Prefix Capacity Cap Base Positive End A I P O E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total_unchecked")
[Op Add[Var Local(strlit "p");Var Local(strlit "off")]]YaAe,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(Ya7q _ _ _ _ _ P O),C in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try discriminate E.
match type of B with context[panSem.Return ?v]=>pose proof(YaAj _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)as MG;
rewrite(Read _ _ _ _ _ L B)in E end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(YaAe,?u)]=>set(entry:=u)in*end.
destruct(evaluate(YaAe,entry))as[r u]eqn:W;injection E as -> <-.
unfold Yy in MG;injection MG as Mem Glob.
assert(M:memory entry=memory s)by exact Mem.
assert(G:globals entry=globals s)by exact Glob.
assert(AE:Ya entry(strlit "arr")arr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(IE:Ya entry(strlit "i") (n2w i))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(PE:Ya entry(strlit "p")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact P).
assert(OE:Ya entry(strlit "off")off)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(TE:Ya entry(strlit "total")len)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Prev:YuF entry arr i lo hi)by(unfold YuF,descriptor in*;rewrite M;exact Prefix).
pose proof(YaAg _ _ _ _ _ _ _ _ _ Prev Capacity Cap Base Positive End AE IE PE OE TE W)as Next.
destruct(YaAf _ _ _ _ _ _ _ AE IE PE OE TE W)as(_&Off&Index&Globals&Other).
split;[exact Next|];unfold Ya;cbn[set_locals locals globals];repeat split;try congruence.
3: { intros a D1 D2;change(memory u a=memory s a);rewrite Other by assumption;rewrite M;reflexivity. }
all:destruct(FLOOKUP(locals s) (strlit "total"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_NEQ by discriminate];assumption.
Qed.
End Q3M.

Module Qa0a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import QoV.
Lemma YaAm {F} (s:state 64 F)f args(fall:state 64 F->Prop)ret:
(forall u:state 64 F,code u=code s ->fall(set_locals(locals s)u)) ->
checks s(Call(Some(None,None))f args)fall ret.
Proof.
intros H r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact Logic.I].
destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;exact Logic.I].
destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:B;[destruct res|];try(injection E as<- <-;exact Logic.I).
destruct(negb _);[injection E as<- <-;exact Logic.I|injection E as<- <-;apply H;exact(evaluate_code_invariant _ _ _ _ B)].
Qed.
Definition item_slice(start rem:word 64) (v:panSem.v 64) :=exists h n flag,
v=panSem.RStruct[ValWord flag;ValWord(start+h)%w;ValWord n;ValWord(h+n)%w] /\ YPj rem h n/\ (flag=n2w 0 \/0<w2n h).
Lemma YaAn {F} (s:state 64 F)start rem:
code s=Yi ->Ya s(strlit "p")start ->Ya s(strlit "len")rem ->
checks s(Yh guestFn_rlp_item) (fun _=>False) (item_slice start rem).
Proof.
intros C Src Len;unfold Yh;cbn[guestFn_rlp_item body].
Ltac item_descend:=
cbv beta;lazymatch goal with
| |- checks _(Seq _ _)_ _=>apply Ya7z;item_descend
| |- checks _(If _ _ _)_ _=>apply Ya80;[intros ? ? ?|intro];item_descend
| |- checks _(Dec _ _ _ _)_ _=>apply Ya84;intros ? ?;item_descend
| |- checks _(DecCall _ _ _ _ _)_ _=>apply Ya85;intros ? ? ?;item_descend
| |- checks _(Call _ _ _)_ _=>first[apply Ya82;cbn[set_var set_locals code]in*;congruence|apply YaAm;intros ? ?;item_descend]
| |- checks _ panLang.Skip _ _=>apply Ya81;item_descend
| |- checks _(panLang.Return _)_ _=>apply Ya83;intros result Val
end.
item_descend.
all:assert(Nonzero:rem<>n2w 0)by(exact(Ya8O s(Var Local(strlit "len"))rem Len H)).
all:repeat match goal with
|G:eval _(Cmp Lower(Op Sub _) (Var Local _))=Some(ValWord(n2w 0)) |- _=>
let x:=fresh "available" in let y:=fresh "size" in let X:=fresh "Avail" in let Y:=fresh "Size" in let B:=fresh "Bound" in
destruct(YOa _ _ _ G)as(x&y&X&Y&B);clear G
end.
all:unfold Ya in Len,Src.
Ltac item_evals Len Src E:=cbn[eval extra.OPT_MMAP set_var set_locals locals]in E;repeat rewrite FLOOKUP_UPDATE in E;repeat match type of E with context[decide(?x= ?y)]=>destruct(decide(x=y))in E;try congruence end;try rewrite Len in E;try rewrite Src in E;cbn[OPTION_BIND]in E.
all:repeat match goal with G:eval _(Var Local _) =Some(ValWord _) |- _=>item_evals Len Src G end.
all:repeat match goal with G:Some ?v=Some(ValWord ?w) |- _=>is_var v;injection G as ->end.
all:repeat match goal with G:eval _(Op Sub _) =Some(ValWord _) |- _=>item_evals Len Src G end.
all:item_evals Len Src Val.
all:repeat match goal with
|G:_=Some(ValWord ?available) |- _=>is_var available;
first[change(Some(ValWord(rem-n2w 1)%w)=Some(ValWord available))in G;injection G as<-
|match goal with D:w2n ?width<=_|- _=>change(Some(ValWord(rem-n2w 1-width)%w)=Some(ValWord available))in G;injection G as<- end]
end.
all:cbn[OPTION_BIND]in Val.
all:injection Val as<-.
all:unfold item_slice.
all:cbn[OPTION_BIND];repeat rewrite(proj1 WORD_ADD_0).
all:match goal with
| |- exists _ _ _,RStruct[_;ValWord ?ptr;_;_]=_/\ _=>
is_var ptr;exists(n2w 0),(n2w 1),(n2w 0);split;[rewrite(proj1 WORD_ADD_0);reflexivity|split;[apply Ya5V;assumption|left;reflexivity]]
| |- exists _ _ _,RStruct[ValWord ?flag;ValWord(?ptr+ (n2w 1+?width))%w;ValWord ?size;_]=_/\ _=>
exists(n2w 1+width)%w,size,flag;split;[rewrite(WORD_ADD_ASSOC(n2w 1)width size);reflexivity|split;[apply Ya5W;assumption|right;apply(Ya8N rem width);assumption]]
| |- exists _ _ _,RStruct[ValWord ?flag;_;ValWord ?size;_]=_/\ _=>
exists(n2w 1),size,flag;split;[reflexivity|split;[apply Ya5X;assumption|right;reflexivity]]
end.
Qed.

Lemma item_lookup:FLOOKUP Yi(strlit "rlp_item")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YaAo {F} start rem pc ls sh(s u:state 64 F)value:
QQ.mapped s ->
lookup_code Yi(strlit "rlp_item") [ValWord start;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->item_slice start rem value.
Proof.
intros M L E;unfold lookup_code in L;rewrite item_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?t)=_=>set(entry:=t)in*end.
refine(YaAn entry start rem(proj1 M)_ _ _ _ E);
unfold entry;
unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YaAp start rem v ceiling:
item_slice start rem v ->w2n start+w2n rem<=ceiling ->ceiling<dimword 64 ->
exists flag addr size total,
v=RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total] /\
w2n start<=w2n addr/\ w2n addr+w2n size=w2n start+w2n total/\
0<w2n total/\ w2n total<=w2n rem/\ w2n addr+w2n size<=ceiling.
Proof.
intros(h&n&flag& -> & [Pos Fits] &Tag)End Limit.
exists flag,(start+h)%w,n,(h+n)%w;split;[reflexivity|].
unfold word_add;repeat rewrite w2n_n2w;repeat rewrite N.mod_small by lia;lia.
Qed.
End Qa0a.

Module Qa0b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import QoV Qa0a QQ.
Local Opaque Yi.

Lemma YaAq {F} (s:state 64 F)name sh f args p(fall:state 64 F->Prop)ret:
(forall vs q ls rt v z,extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(q,(ls,rt)) ->
evaluate(q,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
checks(set_var name v(set_locals(locals s)z))p
(fun t=>fall(set_locals(res_var(locals t) (name,FLOOKUP(locals s)name))t))ret) ->
checks s(DecCall name sh f args p)fall ret.
Proof.
intros P r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact Logic.I].
destruct(lookup_code _ _ _)as[[q[ls rt]]|]eqn:L;[|injection E as<- <-;exact Logic.I].
destruct(clock s=?0);[injection E as<- <-;exact Logic.I|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as<- <-;exact Logic.I].
destruct(_&&_)%bool;[|injection E as<- <-;exact Logic.I].
destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
specialize(P _ _ _ _ _ _ eq_refl L B _ _ U);destruct o;exact P.
Qed.

Definition YaAr(start rem:word 64) (v:panSem.v 64) :=
exists h n flag,v=RStruct[ValWord flag;ValWord(start+h)%w;ValWord n;ValWord rem] /\
YPj rem h n/\ (h+n)%w=rem/\ (flag=n2w 0 \/0<w2n h).

Lemma YaAs {F} (s:state 64 F)start rem:
mapped s ->Ya s(strlit "p")start ->Ya s(strlit "len")rem ->
checks s(Yh guestFn_rlp_decode_fully) (fun _=>False) (YaAr start rem).
Proof.
intros M P L. unfold Yh;cbn[guestFn_rlp_decode_fully body].
apply YaAq;intros vs pc ls rt v z A K B.
cbn[extra.OPT_MMAP]in A;change(eval s(Var Local(strlit "p"))=Some(ValWord start))in P;
change(eval s(Var Local(strlit "len"))=Some(ValWord rem))in L.
rewrite P,L in A;injection A as<-.
rewrite(proj1 M)in K.
destruct(YaAo start rem pc ls rt(dec_clock s)z v M K B)as(h&n&flag& -> &Fits&Tag).
apply Ya7z,Ya80.
- intros;apply Ya82;exact(eq_trans(evaluate_code_invariant _ _ _ _ B) (proj1 M)).
- intro G;apply Ya81,Ya83;intros result R.
cbn[eval set_var set_locals locals]in R,G;repeat rewrite FLOOKUP_UPDATE in R,G.
cbn[OPTION_BIND]in R,G;injection R as<-.
unfold Ya in*;cbn[eval]in L;repeat match type of G with context[decide(?x= ?y)]=>destruct(decide(x=y))in G;try congruence end;try rewrite L in G.
cbn[OPTION_BIND word_cmp]in G.
rewrite FLOOKUP_UPDATE in G;destruct(decide(strlit "it"=strlit "len"));[discriminate|].
rewrite L in G;change(Some(ValWord(if negb(bool_decide((h+n)%w=rem))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide((h+n)%w=rem))eqn:D;[|discriminate].
apply bool_decide_spec in D;exists h,n,flag;rewrite D;auto.
Qed.
Lemma full_lookup:FLOOKUP Yi(strlit "rlp_decode_fully")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_decode_fully,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YaAt {F} start rem pc ls sh(s u:state 64 F)value:
QQ.mapped s ->
lookup_code Yi(strlit "rlp_decode_fully") [ValWord start;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->YaAr start rem value.
Proof.
intros M L E;unfold lookup_code in L;rewrite full_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?t)=_=>set(entry:=t)in*end.
refine(YaAs entry start rem M _ _ _ _ E);
unfold entry;
unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YaAu start rem v:
YaAr start rem v ->w2n start+w2n rem<dimword 64 ->
exists flag addr size,
v=RStruct[ValWord flag;ValWord addr;ValWord size;ValWord rem] /\
w2n start<=w2n addr/\ w2n addr+w2n size=w2n start+w2n rem.
Proof.
intros(h&n&flag& -> & [Pos Fits] &Eq&Tag)End.
assert(Exact:w2n h+w2n n=w2n rem).
{ rewrite<-Eq;unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity. }
exists flag,(start+h)%w,n;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
End Qa0b.

Module Qa0c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import QoV Q3M Qa0b Qa0a.


Definition YaAv(b:word 64) :option(word 64) :=
if word_cmp Lower b(n2w 128)then Some(n2w 1)
else if word_cmp NotLower(n2w 183)b then Some(n2w 1+(b-n2w 128))%w
else if word_cmp NotLower(n2w 191)b then None
else if word_cmp NotLower(n2w 247)b then Some(n2w 1+(b-n2w 192))%w
else None.

Ltac walk_short:=
cbv beta;lazymatch goal with
| |- checks _(Seq _ _)_ _=>apply Ya7z;walk_short
| |- checks _(If _ _ _)_ _=>apply Ya80;[intros ? ? ?|intro];walk_short
| |- checks _(Dec _ _ _ _)_ _=>apply Ya84;intros ? ?;walk_short
| |- checks _(DecCall _ _ _ _ _)_ _=>apply Ya85;intros ? ? ?;walk_short
| |- checks _(Call _ _ _)_ _=>apply Ya82;cbn[set_var set_locals code]in*;congruence
| |- checks _ panLang.Skip _ _=>apply Ya81;walk_short
| |- checks _(panLang.Return _)_ _=>apply Ya83;intros result Val
end.
Ltac short_guards B:=
repeat match goal with
|G:eval _(LoadByte(Var Local(strlit "p")))=Some ?v|- _=>is_var v;rewrite B in G;injection G as<-
end;
repeat match goal with
|G:eval _(Cmp _(Var Local(strlit "b")) (Const _))=_|- _=>cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;cbn[OPTION_BIND ValWord]in G;destruct(decide(strlit "b"=strlit "b"))in G;[|contradiction];cbn[ValWord]in G
|G:eval _(Cmp _(Const _) (Var Local(strlit "b"))) =_|- _=>cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;cbn[OPTION_BIND ValWord]in G;destruct(decide(strlit "b"=strlit "b"))in G;[|contradiction];cbn[ValWord]in G
end.
Ltac classify_short S:=
unfold YaAv in S;
repeat match type of S with context[if ?c then _ else _]=>destruct c eqn:? in*;cbn[OPTION_BIND]in*;try discriminate S end;
try congruence.
Lemma YaAw {F} (s:state 64 F)b len:
eval s(LoadByte(Var Local(strlit "p")))=Some(ValWord b) ->YaAv b=Some len ->
checks s(Yh guestFn_rlp_item_total_unchecked) (fun _=>False) (fun v=>v=ValWord len).
Proof.
intros B S;unfold Yh;cbn[guestFn_rlp_item_total_unchecked body];walk_short.
all:short_guards B.
all:classify_short S.
all:injection S as<-;cbn[eval extra.OPT_MMAP set_var set_locals locals]in Val;try rewrite FLOOKUP_UPDATE in Val;try(destruct(decide(strlit "b"=strlit "b"))in Val;[|contradiction]);cbn[OPTION_BIND ValWord]in Val;try congruence.
all:repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first[discriminate G|is_var y;injection G as<-;try contradiction|clear G]end.
all:try(injection Val as<-;do 2 f_equal;stack_removeProof.wring).
all:match goal with|- ?res=ValWord(n2w 1+(?byte-n2w ?k))%w=>
change(Some(ValWord((n2w 1+(byte+n2w 0))-n2w k)%w)=Some res)in Val;
injection Val as<-;f_equal;stack_removeProof.wring end.
Qed.

Definition YaAx len(v:panSem.v 64) :=exists h n tag,
v=Ya8F h n tag/\ (h+n)%w=len.
Lemma YaAy {F} (s:state 64 F)b len:
code s=Yi ->eval s(LoadByte(Var Local(strlit "p")))=Some(ValWord b) ->
YaAv b=Some len ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (YaAx len).
Proof.
intros C B S;unfold Yh;cbn[guestFn_rlp_item_header body];walk_short.
all:short_guards B;classify_short S.
all:repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first[discriminate G|is_var y;injection G as<-;try contradiction|clear G]end.
all:injection S as<-.
all:repeat match goal with G:eval _(Op Sub[Var Local(strlit "b");Const(n2w ?k)])=Some ?v|- _=>
cbn[eval extra.OPT_MMAP set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;
destruct(decide(strlit "b"=strlit "b"))in G;[|contradiction];
change(Some(ValWord(b-n2w k)%w)=Some v)in G;injection G as<- end.
all:cbn[eval extra.OPT_MMAP set_var set_locals locals]in Val;repeat rewrite FLOOKUP_UPDATE in Val;
repeat match type of Val with context[decide(?x= ?y)]=>destruct(decide(x=y))in Val;try congruence end;
injection Val as<-;do 3 eexists;split;reflexivity.
Qed.

Definition prefix_byte {F} (s:state 64 F)addr(b:word 64) :=
exists byte,mem_load_byte(memory s) (memaddrs s) (be s)addr=Some byte/\ b=w2w byte.
Lemma YaAz {F} (s:state 64 F)addr b:Ya s(strlit "p")addr ->
prefix_byte s addr b ->eval s(LoadByte(Var Local(strlit "p")))=Some(ValWord b).
Proof. intros P(x&H& ->);cbn[eval];rewrite P;cbn[ValWord];rewrite H;reflexivity. Qed.
Local Opaque Yi.
Theorem YaB0 {F} (s:state 64 F)addr b len:
prefix_byte s addr b ->YaAv b=Some len ->YaAk s addr len.
Proof.
intros Byte Short pc ls rt v z L E;unfold lookup_code in L;rewrite YaAi in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
refine(YaAw entry b len(YaAz entry addr b _ Byte)Short _ _ E).
change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord addr)) (strlit "p")=Some(ValWord addr));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YaB1 {F} (s z:state 64 F)addr rem b len pc ls rt v:
code s=Yi ->prefix_byte s addr b ->YaAv b=Some len ->
lookup_code Yi(strlit "rlp_item_header") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) ->YaAx len v.
Proof.
intros C Byte Short L E;unfold lookup_code in L;rewrite header_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
refine(YaAy entry b len C(YaAz entry addr b _ Byte)Short _ _ E).
change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord addr));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Local Abbreviation h:= (strlit "h").
Theorem YaB2 {F} (s u:state 64 F)addr rem b len pc ls sh value:
code s=Yi ->prefix_byte s addr b ->YaAv b=Some len ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->value=ValWord len.
Proof.
intros C Byte Short L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
set(entry:=set_locals _ s)in E.
assert(args:extra.OPT_MMAP(eval entry) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn[eval extra.OPT_MMAP]. unfold entry;cbn[set_locals locals].
change(extra.OPT_MMAP(eval(set_locals(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem))s)) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn[eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(DecCall h(Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local(strlit "p");Var Local(strlit "len")]Ya8J,entry)=(Some(panSem.Return value),u))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite args in E.
change(code entry)with(code s)in E;rewrite C in E.
destruct(lookup_code _ _ _)as[[q[lc rt]]|]eqn:L;[|discriminate].
destruct(clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,set_locals lc(dec_clock entry)))as[[res|]z]eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context[panSem.Return ?v] =>
destruct(YaB1(dec_clock entry)z addr rem b len q lc rt v C Byte Short L run)as(hsize&payload&flag& -> &price)end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(Ya8J,?t)]=>set(st:=t)in*;destruct(evaluate(Ya8J,st))as[r tail_end]eqn:tail end.
injection E as ->_. assert(H:FLOOKUP(locals st)h=Some(Ya8F hsize payload flag)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite<-price;exact(Ya8K _ _ _ _ _ _ H tail).
Qed.

Theorem YaB3 {F} (s finished replay:state 64 F)addr rem b len pc ls rt value:
QQ.mapped s ->prefix_byte s addr b ->prefix_byte replay addr b ->
YaAv b=Some len ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),finished) ->
value=ValWord len/\ YaAk replay addr len/\ 0<w2n len/\ w2n len<=w2n rem.
Proof.
intros M Byte Again Short L E.
pose proof(YaB2 s finished addr rem b len pc ls rt value(proj1 M)Byte Short L E)as V.
destruct(Ya8L Ya8R(ValWord addr)rem pc ls rt s finished value M L E)as(n&N&Bounds).
rewrite V in N;injection N as<-;split;[exact V|split;[apply(YaB0 replay addr b len Again Short)|exact Bounds]].
Qed.
End Qa0c.

Module Qa0d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import QoV Q3M Qa0b Qa0a.



Import Qa0c QbL Qdl QaP QcD.
Definition length_loop:=match Yh guestFn_rlp_read_length with
|Seq _(Dec _ _ _(Dec _ _ _(Seq(While g body)_)))=>(g,body)
|_=>(Const(n2w 0),panLang.Skip)end.
Definition YaB4(acc byte:word 64) :=word_or(word_lsl acc 8)byte.
Definition YaB5:=strlit "v".
Definition YB0:=strlit "i".
Definition YaB6(sindex:word 64) := (sindex+n2w 1)%w.
Fixpoint length_bytes {F} (s:state 64 F)p i bs:=
match bs with nil=>True|b::rest=>prefix_byte s(p+i)%w b/\ length_bytes s p(YaB6 i)rest end.
Lemma YaB7 {F} (s t:state 64 F)p i bs:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
length_bytes s p i bs ->length_bytes t p i bs.
Proof.
intros M D B;revert i;induction bs as[|b bs IH];intros i;cbn[length_bytes];auto.
intros[(byte&Byte& ->)Rest];split;[exists byte;rewrite M,D,B;auto|apply IH,Rest].
Qed.
Definition YaB8(i acc byte:word 64) {F} (s:state 64 F) :=
set_var YB0(ValWord(YaB6 i)) (set_var YaB5(ValWord(YaB4 acc byte))s).
Lemma length_step {F} (s t:state 64 F)p i acc byte r:
Ya s(strlit "p")p ->Ya s YB0 i ->Ya s YaB5 acc ->
prefix_byte s(p+i)%w byte ->
evaluate(snd length_loop,s)=(r,t) ->
(r=None/\ t=YaB8 i acc byte s) \/r=Some Error.
Proof.
intros P I V(raw&Byte& ->)E.
change(evaluate(Seq(Assign Local YaB5(Op Or[panLang.Shift ast.Lsl(Var Local YaB5) (Const(n2w 8));
LoadByte(Op Add[Var Local(strlit "p");Var Local YB0])])) (Assign Local YB0(QU.increment YB0(n2w 1))),s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(A:eval s(LoadByte(Op Add[Var Local(strlit "p");Var Local YB0]))=Some(ValWord(w2w raw))).
{ change(match eval s(Op Add[Var Local(strlit "p");Var Local YB0])with Some(panSem.Val(Word w))=>match mem_load_byte(memory s) (memaddrs s) (be s)w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=Some(ValWord(w2w raw)));rewrite(Ya7q _ _ _ _ _ P I);cbn[ValWord];rewrite Byte;reflexivity. }
assert(W:eval s(Op Or[panLang.Shift ast.Lsl(Var Local YaB5) (Const(n2w 8));
LoadByte(Op Add[Var Local(strlit "p");Var Local YB0])])=Some(ValWord(YaB4 acc(w2w raw)))).
{ assert(Shift:eval s(panLang.Shift ast.Lsl(Var Local YaB5) (Const(n2w 8)))=Some(ValWord(word_lsl acc 8))).
{ cbn[eval];rewrite V;reflexivity. }
remember(panLang.Shift ast.Lsl(Var Local YaB5) (Const(n2w 8)))as sh.
remember(LoadByte(Op Add[Var Local(strlit "p");Var Local YB0]))as ld.
cbn[eval extra.OPT_MMAP];rewrite Shift,A.
change(Some(ValWord(word_or(word_lsl acc 8) (word_or(w2w raw) (n2w 0))))=Some(ValWord(YaB4 acc(w2w raw)))).
rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _)))));reflexivity. }
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E;rewrite W in E.
destruct(is_valid_value _ _ _ _);[|injection E as<- <-;right;reflexivity].
set(u:=set_var YaB5(ValWord(YaB4 acc(w2w raw)))s).
assert(Iu:Ya u YB0 i)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
change(eval _(QU.increment YB0(n2w 1)))with(eval u(QU.increment YB0(n2w 1)))in E.
rewrite(QU.Ybd _ _ _ _ Iu)in E.
destruct(is_valid_value _ _ _ _);injection E as<- <-;[left;auto|right;reflexivity].
Qed.

Lemma YaB9 {F} bs(s:state 64 F)p i acc limit:
Ya s(strlit "p")p ->Ya s YB0 i ->Ya s YaB5 acc ->Ya s(strlit "n")limit ->
w2n i+N.of_nat(List.length bs)=w2n limit ->
length_bytes s p i bs ->
checks s(While(fst length_loop) (snd length_loop))
(fun t=>Ya t YaB5(fold_left YaB4 bs acc)) (fun _=>False).
Proof.
revert s i acc;induction bs as[|b rest IH];intros s i acc P I V L Bound Bytes r t E;
change(fst length_loop)with(Cmp Lower(Var Local YB0) (Var Local(strlit "n")):exp 64)in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(Cmp Lower(Var Local YB0) (Var Local(strlit "n")))=Some(ValWord(if w2n i<? w2n limit then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity);
rewrite G in E.
- assert(D:(w2n i<? w2n limit)=false)by(apply N.ltb_ge;cbn in Bound;lia).
rewrite D in E;change((None,s)=(r,t))in E;injection E as<- <-;exact V.
- change(w2n i+N.of_nat(Datatypes.S(List.length rest))=w2n limit)in Bound.
rewrite Nat2N.inj_succ in Bound.
assert(D:(w2n i<? w2n limit)=true)by(apply N.ltb_lt;lia).
rewrite D in E;cbn[ValWord]in E.
destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(snd length_loop,dec_clock s))as[out u]eqn:Step.
destruct Bytes as[Byte Rest].
destruct(length_step(dec_clock s)u p i acc b out P I V Byte Step)as[[-> ->]| ->];[|injection E as<- <-;exact Logic.I].
eapply(IH _(YaB6 i) (YaB4 acc b));[| | | | | |exact E].
+unfold Ya;cbn[YaB8 set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact P.
+unfold Ya;cbn[YaB8 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold Ya;cbn[YaB8 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+unfold Ya;cbn[YaB8 set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact L.
+unfold YaB6,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
rewrite N.mod_small by(pose proof(w2n_lt limit);lia);lia.
+eapply(YaB7 s);[reflexivity|reflexivity|reflexivity|exact Rest].
Qed.

Lemma YaBA {F} (s:state 64 F)p width bs:
code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "n")width ->
N.of_nat(List.length bs)=w2n width ->length_bytes s p(n2w 0)bs ->
checks s(Yh guestFn_rlp_read_length) (fun _=>False)
(fun v=>v=ValWord(fold_left YaB4 bs(n2w 0))).
Proof.
intros C P Narg Width Bytes;unfold Yh;cbn[guestFn_rlp_read_length body].
apply Ya7z,Ya80;[intros;apply Ya82,C|intro;apply Ya81].
apply Ya84;intros acc[= <-];apply Ya84;intros i[= <-];apply Ya7z.
set(entry:=set_var _ _(set_var _ _ s)).
pose proof(YaB9 bs entry p(n2w 0) (n2w 0)width)as Loop.
assert(W:Ya entry(strlit "p")p/\ Ya entry YB0(n2w 0) /\
Ya entry YaB5(n2w 0) /\ Ya entry(strlit "n")width).
{ unfold entry,Ya,YB0,YaB5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct W as(Pe&Ie&Ve&Ne).
specialize(Loop Pe Ie Ve Ne Width(YaB7 s entry _ _ _ eq_refl eq_refl eq_refl Bytes)).
intros r t E;specialize(Loop _ _ E);destruct r as[res|];[destruct res;try exact Logic.I;contradiction|].
apply Ya83;intros v R;change(FLOOKUP(locals t)YaB5=Some v)in R;rewrite Loop in R;injection R as<-;reflexivity.
Qed.

Local Opaque Yi.
Theorem YaBB {F} (s t:state 64 F)p width bs pc ls sh v:
code s=Yi ->N.of_nat(List.length bs)=w2n width ->length_bytes s p(n2w 0)bs ->
lookup_code Yi(strlit "rlp_read_length") [ValWord p;ValWord width]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->v=ValWord(fold_left YaB4 bs(n2w 0)).
Proof.
intros C Width Bytes L E;unfold lookup_code in L;rewrite Ya8n in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
refine(YaBA entry p width bs C _ _ Width(YaB7 s entry _ _ _ eq_refl eq_refl eq_refl Bytes)_ _ E).
- change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "n")=Some(ValWord width));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa0d.

Module Qa0e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import QoV Q3M Qa0b Qa0a.


Import Qa0c Qa0d.
Definition YaBC(b:word 64) :=
if word_cmp Lower b(n2w 128)then None
else if word_cmp NotLower(n2w 183)b then None
else if word_cmp NotLower(n2w 191)b then Some(b-n2w 183)%w
else if word_cmp NotLower(n2w 247)b then None
else Some(b-n2w 247)%w.
Definition YaBD width bs:= ((n2w 1+width)+fold_left YaB4 bs(n2w 0))%w.
Ltac walk_long:=
cbv beta;lazymatch goal with
| |- checks _(Seq _ _)_ _=>apply Ya7z;walk_long
| |- checks _(If _ _ _)_ _=>apply Ya80;[intros ? ? ?|intro];walk_long
| |- checks _(Dec _ _ _ _)_ _=>apply Ya84;intros ? ?;walk_long
| |- checks _(DecCall _ _ _ _ _)_ _=>apply YaAq;intros vs pc ls rt vread z Args Look Run;pose proof(evaluate_code_invariant _ _ _ _ Run)as Code;walk_long
| |- checks _(Call _ _ _)_ _=>apply Ya82;cbn[set_var set_locals dec_clock set_clock code]in*;congruence
| |- checks _ panLang.Skip _ _=>apply Ya81;walk_long
| |- checks _(panLang.Return _)_ _=>apply Ya83;intros result Val
end.
Ltac long_branch B Width:=
short_guards B;unfold YaBC in Width;
repeat match type of Width with context[if ?c then _ else _]=>destruct c eqn:? in*;cbn[OPTION_BIND]in*;try discriminate Width end;
repeat match goal with G:Some(ValWord ?x)=Some(ValWord ?y) |- _=>first[discriminate G|is_var y;injection G as<-;try contradiction|clear G]end;
injection Width as<-.
Ltac simplify_width byte:=
repeat match goal with G:eval _(Op Sub[Var Local(strlit "b");Const(n2w ?k)])=Some ?v|- _=>
cbn[eval extra.OPT_MMAP set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;
destruct(decide(strlit "b"=strlit "b"))in G;[|contradiction];
change(Some(ValWord(byte-n2w k)%w)=Some v)in G;injection G as<- end.
Ltac simplify_locals H:=
cbn[eval extra.OPT_MMAP set_var set_locals locals]in H;repeat rewrite FLOOKUP_UPDATE in H;
repeat match type of H with context[decide(?x= ?y)]=>destruct(decide(x=y))in H;try congruence end.

Ltac read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look:=
long_branch B Width;simplify_width b;simplify_locals Args;rewrite P in Args;
match type of Size with _=w2n ?w=>
change(Some[ValWord(p+(n2w 1+n2w 0))%w;ValWord w]=Some vs)in Args;
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-;
match type of Run with evaluate(_,set_locals _ ?entry)=_=>
pose proof(YaBB entry z(p+n2w 1)%w w bs pc ls rt vread C Size
(YaB7 s entry _ _ _ eq_refl eq_refl eq_refl Bytes)ltac:(rewrite<-C;exact Look)Run)as V end end.

Lemma YaBE {F} (s:state 64 F)p b width bs:
code s=Yi ->Ya s(strlit "p")p ->prefix_byte s p b ->YaBC b=Some width ->
N.of_nat(List.length bs)=w2n width ->length_bytes s(p+n2w 1)%w(n2w 0)bs ->
checks s(Yh guestFn_rlp_item_total_unchecked) (fun _=>False) (fun v=>v=ValWord(YaBD width bs)).
Proof.
intros C P Prefix Width Size Bytes;pose proof(YaAz _ _ _ P Prefix)as B.
unfold Yh;cbn[guestFn_rlp_item_total_unchecked body];walk_long.
all:read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look.
all:subst vread;simplify_locals Val;injection Val as<-;unfold YaBD;f_equal;stack_removeProof.wring.
Qed.
Lemma YaBF {F} (s:state 64 F)p b width bs:
code s=Yi ->Ya s(strlit "p")p ->prefix_byte s p b ->YaBC b=Some width ->
N.of_nat(List.length bs)=w2n width ->length_bytes s(p+n2w 1)%w(n2w 0)bs ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (YaAx(YaBD width bs)).
Proof.
intros C P Prefix Width Size Bytes;pose proof(YaAz _ _ _ P Prefix)as B.
unfold Yh;cbn[guestFn_rlp_item_header body];walk_long.
all:read_long_call B Width b Args P Size p vs Run z bs pc ls rt vread C s Bytes Look.
all:subst vread;simplify_locals Val;injection Val as<-;do 3 eexists;split;[reflexivity|unfold YaBD;stack_removeProof.wring].
Qed.

Local Opaque Yi.
Theorem YaBG {F} (s:state 64 F)addr b width bs:
code s=Yi ->prefix_byte s addr b ->YaBC b=Some width ->
N.of_nat(List.length bs)=w2n width ->length_bytes s(addr+n2w 1)%w(n2w 0)bs ->
YaAk s addr(YaBD width bs).
Proof.
intros C Byte Width Size Bytes pc ls rt v z L E;unfold lookup_code in L;rewrite YaAi in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
refine(YaBE entry addr b width bs C _ Byte Width Size(YaB7 s entry _ _ _ eq_refl eq_refl eq_refl Bytes)_ _ E).
change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord addr)) (strlit "p")=Some(ValWord addr));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem YaBH {F} (s z:state 64 F)addr rem b width bs pc ls rt v:
code s=Yi ->prefix_byte s addr b ->YaBC b=Some width ->
N.of_nat(List.length bs)=w2n width ->length_bytes s(addr+n2w 1)%w(n2w 0)bs ->
lookup_code Yi(strlit "rlp_item_header") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) ->YaAx(YaBD width bs)v.
Proof.
intros C Byte Width Size Bytes L E;unfold lookup_code in L;rewrite header_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
refine(YaBF entry addr b width bs C _ Byte Width Size(YaB7 s entry _ _ _ eq_refl eq_refl eq_refl Bytes)_ _ E).
change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord addr));repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Abbreviation h:= (strlit "h").
Theorem YaBI {F} (s u:state 64 F)addr rem b width bs pc ls sh value:
code s=Yi ->prefix_byte s addr b ->YaBC b=Some width ->N.of_nat(List.length bs)=w2n width ->length_bytes s(addr+n2w 1)%w(n2w 0)bs ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->value=ValWord(YaBD width bs).
Proof.
intros C Byte Width Size Bytes L E. unfold lookup_code in L;rewrite total_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
set(entry:=set_locals _ s)in E.
assert(args:extra.OPT_MMAP(eval entry) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn[eval extra.OPT_MMAP]. unfold entry;cbn[set_locals locals].
change(extra.OPT_MMAP(eval(set_locals(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem))s)) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn[eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(DecCall h(Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local(strlit "p");Var Local(strlit "len")]Ya8J,entry)=(Some(panSem.Return value),u))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite args in E.
change(code entry)with(code s)in E;rewrite C in E.
destruct(lookup_code _ _ _)as[[q[lc rt]]|]eqn:L;[|discriminate].
destruct(clock entry=?0);[discriminate|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,set_locals lc(dec_clock entry)))as[[res|]z]eqn:run;[destruct res|discriminate];[discriminate|discriminate|discriminate|discriminate| |discriminate|discriminate].
match type of run with context[panSem.Return ?v] =>
destruct(YaBH(dec_clock entry)z addr rem b width bs q lc rt v C Byte Width Size(YaB7 s(dec_clock entry)_ _ _ eq_refl eq_refl eq_refl Bytes)L run)as(hsize&payload&flag& -> &price)end.
destruct(_&&_)%bool;[|discriminate].
match type of E with context[evaluate(Ya8J,?t)]=>set(st:=t)in*;destruct(evaluate(Ya8J,st))as[r tail_end]eqn:tail end.
injection E as ->_. assert(H:FLOOKUP(locals st)h=Some(Ya8F hsize payload flag)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite<-price;exact(Ya8K _ _ _ _ _ _ H tail).
Qed.


Inductive item_encoding:=ShortItem(byte:word 64) |LongItem(byte width:word 64) (length_octets:list(word 64)).
Definition YaBJ {F} (s:state 64 F)addr e len:=
match e with
|ShortItem b=>prefix_byte s addr b/\ YaAv b=Some len
|LongItem b w bs=>prefix_byte s addr b/\ YaBC b=Some w/\
N.of_nat(List.length bs)=w2n w/\ length_bytes s(addr+n2w 1)%w(n2w 0)bs/\ len=YaBD w bs
end.
Theorem YaBK {F} (s finished replay:state 64 F)addr rem e len pc ls rt value:
QQ.mapped s ->code replay=Yi ->
YaBJ s addr e len ->YaBJ replay addr e len ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),finished) ->
value=ValWord len/\ YaAk replay addr len/\ 0<w2n len/\ w2n len<=w2n rem.
Proof.
intros M C;destruct e as[b|b w bs].
- intros[Byte Short] [Again _];apply(YaB3 s finished replay addr rem b len pc ls rt value M Byte Again Short).
- intros(Byte&Width&Size&Bytes& ->) (Again&_&_&More&_)L E.
pose proof(YaBI s finished addr rem b w bs pc ls rt value(proj1 M)Byte Width Size Bytes L E)as V.
destruct(Ya8L Ya8R(ValWord addr)rem pc ls rt s finished value M L E)as(n&N&Bounds).
rewrite V in N;injection N as<-;split;[exact V|split;[apply(YaBG replay addr b w bs C Again Width Size More)|exact Bounds]].
Qed.
End Qa0e.

Module QU5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import QoV Q3M Qa0b Qa0a.


Import Qa0c Qa0d.
Import alignment.
Import Qa0e Qwl.
Definition YOT {F} (s t:state 64 F)hi:=
memaddrs t=memaddrs s/\ be t=be s/\ forall a,w2n a<hi ->memory t a=memory s a.
Definition YaBL(e:item_encoding) :=
match e with ShortItem _=>1|LongItem _ _ bytes=>1+N.of_nat(List.length bytes)end.
Lemma YaBM {F} (s t:state 64 F)hi addr b:
YOT s t hi ->w2n addr<hi ->prefix_byte s addr b ->prefix_byte t addr b.
Proof.
intros(D&B&M)Inside(raw&Byte& ->);exists raw;split;[|reflexivity].
unfold mem_load_byte in*;rewrite M,D,B;[exact Byte|].
unfold byte_align;rewrite w2n_align;change((w2n addr/8)*8<hi);lia.
Qed.
Lemma YaBN {F} (s t:state 64 F)hi p i bs:
YOT s t hi ->hi<dimword 64 ->
w2n p+w2n i+N.of_nat(List.length bs)<=hi ->
length_bytes s p i bs ->length_bytes t p i bs.
Proof.
intros Keep Cap;revert i;induction bs as[|b bs IH];intros i Bound Bytes;[exact Logic.I|].
change(w2n p+w2n i+N.of_nat(Datatypes.S(List.length bs))<=hi)in Bound.
rewrite Nat2N.inj_succ in Bound;destruct Bytes as[Byte Rest];split.
- apply(YaBM s t hi _ _ Keep);[unfold word_add;rewrite w2n_n2w,N.mod_small by lia;lia|exact Byte].
- apply IH;[|exact Rest];unfold YaB6,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small by lia;lia.
Qed.
Lemma YaBO {F} (s t:state 64 F)hi addr e len:
YOT s t hi ->hi<dimword 64 ->w2n addr+YaBL e<=hi ->
YaBJ s addr e len ->YaBJ t addr e len.
Proof.
intros Keep Cap;destruct e;cbn[YaBL YaBJ];intros Bound.
- intros[Byte S];split;[eapply YaBM;[exact Keep|lia|exact Byte]|exact S].
- intros(Byte&W&Size&Bytes&Eq);split;[eapply YaBM;[exact Keep|lia|exact Byte]|].
repeat split;try assumption;eapply(YaBN s t hi);try assumption.
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;change(w2n(n2w 0:word 64))with 0;rewrite N.mod_small by lia;lia.
Qed.
End QU5.

Module Qa0f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import QoV Q3M Qa0b Qa0a.



Import Qa0c QbL Qdl QaP QcD Qa0d.
Fixpoint collect_length {F} (s:state 64 F)p i(n:nat) :option(list(word 64)) :=
match n with O=>Some[] |Datatypes.S k=>
match mem_load_byte(memory s) (memaddrs s) (be s) (p+i)%w,collect_length s p(YaB6 i)k with
|Some b,Some bs=>Some(w2w b::bs)|_,_=>None end end.
Lemma YaBP {F} (s:state 64 F)p i n bs:
collect_length s p i n=Some bs ->length_bytes s p i bs/\ List.length bs=n.
Proof.
revert i bs;induction n as[|k IH];intros i bs;cbn[collect_length].
- intros[= <-];split;[exact Logic.I|reflexivity].
- destruct(mem_load_byte _ _ _ _)as[b|]eqn:B;[|discriminate].
destruct(collect_length _ _ _ _)as[xs|]eqn:Rest;[|discriminate].
intros[= <-];destruct(IH _ _ Rest)as(R&Size).
split;[split;[exists b;auto|exact R]|cbn;congruence].
Qed.
Lemma YaBQ {F} (s t:state 64 F)p i n:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
collect_length t p i n=collect_length s p i n.
Proof.
intros M D B;revert i;induction n as[|k IH];intros i;cbn[collect_length];[reflexivity|rewrite M,D,B,IH;reflexivity].
Qed.
Lemma YaBR {F} (s:state 64 F)p i acc:
Ya s(strlit "p")p ->Ya s YB0 i ->Ya s YaB5 acc ->
mem_load_byte(memory s) (memaddrs s) (be s) (p+i)%w=None ->
fst(evaluate(snd length_loop,s))=Some Error.
Proof.
intros P I V Missing.
change(snd length_loop)with(Seq(Assign Local YaB5(Op Or[panLang.Shift ast.Lsl(Var Local YaB5) (Const(n2w 8));LoadByte(Op Add[Var Local(strlit "p");Var Local YB0])])) (Assign Local YB0(QU.increment YB0(n2w 1)))).
assert(A:eval s(LoadByte(Op Add[Var Local(strlit "p");Var Local YB0]))=None).
{ change(match eval s(Op Add[Var Local(strlit "p");Var Local YB0])with Some(panSem.Val(Word w))=>match mem_load_byte(memory s) (memaddrs s) (be s)w with Some x=>Some(ValWord(w2w x:word 64))|_=>None end|_=>None end=None);rewrite(Ya7q _ _ _ _ _ P I);cbn[ValWord];rewrite Missing;reflexivity. }
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _));cbn[evaluate_body].
remember(LoadByte(Op Add[Var Local(strlit "p");Var Local YB0]))as ld.
cbn[eval extra.OPT_MMAP];rewrite A,V;reflexivity.
Qed.

Lemma YaBS {F} k(s:state 64 F)p i acc limit:
Ya s(strlit "p")p ->Ya s YB0 i ->Ya s YaB5 acc ->Ya s(strlit "n")limit ->
w2n i+N.of_nat k=w2n limit ->collect_length s p i k=None ->
checks s(While(fst length_loop) (snd length_loop)) (fun _=>False) (fun _=>False).
Proof.
revert s i acc;induction k as[|k IH];intros s i acc P I V L Bound Missing;[discriminate Missing|].
intros r t E;rewrite Nat2N.inj_succ in Bound.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s(fst length_loop)=Some(ValWord(n2w 1))).
{ change(fst length_loop)with(Cmp Lower(Var Local YB0) (Var Local(strlit "n")):exp 64).
cbn[eval];rewrite I,L;cbn[ValWord word_cmp];rewrite word_lo_w2n.
destruct(N.ltb_spec(w2n i) (w2n limit));[reflexivity|lia]. }
rewrite G in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(snd length_loop,dec_clock s))as[out u]eqn:Step.
cbn[collect_length]in Missing.
destruct(mem_load_byte _ _ _ _)as[b|]eqn:B.
- assert(Byte:prefix_byte(dec_clock s) (p+i)%w(w2w b))by(exists b;auto).
destruct(length_step(dec_clock s)_ p i acc _ _ P I V Byte Step)as[[-> ->]| ->];[|injection E as<- <-;exact Logic.I].
destruct(collect_length s p(YaB6 i)k)eqn:Tail;[discriminate|].
eapply(IH _(YaB6 i) (YaB4 acc(w2w b)));[| | | | | |exact E].
+unfold Ya;cbn[YaB8 set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact P.
+unfold Ya;cbn[YaB8 set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold Ya;cbn[YaB8 set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+unfold Ya;cbn[YaB8 set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;exact L.
+unfold YaB6,word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
rewrite N.mod_small by(pose proof(w2n_lt limit);lia);lia.
+match goal with|- collect_length ?u _ _ _=_=>rewrite(YaBQ s u p(YaB6 i)k eq_refl eq_refl eq_refl);exact Tail end.
- pose proof(YaBR(dec_clock s)p i acc P I V B)as Err.
rewrite Step in Err;cbn in Err;subst out;injection E as<- <-;exact Logic.I.
Qed.
Lemma YaBT {F} (s:state 64 F)p width k:
code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "n")width ->
N.of_nat k=w2n width ->collect_length s p(n2w 0)k=None ->
checks s(Yh guestFn_rlp_read_length) (fun _=>False)
(fun _=>False).
Proof.
intros C P Narg Width Bytes;unfold Yh;cbn[guestFn_rlp_read_length body].
apply Ya7z,Ya80;[intros;apply Ya82,C|intro;apply Ya81].
apply Ya84;intros acc[= <-];apply Ya84;intros i[= <-];apply Ya7z.
set(entry:=set_var _ _(set_var _ _ s)).
pose proof(YaBS k entry p(n2w 0) (n2w 0)width)as Loop.
assert(W:Ya entry(strlit "p")p/\ Ya entry YB0(n2w 0) /\
Ya entry YaB5(n2w 0) /\ Ya entry(strlit "n")width).
{ unfold entry,Ya,YB0,YaB5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct W as(Pe&Ie&Ve&Ne).
specialize(Loop Pe Ie Ve Ne Width ltac:(rewrite(YaBQ s entry _ _ _ eq_refl eq_refl eq_refl);exact Bytes)).
intros r t E;specialize(Loop _ _ E);destruct r as[res|];[destruct res|];try exact Logic.I;contradiction.
Qed.


Local Opaque Yi.
Theorem YaBU {F} (s t:state 64 F)p width pc ls sh v:
code s=Yi ->
lookup_code Yi(strlit "rlp_read_length") [ValWord p;ValWord width]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
exists bs,N.of_nat(List.length bs)=w2n width/\ length_bytes s p(n2w 0)bs/\ v=ValWord(fold_left YaB4 bs(n2w 0)).
Proof.
intros C L E;destruct(collect_length s p(n2w 0) (N.to_nat(w2n width)))as[bs|]eqn:Collect.
- destruct(YaBP _ _ _ _ _ Collect)as(Bytes&Size).
assert(W:N.of_nat(List.length bs)=w2n width)by(rewrite Size,N2Nat.id;reflexivity).
exists bs;split;[exact W|split;[exact Bytes|exact(YaBB s t p width bs pc ls sh v C W Bytes L E)]].
- unfold lookup_code in L;rewrite Ya8n in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
exfalso;refine(YaBT entry p width(N.to_nat(w2n width))C _ _(N2Nat.id _)_ _ _ E).
+change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity.
+change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "n",ValWord width)) (strlit "n")=Some(ValWord width));rewrite FLOOKUP_UPDATE;reflexivity.
+rewrite(YaBQ s entry _ _ _ eq_refl eq_refl eq_refl);exact Collect.
Qed.
End Qa0f.

Module Qa0g.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qwf Qa0N Qa0K Qa0J Qa0M.
Open Scope N_scope.
Import QoV Q3M Qa0b Qa0a.


Import Qa0c Qa0d Qa0e Qa0f QU5.
Local Opaque Yi.
Definition YaBV {F} (s:state 64 F)p width v:=
exists bs,N.of_nat(List.length bs)=w2n width/\ length_bytes s(p+n2w 1)%w(n2w 0)bs/\
exists tag,v=Ya8F(n2w 1+width)%w(fold_left YaB4 bs(n2w 0))tag.
Lemma YaBW {F} (s:state 64 F)p b width:
code s=Yi ->Ya s(strlit "p")p ->prefix_byte s p b ->YaBC b=Some width ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (YaBV s p width).
Proof.
intros C P Prefix Width;pose proof(YaAz _ _ _ P Prefix)as B.
unfold Yh;cbn[guestFn_rlp_item_header body];walk_long.
all:long_branch B Width;simplify_width b;simplify_locals Args;rewrite P in Args.
all:match goal with|- YaBV _ _ ?w _=>
change(Some[ValWord(p+(n2w 1+n2w 0))%w;ValWord w]=Some vs)in Args;
rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-;
match type of Run with evaluate(_,set_locals _ ?entry)=_=>
destruct(YaBU entry z(p+n2w 1)%w w pc ls rt vread C ltac:(rewrite<-C;exact Look)Run)
as(bs&Size&Bytes& ->);
exists bs;split;[exact Size|split;[exact(YaB7 entry s _ _ _ eq_refl eq_refl eq_refl Bytes)|]]end end.
all:simplify_locals Val;injection Val as<-;rewrite(proj1 WORD_ADD_0);eexists;reflexivity.
Qed.
Lemma YaBX {F} (s:state 64 F) :
code s=Yi ->eval s(LoadByte(Var Local(strlit "p")))=None ->
checks s(Yh guestFn_rlp_item_header) (fun _=>False) (fun _=>False).
Proof.
intros C Missing;unfold Yh;cbn[guestFn_rlp_item_header body].
apply Ya7z,Ya80;[intros;apply Ya82,C|intro;apply Ya81,Ya84;intros v Read;congruence].
Qed.
Lemma YaBY b: (exists len,YaAv b=Some len) \/ (exists width,YaBC b=Some width).
Proof. unfold YaAv,YaBC;repeat match goal with|- context[if ?c then _ else _]=>destruct c end;eauto. Qed.
Lemma YaBZ b width:YaBC b=Some width ->
w2n(n2w 1+width)%w=1+w2n width.
Proof.
unfold YaBC,word_cmp;repeat rewrite word_lo_w2n.
repeat match goal with|- context[if ?c then _ else _]=>destruct c eqn:? end;try discriminate.
all:intros[= <-];unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1.
all:repeat match goal with G:negb _=false|- _=>apply negb_false_iff in G end.
all:repeat match goal with G:(_<? _)=true|- _=>apply N.ltb_lt in G end.
all:match goal with|- context[w2n(?x-n2w ?k)%w]=>rewrite word_sub_w2n by(apply WORD_LS;change(w2n(n2w k:word 64))with k in*;lia);change(w2n(n2w k:word 64))with k in*end.
all:rewrite N.mod_small by(pose proof(w2n_lt b);lia);reflexivity.
Qed.
Theorem YaBa {F} (s z:state 64 F)p rem pc ls rt v:
QQ.mapped s ->
lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord rem]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),z) ->
exists e len,YaBJ s p e len/\ YaAx len v/\ QU5.YaBL e<=w2n rem.
Proof.
intros M L E;pose proof(proj1 M)as C;destruct(Ya8Q(ValWord p)rem pc ls rt s z v M L E)as(head&payload&flag&V&Fit&Tag);unfold lookup_code in L;rewrite header_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(P:Ya entry(strlit "p")p).
{ change(FLOOKUP(FEMPTY|+ (strlit "p",ValWord p) |+ (strlit "len",ValWord rem)) (strlit "p")=Some(ValWord p));rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(mem_load_byte(memory s) (memaddrs s) (be s)p)as[byte|]eqn:Read.
- assert(B:prefix_byte s p(w2w byte))by(exists byte;auto).
destruct(YaBY(w2w byte))as[(len&Short)|(width&Long)].
+exists(ShortItem(w2w byte)),len;split;[split;assumption|split;[exact(YaAy entry _ _ C(YaAz entry p _ P B)Short _ _ E)|cbn[YaBL];unfold YPj in Fit;lia]].
+destruct(YaBW entry p(w2w byte)width C P B Long _ _ E)as(bs&Size&Bytes&tag&H).
exists(LongItem(w2w byte)width bs),(YaBD width bs);split.
*repeat split;try assumption;exact(YaB7 entry s _ _ _ eq_refl eq_refl eq_refl Bytes).
*split;[do 3 eexists;split;[exact H|reflexivity]|].
rewrite H in V;injection V as<- <- <-;unfold YPj in Fit;cbn[YaBL];rewrite Size;rewrite(YaBZ _ _ Long)in Fit;lia.
- exfalso;refine(YaBX entry C _ _ _ E).
cbn[eval];rewrite P;cbn[ValWord];change(mem_load_byte(memory s) (memaddrs s) (be s)p)with(mem_load_byte(memory entry) (memaddrs entry) (be entry)p)in Read;rewrite Read;reflexivity.
Qed.
Local Abbreviation h:= (strlit "h").
Theorem YaBb {F} (s u:state 64 F)addr rem pc ls sh value:
QQ.mapped s ->
lookup_code Yi(strlit "rlp_item_total") [ValWord addr;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return value),u) ->exists e len,YaBJ s addr e len/\ YaBL e<=w2n rem/\ value=ValWord len.
Proof.
intros M L E;pose proof(proj1 M)as C. unfold lookup_code in L;rewrite total_lookup in L.
destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
set(entry:=set_locals _ s)in E.
assert(args:extra.OPT_MMAP(eval entry) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
{ cbn[eval extra.OPT_MMAP]. unfold entry;cbn[set_locals locals].
change(extra.OPT_MMAP(eval(set_locals(FEMPTY|+ (strlit "p",ValWord addr) |+ (strlit "len",ValWord rem))s)) [Var Local(strlit "p");Var Local(strlit "len")]=Some[ValWord addr;ValWord rem]).
cbn[eval extra.OPT_MMAP set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(DecCall h(Comb[One;One;One]) (strlit "rlp_item_header")
[Var Local(strlit "p");Var Local(strlit "len")]Ya8J,entry)=(Some(panSem.Return value),u))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite args in E.
change(code entry)with(code s)in E;rewrite C in E.
destruct(lookup_code _ _ _)as[[q[lc rt]]|]eqn:L;[|discriminate E].
destruct(clock entry=?0);[discriminate E|]. rewrite fix_clock_evaluate in E.
destruct(evaluate(q,set_locals lc(dec_clock entry)))as[[res|]z]eqn:run;[destruct res|discriminate E];[discriminate E|discriminate E|discriminate E|discriminate E| |discriminate E|discriminate E].
match type of run with context[panSem.Return ?v] =>
destruct(YaBa(dec_clock entry)z addr rem q lc rt v M L run)as(enc&len&Seen& (hsize&payload&flag& -> &price) &Bound)end.
destruct(_&&_)%bool;[|discriminate E].
match type of E with context[evaluate(Ya8J,?t)]=>set(st:=t)in*;destruct(evaluate(Ya8J,st))as[r tail_end]eqn:tail end.
injection E as ->_. assert(H:FLOOKUP(locals st)h=Some(Ya8F hsize payload flag)).
{ unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
exists enc,len;split;[|split;[exact Bound|rewrite<-price;exact(Ya8K _ _ _ _ _ _ H tail)]].
destruct enc as[b|b width bs];[exact Seen|].
destruct Seen as(Byte&Width&Size&Bytes& ->);repeat split;try assumption;exact(YaB7(dec_clock entry)s _ _ _ eq_refl eq_refl eq_refl Bytes).
Qed.
End Qa0g.

Module QfU.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g.
Definition YaBc(r:option(result 64)) :=
match r with Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>False|_=>True end.
Fixpoint ordinary_code(p:prog 64) :=
match p with Seq l r=>ordinary_code l&&ordinary_code r
|DecCall _ _ _ _ body=>ordinary_code body
|Assign _ _ _|Store _ _=>true|_=>false end.
Lemma YaBd {F} p:ordinary_code p=true ->forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) ->YaBc r.
Proof.
induction p;cbn[ordinary_code];intros Q st t r E;try discriminate Q;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;exact Logic.I.
- destruct(eval st e)as[[[w]|fs|nm fs]|],(eval st e0);try solve[injection E as<- <-;exact Logic.I].
destruct(mem_stores _ _ _ _);injection E as<- <-;exact Logic.I.
- apply Bool.andb_true_iff in Q as[A B];rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o;[injection E as<- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact Logic.I];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|injection E as<- <-;exact Logic.I].
destruct(clock st=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[out|]u];[destruct out|];try solve[injection E as<- <-;exact Logic.I].
destruct(_&&_)%bool;[|injection E as<- <-;exact Logic.I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as<- <-;exact(IHp Q _ _ _ B).

Qed.
Definition YaBe:=While(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "count")))YaAh.
Inductive item_layout {F} (original:state 64 F) (p:word 64) (size:N) :N ->nat ->Prop:=
|layout_end:item_layout original p size size O
|layout_item off len enc n:
YaBJ original(p+n2w off)%w enc len ->off+YaBL enc<=size ->
0<w2n len ->off+w2n len<=size ->
item_layout original p size(off+w2n len)n ->item_layout original p size off(Datatypes.S n).

Lemma YaBf {F} (s:state 64 F)addr enc len:
code s=Yi ->YaBJ s addr enc len ->YaAk s addr len.
Proof. intros C;destruct enc as[b|b width bs].
- intros[B Short];exact(Qa0c.YaB0 _ _ _ _ B Short).
- intros(B&Width&Size&Bytes& ->);exact(YaBG _ _ _ _ _ C B Width Size Bytes).
Qed.
Lemma YaBg {F} (original s t:state 64 F)arr i hi:
YOT original s hi ->hi<=w2n arr ->w2n arr+(i+1)*16<=dimword 64 ->
evaluate(YaAh,s)=(None,t) ->
(forall a,a<>Yoc arr(n2w i) ->a<>(Yoc arr(n2w i)+n2w 8)%w ->memory t a=memory s a) ->
YOT original t hi.
Proof.
intros(D&B&Memory)Sep Space E Other;destruct(evaluate_invariants _ _ _ _ E)as(D' &_&B' &_).
split;[congruence|split;[congruence|]];intros a Below.
assert(Slot:w2n(Yoc arr(n2w i))=w2n arr+i*16).
{ rewrite(proj1(Yzs arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16) (dimword 64))by lia;rewrite N.mod_small by lia;reflexivity. }
assert(Size:w2n(Yoc arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(Yzs arr i 8));unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small(i*16+8) (dimword 64))by lia;rewrite N.mod_small by lia;lia. }
rewrite Other;[apply Memory,Below|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
Theorem YaBh {F} (original:state 64 F)p size off n:
item_layout original p size off n ->
forall(s:state 64 F)arr i count lo hi,
code s=Yi ->YOT original s hi ->YuF s arr i lo hi ->
lo<=w2n p ->w2n p+size<=hi ->hi<dimword 64 ->hi<=w2n arr ->
w2n arr+count*16<=dimword 64 ->i+N.of_nat n=count ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->
Ya s(strlit "i") (n2w i) ->Ya s(strlit "off") (n2w off) ->Ya s(strlit "count") (n2w count) ->
checks s YaBe(fun t=>YuF t arr count lo hi/\ YOT original t hi/\ globals t=globals s) (fun _=>False).
Proof.
intro Trace;induction Trace as[|off len enc n Seen Head Pos Fit Tail IH];intros s arr i count lo hi C Mem Prev Base End Cap Sep Space Count A P I O N r t E;
unfold YaBe in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
assert(G:eval s(Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "count")))=Some(ValWord(if i<? count then n2w 1 else n2w 0)))by
(cbn[eval];rewrite I,N;cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by(cbn in Count;lia);reflexivity);
rewrite G in E.
- cbn in Count;assert(Eq:i=count)by lia;rewrite<-Eq in E;rewrite<-Eq;rewrite N.ltb_irrefl in E;injection E as<- <-;auto.
- rewrite Nat2N.inj_succ in Count;assert(D:(i<? count)=true)by(apply N.ltb_lt;lia).
rewrite D in E;destruct(clock s=?0);[injection E as<- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAh,dec_clock s))as[out u]eqn:Step.
pose proof(YaBd YaAh eq_refl _ _ _ Step)as Ordinary.
destruct out as[res|];[destruct res;try contradiction;injection E as<- <-;exact Logic.I|].
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;lia).
assert(Addr:w2n(p+n2w off)%w=w2n p+off)by(unfold word_add;rewrite w2n_n2w,Off,N.mod_small by lia;reflexivity).
assert(Ready:YaAk(dec_clock s) (p+n2w off)%w len)by
(apply(YaBf(dec_clock s)_ enc _ C);apply(YaBO original(dec_clock s)hi(p+n2w off)%w enc len Mem Cap ltac:(lia)Seen)).
destruct(YaAl(dec_clock s)u arr i p(n2w off)len lo hi C Ready Prev ltac:(lia)Cap Base Pos ltac:(lia)A I P O Step)
as(Next&O' &I' &Globals&Other).
assert(Keep:YOT original u hi)by(apply(YaBg original(dec_clock s)u arr i hi Mem Sep ltac:(lia)Step Other)).
rewrite word_add_n2w in I';replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O'.
assert(Stable:forall key,framed key YaAh=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)
by(intros key Fm;exact(Ybk key _ Fm _ _ _ Step Logic.I)).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite Stable by reflexivity;exact A).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite Stable by reflexivity;exact P).
assert(Nu:Ya u(strlit "count") (n2w count))by(unfold Ya;rewrite Stable by reflexivity;exact N).
pose proof(IH u arr(i+1)count lo hi(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Keep Next Base End Cap Sep Space ltac:(lia)Au Pu I' O' Nu _ _ E)as Done.
destruct r as[res|];[exact Done|];destruct Done as(Descriptors&Final&Gl);split;[exact Descriptors|split;[exact Final|exact(eq_trans Gl Globals)]].
Qed.
End QfU.

Module Qav.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qim Qae Q8i.
Definition YaL {F} (s:state 64 F) (hp fp sp:word 64) :=
FLOOKUP(globals s) (strlit "heap_ptr")=Some(ValWord hp) /\
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp).
Definition YbI(hp fp sp:word 64) :=
sourceBase<=w2n hp/\ w2n hp<=scratchStart/\ scratchStart<=w2n fp/\ w2n fp<=w2n sp/\ w2n sp<=scratchEnd/\
aligned 3 hp/\ aligned 3 fp/\ aligned 3 sp.
Definition Y8 {F} (s:state 64 F) :=exists hp fp sp,YaL s hp fp sp/\ YbI hp fp sp.
Lemma YaBi {F} (s t:state 64 F)value:base_addr s=n2w sourceBase ->
evaluate(Yh guestFn_mem_init,s)=(Some(panSem.Return value),t) ->Y8 t.
Proof.
intros base E;unfold Yh in E;cbn[guestFn_mem_init body]in E.
do 3(rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;
match type of E with context[if ?c then _ else _]=>destruct c end;[|discriminate]).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _<-|discriminate].
exists(base_addr s),(n2w scratchStart),(n2w scratchEnd);split.
- unfold YaL;cbn[empty_locals set_kvar set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
- rewrite base;unfold YbI;vm_compute;repeat split;discriminate||reflexivity.
Qed.
Lemma YaBj {F} (s t:state 64 F)n value:
Y8 s ->code s=Yi ->Ya s(strlit "n")n ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return value),t) ->Y8 t.
Proof.
intros(hp&fp&sp& [Hp[Fp Sp]] &low&cap&floor&order&endsp&Ah&Af&As0)C arg E.
destruct(YdT s t n value C arg E)as(p&Hp' &room&ceiling&ret&mem&G);rewrite Hp in Hp';injection Hp' as<-.
exists(Yab hp n),fp,sp;split.
- unfold YaL;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
- specialize(room cap);unfold YbI;change(w2n Yz)with scratchStart in ceiling;repeat split;try assumption;try lia;apply aligned_align.
Qed.
Lemma YaBk {F} (s t:state 64 F)n value:
Y8 s ->code s=Yi ->Ya s(strlit "n")n ->
evaluate(Yh guestFn_scratch_alloc,s)=(Some(panSem.Return value),t) ->Y8 t.
Proof.
intros(hp&fp&sp& [Hp[Fp Sp]] &low&cap&floor&order&endsp&Ah&Af&As0)C arg E.
destruct(YyT n s t value C arg E)as(p&f&Sp' &Fp' &above&room&ret&mem&G);rewrite Sp in Sp';rewrite Fp in Fp';injection Sp' as<-;injection Fp' as<-.
exists hp,fp,(Yp4 n sp);split.
- unfold YaL;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
- specialize(room order);unfold YbI;repeat split;try assumption;try lia.
unfold Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64) <<3)%w;rewrite<- align_bitwise_and;apply aligned_align.
Qed.
End Qav.

Module Qak.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaK QaG QaZ Qav Qim Qe5 Qaw.
Import GasLimit.
Definition Yfn key(offset:N) :exp 64:=Op Add[Var Global key;Const(n2w offset)].
Definition Yba key offset:=panLang.Load One(Yfn key offset).
Lemma Ydx {F} (s:state 64 F)key p offset:
FLOOKUP(globals s)key=Some(ValWord p) ->eval s(Yfn key offset)=Some(ValWord(p+n2w offset)%w).
Proof. intro P;unfold Yfn;cbn[eval extra.OPT_MMAP];rewrite P.
change(Some(ValWord(p+(n2w offset+n2w 0))%w)=Some(ValWord(p+n2w offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YLZ {F} g eid arg tail(s t:state 64 F)value:
evaluate(Seq(If g(Raise eid arg)panLang.Skip)tail,s)=(Some(panSem.Return value),t) ->
eval s g=Some(ValWord(n2w 0)) /\ evaluate(tail,s)=(Some(panSem.Return value),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_&&_)%bool;discriminate E.
Qed.
Lemma YcO {F} a e q(s t:state 64 F)v:
evaluate(Seq(Store a e)q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(Store a e,s)=(None,u) /\ evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store a e,s))as[[r|]u]eqn:W;[injection E as -> ->;pose proof(QfU.YaBd(Store a e)eq_refl _ _ _ W);contradiction|eauto].
Qed.
Lemma YtD {F} (s t:state 64 F)a e:evaluate(Store a e,s)=(None,t) ->exists v,eval s e=Some v.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s a)as[[[x]|xs|n xs]|],(eval s e);try discriminate;eauto. Qed.

Theorem Y2w {F} (s t:state 64 F)ev before amount ret:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->Ya s(strlit "amount")amount ->
eval s(Yba(strlit "ev")64)=Some(ValWord before) ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return ret),t) ->
exists after,memory t(ev+n2w 64)%w=panSem.Word after/\ w2n after+w2n amount=w2n before.
Proof.
intros Ev Amt Gas E;unfold Yh in E;cbn[guestFn_charge_gas body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(gl&u&Loaded&Body& ->).
change(eval s(Yba(strlit "ev")64)=Some gl)in Loaded;rewrite Gas in Loaded;injection Loaded as<-.
set(entry:=set_var(strlit "gl") (ValWord before)s)in*.
destruct(YLZ _ _ _ _ _ _ _ Body)as(Guard&Stores).
assert(G:Ya entry(strlit "gl")before/\ Ya entry(strlit "amount")amount).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct G as[Bal Cost].
assert(Fits:w2n amount<=w2n before).
{ cbn[eval]in Guard;rewrite Bal,Cost in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
destruct(N.ltb_spec(w2n before) (w2n amount));[discriminate|assumption]. }
destruct(YcO _ _ _ _ _ _ Stores)as(x&Debit&Next).
assert(Diff:eval entry(Op Sub[Var Local(strlit "gl");Var Local(strlit "amount")])=Some(ValWord(before-amount)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Bal,Cost;reflexivity).
pose proof(Ydx entry _ ev 64 Ev)as Slot.
destruct(YbH _ _ _ _ _ _ Slot Diff Debit)as(_&Balance&_).
destruct(Ybj _ _ _ _ Debit)as(Loc&Globals).
destruct(YcO _ _ _ _ _ _ Next)as(y&Charge&Run).
destruct(YtD _ _ _ _ Charge)as(val&Sum).
destruct(YAX _ _ _ _ Sum)as(left&right&_&_& ->).
assert(EvX:FLOOKUP(globals x) (strlit "ev")=Some(ValWord ev))by(rewrite Globals;exact Ev).
destruct(YbH _ _ _ _ _ _(Ydx x _ ev 184 EvX)Sum Charge)as(_&_&Other).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_);[injection Run as<- <-|discriminate Run].
exists(before-amount)%w;split.
- change(memory y(ev+n2w 64)%w=panSem.Word(before-amount)%w).
rewrite Other;[exact Balance|intro Eq;pose proof(proj1(Qa6.Ydn ev 64 184 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))Eq)as Bad;discriminate Bad].
- rewrite word_sub_w2n by(apply WORD_LS;exact Fits);lia.
Qed.
End Qak.

Module Qa0h.
Import Base.
Import words.
Import lemmas.
Open Scope N_scope.
Lemma pack_lanes lo hi bits:lo<2^bits ->
N.lor lo(hi*2^bits)=lo+hi*2^bits.
Proof.
intro Bound;assert(Clear:N.land lo(hi*2^bits)=0).
{ apply N.bits_inj;intro i;rewrite N.land_spec,N.bits_0.
destruct(N.lt_ge_cases i bits).
- rewrite<-N.shiftl_mul_pow2,N.shiftl_spec_low by lia;apply andb_false_r.
- assert(Z:N.testbit lo i=false)by(apply N.testbit_false;rewrite N.div_small by(eapply N.lt_le_trans;[exact Bound|apply N.pow_le_mono_r;lia]);reflexivity);rewrite Z;reflexivity. }
rewrite N.add_nocarry_lxor,N.lxor_lor by exact Clear;reflexivity.
Qed.
Lemma pack_words lo hi bits:
lo<2^bits ->bits<64 ->hi*2^bits<dimword 64 ->
word_or(n2w lo:word 64) (word_lsl(n2w hi)bits)=n2w(lo+hi*2^bits).
Proof.
intros Low Bits Fits;rewrite word_lsl_n2w;change(dimindex 64-1)with 63.
destruct(N.ltb_spec 63 bits);[lia|];unfold word_or;rewrite !w2n_n2w.
assert(L:lo<dimword 64)by(change(lo<2^64);eapply N.lt_le_trans;[exact Low|apply N.pow_le_mono_r;lia]).
rewrite(N.mod_small lo _ L),(N.mod_small _ _ Fits),pack_lanes by exact Low;reflexivity.
Qed.
End Qa0h.

Module QjC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaK QaG QaZ Qav Qim Qe5 Qaw.
Import GasLimit.

Import list.
Import Qak.

Definition pack_lanes:=Qa0h.pack_lanes.
Definition pack_words:=Qa0h.pack_words.
Definition YaBl(offsets:list N) :exp 64:=
LoadByte(Op Add(Var Local(strlit "p")::List.map(fun n=>Const(n2w n))offsets)).
Definition YaBm offsets shift:=panLang.Shift ast.Lsl(YaBl offsets) (Const(n2w shift)).
Definition YaBn offsets:list(exp 64) := [YaBl offsets;YaBm(offsets++[1])8;
YaBm(offsets++[2])16;YaBm(offsets++[3])24].
Definition YaBo:exp 64:=Op Or(YaBn[412]++
[panLang.Shift ast.Lsl(Op Or(YaBn[412;4])) (Const(n2w 32))]).
Fixpoint payload_field(p:prog 64) :option(exp 64) :=
match p with
|Store(Op Add[Var Local key;Const off])e=>if bool_decide(key=strlit "pl" /\ off=n2w 88)then Some e else None
|Seq a b|If _ a b=>match payload_field a with Some x=>Some x|None=>payload_field b end
|Dec _ _ _ q|DecCall _ _ _ _ q=>payload_field q|_=>None end.



Fixpoint word_operands {F} (s:state 64 F)es ws:=
match es,ws with[],[]=>True|e::es',w::ws'=>eval s e=Some(ValWord w) /\ word_operands s es' ws'|_,_=>False end.
Lemma YaBp {F} (s:state 64 F)op es ws w:
word_operands s es ws ->wordLang.word_op op ws=Some w ->eval s(Op op es)=Some(ValWord w).
Proof.
intros H OpW;assert(Args:extra.OPT_MMAP(eval s)es=Some(List.map ValWord ws)).
{ clear OpW;revert ws H;induction es as[|e es IH];intros[|x xs]H;cbn[word_operands]in H;try contradiction;[reflexivity|].
cbn[extra.OPT_MMAP];rewrite(proj1 H),(IH _(proj2 H));reflexivity. }
cbn[eval];rewrite Args.
assert(OK:EVERY(fun x:panSem.v 64=>match x with panSem.Val(panSem.Word _)=>true|_=>false end) (List.map ValWord ws)=true)
by(clear H OpW Args;induction ws;cbn;auto).
rewrite OK.
assert(Same:List.map(fun x:panSem.v 64=>match x with panSem.Val(panSem.Word n)=>n|_=>ARB end) (List.map ValWord ws)=ws)
by(clear H OpW Args OK;induction ws;cbn;congruence).
rewrite Same,OpW;reflexivity.
Qed.
Lemma YaBq {F} (s:state 64 F)e w k:k<64 ->eval s e=Some(ValWord w) ->
eval s(panLang.Shift ast.Lsl e(Const(n2w k)))=Some(ValWord(word_lsl w k)).
Proof.
intros K E;cbn[eval];rewrite E;cbn[ValWord];unfold wordLang.word_sh;rewrite w2n_n2w,N.mod_small by(change(k<18446744073709551616);lia).
change(dimindex 64)with 64;destruct(N.leb_spec 64 k);[lia|];rewrite Bool.andb_false_r;reflexivity.
Qed.
Definition field_offset(offsets:list N) :=fold_right N.add 0 offsets.
Lemma YaBr {F} (s:state 64 F)p offsets raw:
Ya s(strlit "p")p ->
mem_load_byte(memory s) (memaddrs s) (be s) (p+n2w(field_offset offsets))%w=Some raw ->
eval s(YaBl offsets)=Some(ValWord(w2w raw)).
Proof.
intros P B;assert(A:eval s(Op Add(Var Local(strlit "p")::List.map(fun n=>Const(n2w n))offsets))=Some(ValWord(p+n2w(field_offset offsets))%w)).
{ apply(YaBp _ _ _(p::List.map(fun n=>n2w n)offsets)).
- split;[exact P|];clear B;induction offsets;cbn[List.map word_operands];[exact Logic.I|split;[reflexivity|assumption]].
- cbn[wordLang.word_op FOLDR];f_equal;f_equal;unfold field_offset;clear B;induction offsets;cbn[List.map FOLDR fold_right];[reflexivity|rewrite IHoffsets,word_add_n2w;reflexivity]. }
unfold YaBl;remember(Op Add(Var Local(strlit "p")::List.map(fun n=>Const(n2w n))offsets):exp 64)as address.
cbn[eval];rewrite A;cbn[ValWord];rewrite B;reflexivity.
Qed.

Definition YaBs(input:InputBlob)at0:list(word 64) :=
[n2w(byte input at0);word_lsl(n2w(byte input(at0+1)))8;
word_lsl(n2w(byte input(at0+2)))16;word_lsl(n2w(byte input(at0+3)))24].
Lemma YaBt input i:byte input i<256.
Proof. exact(w2n_lt(nthN i input(n2w 0:word8))). Qed.
Lemma YaBu input i:le32 input i<4294967296.
Proof. unfold le32;pose proof(YaBt input i);pose proof(YaBt input(i+1));pose proof(YaBt input(i+2));pose proof(YaBt input(i+3));lia. Qed.
Lemma YaBv input i:FOLDR word_or(n2w 0) (YaBs input i)=n2w(le32 input i).
Proof.
pose proof(YaBt input i);pose proof(YaBt input(i+1));pose proof(YaBt input(i+2));pose proof(YaBt input(i+3)).
cbn[YaBs FOLDR];rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _)))));repeat rewrite<-WORD_OR_ASSOC.
Ltac pack k:=rewrite(pack_words _ _ k)by(change(dimword 64)with 18446744073709551616 in*;cbn[N.pow];lia).
pack 8;pack 16;pack 24;reflexivity.
Qed.
Definition YaBw {F} (s:state 64 F)p(input:InputBlob)start:=
forall j,412<=j<420 ->mem_load_byte(memory s) (memaddrs s) (be s) (p+n2w j)%w=Some(nthN(start+j)input(n2w 0)).
Lemma YaBx {F} (s:state 64 F)p input start os:
Ya s(strlit "p")p ->YaBw s p input start ->412<=field_offset os<=416 ->
word_operands s(YaBn os) (YaBs input(start+field_offset os)).
Proof.
intros P Read Range.
assert(Here:eval s(YaBl os)=Some(ValWord(n2w(byte input(start+field_offset os)))))by
(exact(YaBr s p os _ P(Read(field_offset os)ltac:(lia)))).
assert(Next:forall k,1<=k<=3 ->eval s(YaBl(os++[k]))=Some(ValWord(n2w(byte input(start+field_offset os+k))))).
{ intros k K;assert(Eq:field_offset(os++[k])=field_offset os+k).
{ unfold field_offset;clear -k;induction os;cbn;lia. }
replace(start+field_offset os+k)with(start+field_offset(os++[k]))by lia;
exact(YaBr s p(os++[k])_ P(Read(field_offset(os++[k]))ltac:(lia))). }
cbn[word_operands YaBn YaBs];repeat split;try exact Here;unfold YaBm;apply YaBq;try lia;apply Next;lia.
Qed.

Definition YR7(input:InputBlob) :=
let requestStart:=2+le32 input 2 in requestStart+le32 input requestStart.
Theorem YaBy {F} (s:state 64 F)p input:
Ya s(strlit "p")p ->YaBw s p input(YR7 input) ->
eval s YaBo=Some(ValWord(n2w(declaredGasLimit input))).
Proof.
intros P Read;set(start:=YR7 input)in*;set(i:=start+412).
assert(Low:word_operands s(YaBn[412]) (YaBs input i))by
(apply(YaBx _ p _ start);[exact P|exact Read|cbn;lia]).
assert(High:word_operands s(YaBn[412;4]) (YaBs input(i+4))).
{ replace(i+4)with(start+field_offset[412;4])by(unfold i;cbn;lia).
apply(YaBx _ p _ start);[exact P|exact Read|cbn;lia]. }
assert(Upper:eval s(Op Or(YaBn[412;4]))=Some(ValWord(n2w(le32 input(i+4)))))by
(apply(YaBp _ _ _ _ _ High);cbn[wordLang.word_op];rewrite YaBv;reflexivity).
unfold YaBo;apply(YaBp _ _ _(YaBs input i++[word_lsl(n2w(le32 input(i+4)))32])).
- cbn[YaBn YaBs word_operands app]in Low|-*;repeat split;try tauto;apply YaBq;[lia|exact Upper].
- change(Some(FOLDR word_or(n2w 0) (YaBs input i++[word_lsl(n2w(le32 input(i+4)))32]))=Some(n2w(le64 input i))).
replace(FOLDR word_or(n2w 0) (YaBs input i++[word_lsl(n2w(le32 input(i+4)))32]))with
(word_or(FOLDR word_or(n2w 0) (YaBs input i)) (word_lsl(n2w(le32 input(i+4)))32)).
+rewrite YaBv,pack_words;[reflexivity|exact(YaBu input i)|lia|].
pose proof(YaBu input(i+4));change(le32 input(i+4)*4294967296<18446744073709551616);lia.
+cbn[YaBs FOLDR app];repeat rewrite(proj1(proj2(proj2(proj2(WORD_OR_CLAUSES _)))));repeat rewrite WORD_OR_ASSOC;reflexivity.
Qed.
End QjC.

Module QjJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaK QaG QaZ Qav Qim Qe5 Qaw.
Import GasLimit.

Import list.
Import Qak QjC.
Definition YaBz(key:decname)k:exp 64:=
LoadByte(if k=?0 then Var Local key else Op Add[Var Local key;Const(n2w k)]).
Definition YaC0 key:=Op Or[YaBz key 0;
panLang.Shift ast.Lsl(YaBz key 1) (Const(n2w 8));
panLang.Shift ast.Lsl(YaBz key 2) (Const(n2w 16));
panLang.Shift ast.Lsl(YaBz key 3) (Const(n2w 24))].
Fixpoint source_site(select:prog 64->option(exp 64))p:=
match select p with Some e=>Some e|None=>
match p with Seq a b|If _ a b=>match source_site select a with Some x=>Some x|None=>source_site select b end
|Dec _ _ _ q|DecCall _ _ _ _ q=>source_site select q|_=>None end end.
Definition assigned_value(key:decname) (p:prog 64) :=
match p with Assign Local k e|Dec k _ e _=>if bool_decide(k=key)then Some e else None|_=>None end.












Definition YaC1 {F} (s:state 64 F)base input start count:=
forall k,k<count ->mem_load_byte(memory s) (memaddrs s) (be s) (base+n2w k)%w=
Some(nthN(start+k)input(n2w 0)).
Lemma YaC2 {F} (s:state 64 F)key base input start:
Ya s key base ->YaC1 s base input start 4 ->
eval s(YaC0 key)=Some(ValWord(n2w(le32 input start))).
Proof.
intros P Bytes;assert(Get:forall k,k<4 ->eval s(YaBz key k)=Some(ValWord(n2w(byte input(start+k))))).
{ intros k K;unfold YaBz;destruct(N.eqb_spec k 0)as[->|NZ].
- cbn[eval];rewrite P;cbn[ValWord];pose proof(Bytes 0 K)as B;rewrite(proj1 WORD_ADD_0)in B;rewrite B;reflexivity.
- remember(Op Add[Var Local key;Const(n2w k)]:exp 64)as a.
assert(A:eval s a=Some(ValWord(base+n2w k)%w))by(subst a;apply Ybd,P).
cbn[eval];rewrite A;cbn[ValWord];rewrite Bytes by exact K;reflexivity. }
unfold YaC0;apply(YaBp _ _ _(YaBs input start));[|cbn[wordLang.word_op];rewrite YaBv;reflexivity].
cbn[YaBs word_operands];repeat split.
all:try(pose proof(Get 0 ltac:(lia))as Zero;rewrite N.add_0_r in Zero;exact Zero).
all:apply YaBq;[lia|apply Get;lia].
Qed.

Lemma YaC3 {F} (s:state 64 F)base input start count offset n:
YaC1 s base input start count ->offset+n<=count ->
YaC1 s(base+n2w offset)%w input(start+offset)n.
Proof. intros All Fit k K;rewrite<-WORD_ADD_ASSOC,word_add_n2w,<-N.add_assoc;apply All;lia. Qed.
Definition Y3J input:=2+le32 input 2.
Lemma YaC4 input:YR7 input=Y3J input+le32 input(Y3J input).
Proof. reflexivity. Qed.
End QjJ.

Module Qa0i.
Import Base Classical.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import panLang.
Import panSem panProps.
Import ByteCodec HostMemory GasLimit.
Import Parameters SourceSemantics.

Open Scope N_scope.

Lemma YaC5(w:word 64):leBytes w=word_to_bytes w false.
Proof.
change(word_to_bytes w false)with(List.map(fun i=>get_byte(n2w i)w false)[0;1;2;3;4;5;6;7]).
unfold leBytes;change(COUNT_LIST 8)with[0;1;2;3;4;5;6;7].
cbn[MAP List.map];unfold get_byte,w2w;rewrite !w2n_lsr.

assert(Z:forall x,(n2w(x mod 256):word8)=n2w x)by(intro x;exact(@n2w_mod 8 x)).
rewrite !Z;reflexivity.
Qed.
Lemma YaC6 input:
readHost(guestHostMemory input) (MAP(fun i=>(n2w(inputStart+8)+n2w i:word 64)%w)(COUNT_LIST 8))=
Some(leBytes(n2w(LENGTH input))).
Proof. reflexivity. Qed.
Lemma YaC7 input:sharedOracle MappedRead(guestHostMemory input) [n2w 0]
(word_to_bytes(n2w(inputStart+8):word 64)false)=Oracle_return(guestHostMemory input)(leBytes(n2w(LENGTH input))).
Proof. unfold sharedOracle;change(wordOfLeBytes(word_to_bytes(n2w(inputStart+8):word 64)false))with(n2w(inputStart+8):word 64);change(sharedWidth[n2w 0])with 8;rewrite YaC6;rewrite app_nil_r;reflexivity. Qed.
Theorem YaC8 input vk name(s:state 64 HostMemory):
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s(n2w(inputStart+8)) ->
let addr:word 64:=n2w(inputStart+8)in let bytes:=leBytes(n2w(LENGTH input))in
exists t,sh_mem_load vk name addr 0 s=(None,t) /\
t=set_ffi(mk_ffi_state sourceOracle(guestHostMemory input)
(io_events(panSem.ffi s)++[IO_event(SharedMem MappedRead)[n2w 0](ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk name(ValWord(n2w(LENGTH input)))s).
Proof.
intros O H Shared addr bytes;unfold sh_mem_load;cbn[N.eqb].
destruct(classical_dec _)as[|Bad];[|contradiction].
unfold call_FFI;rewrite O,H;cbn[sourceOracle];unfold addr;rewrite YaC7.
match goal with|-context[negb ?b]=>replace b with false by reflexivity end.
unfold bytes;eexists;split;[reflexivity|];rewrite !YaC5;rewrite word_to_bytes_word_of_bytes_64;reflexivity.
Qed.
End Qa0i.

Module Qa0j.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaK QaG QaZ Qav Qim Qe5 Qaw.
Import GasLimit.

Import list.
Import Qak QjC.
Import rich_list.
Import HostMemory ByteCodec.
Import BitmapImageFacts SourceMemoryInstallation.
Import QjJ.
Lemma YaC9 n k:nthN k(REPLICATE n(n2w 0:word8)) (n2w 0)=n2w 0.
Proof. rewrite nthN_eq_nth;generalize(N.to_nat k);induction n using N.peano_ind;intros[|j];rewrite ?(proj1(REPLICATE_thm _ _)),?(proj2(REPLICATE_thm _ _));cbn;auto.
Qed.
Lemma YaCA input k:nthN(16+k) (hostInputBytes input) (n2w 0)=nthN k input(n2w 0).
Proof.
unfold hostInputBytes.
assert(Z:LENGTH(REPLICATE 8(n2w 0:word8))=8)by reflexivity.
assert(L:LENGTH(leBytes(n2w(LENGTH input)))=8)by reflexivity.
rewrite nthN_append_right by(rewrite Z;lia);rewrite Z.
rewrite nthN_append_right by(rewrite L;lia);rewrite L.
replace(16+k-8-8)with k by lia.
destruct(N.lt_ge_cases k(LENGTH input))as[Inside|Beyond].
- apply nthN_append_left,Inside.
- rewrite nthN_append_right by exact Beyond;rewrite YaC9,nthN_eq_nth;symmetry;apply nth_overflow;rewrite LENGTH_length in Beyond;lia.
Qed.

Lemma YaCB input k:inputStart+16+k<inputEnd ->
guestHostMemory input(n2w(inputStart+16+k))=Some(nthN k input(n2w 0)).
Proof.
intro Bound;unfold guestHostMemory;rewrite w2n_n2w,N.mod_small by(unfold inputEnd,inputSize,inputStart in*;change(1073741824+16+k<18446744073709551616);lia).
assert(Inside:((inputStart<=?inputStart+16+k) && (inputStart+16+k<?inputEnd))%bool=true)by(apply Bool.andb_true_iff;split;[apply N.leb_le|apply N.ltb_lt];lia).
rewrite Inside;replace(inputStart+16+k-inputStart)with(16+k)by lia;rewrite YaCA;reflexivity.
Qed.
Definition YaCC {F} (s:state 64 F)base input bytes:=
forall k,k<bytes ->mem_load_byte(memory s) (memaddrs s) (be s) (base+n2w k)%w=
guestHostMemory input(n2w(inputStart+16+k)).



Definition YaCD input k offsets:=List.map(fun j=>nthN(k+j)input(n2w 0:word8))offsets.
Lemma YaCE input k offsets:
List.Forall(fun j=>inputStart+16+k+j<inputEnd)offsets ->
readHost(guestHostMemory input)
(List.map(fun j=>(n2w(inputStart+16+k)+n2w j:word 64)%w)offsets)=Some(YaCD input k offsets).
Proof.
intro In;induction In as[|j offsets Bound _ IH];[reflexivity|].
cbn[List.map readHost YaCD]in*;rewrite word_add_n2w.
replace(inputStart+16+k+j)with(inputStart+16+(k+j))by lia.
rewrite YaCB by lia;rewrite IH;reflexivity.
Qed.
Theorem YaCF input k configuration bytes:
sharedWidth configuration=8 ->wordOfLeBytes bytes=n2w(inputStart+16+k) ->
LENGTH bytes=8 ->inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead(guestHostMemory input)configuration bytes=
ffi.Oracle_return(guestHostMemory input) (YaCD input k(COUNT_LIST 8)).
Proof.
intros Width Address Size Room;unfold sharedOracle;rewrite Width,Address,Size.
rewrite YaCE.
- change(REPLICATE(8-8) (n2w 0:word8))with([]:list word8);rewrite app_nil_r;reflexivity.
- change(List.Forall(fun j=>inputStart+16+k+j<inputEnd) [0;1;2;3;4;5;6;7]);repeat constructor;lia.
Qed.
End Qa0j.

Module Qa0k.
Import Base.
Import words byte.
Import lemmas.
Import list rich_list.
Import ffi.
Import ByteCodec HostMemory.
Import Parameters SourceSemantics.
Import panLang.
Import panSem.
Import Classical.
Import Qa0j.
Open Scope N_scope.

Lemma YaCG(addr:word 64) :
wordOfLeBytes(word_to_bytes addr false) =addr.
Proof.
change(word_to_bytes addr false)with
(List.map(fun i=>get_byte(n2w i)addr false) [0;1;2;3;4;5;6;7]).
cbn[List.map].
unfold wordOfLeBytes;cbn[fold_right];unfold get_byte,w2w;
rewrite !w2n_n2w,!w2n_lsr.
change(dimword 8)with 256.
repeat match goal with
| |- context[2 ^ byte_index ?j false] =>
let d:=eval vm_compute in(2 ^ byte_index j false)in
change(2 ^ byte_index j false)with d
end.
transitivity(n2w(w2n addr):word 64);[f_equal|apply n2w_w2n].
set(x:=w2n addr).
assert(bound:x<18446744073709551616)by exact(w2n_lt addr).
assert(digits:forall i,x/(256^i) =256*(x/(256^(i+1)))+(x/(256^i))mod 256).
{ intro i;rewrite N.pow_add_r,N.pow_1_r, <- N.Div0.div_div.
apply N.div_mod;discriminate. }
assert(top:x/18446744073709551616=0)by(apply N.div_small;exact bound).
Ltac digit x digits top i:=
let D:=fresh "D" in pose proof(digits i)as D;
let lo:=eval vm_compute in(256^i)in
let hi:=eval vm_compute in(256^(i+1))in
change(x/lo=256*(x/hi)+(x/lo)mod 256)in D;
rewrite(N.mul_comm 256)in D;try rewrite top in D;rewrite<-D.
let step i:=digit x digits top i in
step 7;step 6;step 5;step 4;step 3;step 2;step 1;step 0.
now rewrite N.div_1_r.
Qed.

Corollary YaCH input k configuration:
sharedWidth configuration=8 ->inputStart+16+k+8<=inputEnd ->
sharedOracle ffi.MappedRead(guestHostMemory input)configuration
(word_to_bytes(n2w(inputStart+16+k):word 64)false)=
ffi.Oracle_return(guestHostMemory input) (YaCD input k(COUNT_LIST 8)).
Proof.
intros Width Room;apply YaCF;try assumption.
- apply YaCG.
- reflexivity.
Qed.

 
Theorem YaCI input k vk v(s:state 64 HostMemory) :
let addr:= (n2w(inputStart+16+k):word 64)in
let bytes:=YaCD input k(COUNT_LIST 8)in
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s addr ->inputStart+16+k+8<=inputEnd ->
exists t,sh_mem_load vk v addr 0 s=(None,t) /\
t=set_ffi(mk_ffi_state sourceOracle(guestHostMemory input)
(io_events(panSem.ffi s)++[IO_event(SharedMem MappedRead) [n2w 0]
(ZIP(word_to_bytes addr false,bytes))]))
(set_kvar vk v(ValWord(word_of_bytes false(n2w 0)bytes))s).
Proof.
intros addr bytes Oracle Host Mapped Room;unfold sh_mem_load;cbn[N.eqb].
destruct(classical_dec _)as[|Bad];[|contradiction].
unfold call_FFI;rewrite Oracle,Host;cbn[sourceOracle].
pose proof(YaCH input k[n2w 0]eq_refl Room)as Read.
fold addr in Read;rewrite Read.
match goal with|- context[negb ?b] =>replace b with false by reflexivity end.
change(LENGTH(YaCD input k(COUNT_LIST 8)))with 8.
change(LENGTH(word_to_bytes addr false))with 8.
eexists;split;reflexivity.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import asm.
Import Qa01 Qa0 QU QaG.

Lemma YaCJ input k base old(s t:state 64 HostMemory) :
Ya s(strlit "i") (n2w k) ->Ya s(strlit "p")base ->
Ya s(strlit "w")old ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s(n2w(inputStart+16+k)) ->inputStart+16+k+8<=inputEnd ->
evaluate(copy_step,s)=(None,t) ->
let dst:= (base+n2w k)%w in
memory t dst=Word(word_of_bytes false(n2w 0) (YaCD input k(COUNT_LIST 8))) /\
(forall other,other<>dst ->memory t other=memory s other) /\
memaddrs t dst/\ ffi_state_ffi_state(panSem.ffi t)=guestHostMemory input/\
locals t=(locals s|+ (strlit "w",ValWord(word_of_bytes false(n2w 0) (YaCD input k(COUNT_LIST 8)))) |+ (strlit "i",ValWord(n2w(k+8)))).
Proof.
intros Idx Base Old Oracle Host Mapped Room Run dst.
destruct(Ya4 _ _ _ _ Run)as(s1&SharedRead&Rest).
destruct(Ya4 _ _ _ _ Rest)as(s2&Store&Next).
destruct(YaCI input k Local(strlit "w")s Oracle Host Mapped Room)
as(loaded&Read&Structure).
rewrite evaluate_eqn in SharedRead;cbn[evaluate_body eval extra.OPT_MMAP lookup_kvar]in SharedRead.
rewrite Idx,Old in SharedRead.
change(sh_mem_load Local(strlit "w") (n2w 1073741840+(n2w k+n2w 0))%w 0 s=(None,s1))in SharedRead.
rewrite(proj1 WORD_ADD_0),word_add_n2w in SharedRead.
change(sh_mem_load Local(strlit "w") (n2w(inputStart+16+k))0 s=(None,s1))in SharedRead.
rewrite Read in SharedRead;apply(f_equal snd)in SharedRead;cbn[snd]in SharedRead;subst s1.

assert(D:eval loaded(Op Add[Var Local(strlit "p");Var Local(strlit "i")])=Some(ValWord dst)).
{ rewrite Structure;cbn[eval extra.OPT_MMAP set_ffi set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
rewrite Base,Idx;unfold dst;change(Some(ValWord(base+(n2w k+n2w 0))%w)=Some(ValWord(base+n2w k)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(V:eval loaded(Var Local(strlit "w"))=Some(ValWord(word_of_bytes false(n2w 0) (YaCD input k(COUNT_LIST 8))))).
{ rewrite Structure;cbn[eval set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YbH _ _ _ _ _ _ D V Store)as(Dom&Written&Other).
assert(StoreState:exists m,s2=set_memory m loaded).
{ rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;rewrite D,V in Store;cbn[ValWord]in Store.
match type of Store with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)end;[injection Store as<-;eauto|discriminate Store]. }
destruct StoreState as(m& ->).
assert(Index:Ya(set_memory m loaded) (strlit "i") (n2w k)).
{ rewrite Structure;unfold Ya;cbn[set_memory set_ffi set_kvar set_var set_locals locals];
rewrite FLOOKUP_UPDATE;exact Idx. }
pose proof(Ybd _ _ _(n2w 8)Index)as Inc.
rewrite evaluate_eqn in Next;cbn[evaluate_body]in Next.
unfold increment in Inc;rewrite Inc,word_add_n2w in Next;destruct(is_valid_value _ _ _ _);[|discriminate Next].
injection Next as<-;split;[exact Written|]. split;[rewrite Structure in Other;exact Other|].
split;[exact Dom|]. rewrite Structure;split;reflexivity.
Qed.
End Qa0k.

Module Qa0l.
Import Base Classical.
Import words byte alignment.
Import lemmas.
Import list rich_list.
Import GasLimit HostMemory.
Import Parameters.
Import panSem.
Import Qa0j QjJ QU.
Import string.
Import mlstring.
Import QjC.
Open Scope N_scope.

Lemma YaCK input k j:j<8 ->
get_byte(n2w j) (word_of_bytes false(n2w 0:word 64)
(YaCD input k(COUNT_LIST 8)))false=nthN(k+j)input(n2w 0).
Proof.
intro J;rewrite get_byte_word_of_bytes_le by(change(8<=64/\ j<8);lia).
assert(cases:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7)by lia.
repeat destruct cases as[->|cases];try subst j;reflexivity.
Qed.

Theorem YaCL {F} (s:state 64 F)input k(dst:word 64)j:
aligned 3 dst=true ->memaddrs s dst ->be s=false ->j<8 ->
memory s dst=Word(word_of_bytes false(n2w 0) (YaCD input k(COUNT_LIST 8))) ->
mem_load_byte(memory s) (memaddrs s) (be s) (dst+n2w j)%w=
Some(nthN(k+j)input(n2w 0)).
Proof.
intros Aligned Mapped Endian J Stored.
assert(Small:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;change(j<18446744073709551616);lia).
assert(Base:byte_align(dst+n2w j)%w=dst).
{ apply(align_add_aligned 3);rewrite Small;auto. }
unfold mem_load_byte;rewrite Base,Stored,Endian.
destruct(classical_dec _)as[|Bad];[|contradiction].
rewrite<- (YaCK input k j J);f_equal;unfold get_byte;f_equal;f_equal.
unfold byte_index,word_add;rewrite w2n_n2w,Small;change(8*((w2n dst+j)mod 18446744073709551616 mod 8)=8*(j mod 8)).
apply aligned_iff in Aligned;change(w2n dst mod 8=0)in Aligned.
pose proof(w2n_lt dst)as Bound;change(w2n dst<18446744073709551616)in Bound.
assert(Room:w2n dst+j<18446744073709551616)by lia.
rewrite(N.mod_small _ _ Room),N.Div0.add_mod,Aligned,N.add_0_l,N.Div0.mod_mod;reflexivity.
Qed.

Definition YaCM {F} (s:state 64 F)base input bytes:=
forall k,k mod 8=0 ->k<bytes ->
let dst:=(base+n2w k)%w in
aligned 3 dst=true/\ memaddrs s dst/\
memory s dst=Word(word_of_bytes false(n2w 0) (YaCD input k(COUNT_LIST 8))).

Lemma YaCN {F} (s:state 64 F)base input bytes:
YaCM s base input bytes ->be s=false ->
inputStart+16+bytes<=inputEnd ->YaCC s base input bytes.
Proof.
intros Words Endian Room i Inside.
set(k:=i/8*8);set(j:=i mod 8).
assert(Split:i=k+j)by(unfold k,j;pose proof(N.div_mod i 8 ltac:(discriminate));lia).
assert(Lane:j<8)by(apply N.mod_lt;discriminate).
destruct(Words k ltac:(unfold k;apply N.Div0.mod_mul)ltac:(lia))as(Aligned&Mapped&Stored).
pose proof(YaCL s input k(base+n2w k)%w j Aligned Mapped Endian Lane Stored)as Byte.
rewrite<-WORD_ADD_ASSOC,word_add_n2w,<-Split in Byte.
rewrite Byte,YaCB by lia;reflexivity.
Qed.
End Qa0l.

Module Qa0m.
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
Import QdY Qa01 QU Qa0k Qa0l Qa0j Qa6 QjC QjJ.
Open Scope N_scope.

Definition copy_guard:exp 64:=Cmp Lower(Var Local(strlit "i")) (Var Local(strlit "len")).
Lemma YaCO {F} (s:state 64 F)k len:
Ya s(strlit "i") (n2w k) ->Ya s(strlit "len") (n2w len) ->
k<dimword 64 ->len<dimword 64 ->
eval s copy_guard=Some(ValWord(if k<?len then n2w 1 else n2w 0)).
Proof.
intros I L K N;unfold copy_guard;cbn[eval];rewrite I,L;cbn[ValWord word_cmp].
rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by assumption;reflexivity.
Qed.

Lemma YaCP {F} (s t:state 64 F) :evaluate(copy_step,s)<>(Some panSem.Break,t).
Proof.
unfold copy_step,copy_tail,blob,QT.Yh;cbn[Ast.guestFn_input_blob body].
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
match goal with|- context[evaluate(?p,s)]=>rewrite(evaluate_eqn p s)end.
cbn[evaluate_body];unfold sh_mem_load;cbn[nb_op N.eqb].
destruct(eval s _)as[[[addr]| | ]|];try discriminate.
destruct(lookup_kvar _ _ _)as[[[w]| | ]|];try discriminate.
destruct(classical_dec _);try discriminate;destruct(call_FFI _ _ _ _);try discriminate.
apply QdY.break_free_sound;reflexivity.
Qed.

Lemma YaCQ input base k(s t:state 64 HostMemory) :
k mod 8=0 ->k+8<dimword 64 ->
aligned 3(base+n2w k)%w=true ->memaddrs t=memaddrs s ->
YaCM s base input k ->
memory t(base+n2w k)%w=Word(word_of_bytes false(n2w 0) (YaCD input k(rich_list.COUNT_LIST 8))) ->
(forall other,other<>(base+n2w k)%w ->memory t other=memory s other) ->
memaddrs t(base+n2w k)%w ->YaCM t base input(k+8).
Proof.
intros K Size A Dom Prev Written Other Valid j Al LT.
destruct(N.eq_dec j k)as[->|Diff];[repeat split;assumption|].
assert(Before:j<k)by lia.
destruct(Prev j Al Before)as(Align&In&Word).
split;[exact Align|]. split;[rewrite Dom;exact In|].
rewrite Other;[exact Word|]. intro Eq;apply Diff,(proj1(Ydn base j k ltac:(lia)ltac:(lia)));exact Eq.
Qed.

Theorem YaCR input base len(s t:state 64 HostMemory) :
aligned 3 base=true ->inputStart+16+len<=inputEnd ->
forall k old,k mod 8=0 ->k<=len+7 ->
Ya s(strlit "i") (n2w k) ->Ya s(strlit "len") (n2w len) ->
Ya s(strlit "p")base ->Ya s(strlit "w")old ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->YaCM s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
Ya t(strlit "p")base/\ Ya t(strlit "len") (n2w len) /\ YaCM t base input len.
Proof.
intros Align Cap;change(1073741840+len<=1207959552)in Cap;revert s t.
enough(Loop:forall rem k,rem=len+7-k ->forall(s t:state 64 HostMemory)old,
k mod 8=0 ->k<=len+7 ->
Ya s(strlit "i") (n2w k) ->Ya s(strlit "len") (n2w len) ->
Ya s(strlit "p")base ->Ya s(strlit "w")old ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->YaCM s base input k ->
evaluate(While copy_guard copy_step,s)=(None,t) ->Ya t(strlit "p")base/\ Ya t(strlit "len") (n2w len) /\ YaCM t base input len)
by(intros s t k old;exact(Loop _ k eq_refl s t old)).
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros k ->s t old K Range I L P W Oracle Host Shared Prev Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Small:k+8<dimword 64)by(change(k+8<18446744073709551616);lia).
rewrite(YaCO s k len I L ltac:(lia)ltac:(change(len<18446744073709551616);lia))in Run.
destruct(N.ltb_spec k len)as[More|Done].
2:{ change(negb(bool_decide(n2w 0=(n2w 0:word 64))))with false in Run.
injection Run as<-;split;[exact P|split;[exact L|]];intros j Al J;apply Prev;[assumption|lia]. }
change(negb(bool_decide(n2w 1=(n2w 0:word 64))))with true in Run.
destruct(clock s=?0);[discriminate Run|].
destruct(evaluate(copy_step,dec_clock s))as[[r|]mid]eqn:Step.
- destruct r;try discriminate Run.
+exfalso;exact(YaCP _ _ Step).
+exfalso;pose proof(YoX(strlit "i")copy_step 8 eq_refl(dec_clock s)_ I)as Post.
rewrite Step in Post;exact Post.
- assert(Room:inputStart+16+k+8<=inputEnd)by(change(1073741840+k+8<=1207959552);lia).
assert(Mapped:sh_memaddrs s(n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change((1073741840+k)mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change(1073741824<=1073741840+k<1207959552) ||
change(1073741840+k<18446744073709551616);lia. }
destruct(YaCJ input k base old(dec_clock s)mid I P W Oracle Host Mapped Room Step)
as(Written&Others&Valid&Host' &Loc).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&Sh&_&_&_&_&_&Oracle').
eapply(IH(len+7-(k+8))ltac:(lia) (k+8)eq_refl mid t
(word_of_bytes false(n2w 0) (YaCD input k(rich_list.COUNT_LIST 8)))).
+lia.
+lia.
+unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+rewrite Oracle';exact Oracle.
+exact Host'.
+rewrite Sh;exact Shared.
+eapply(YaCQ input base k(dec_clock s)mid);try eassumption.
apply(proj1(aligned_add_sub_cor 3 base(n2w k) (conj Align(MOD_0_aligned k 3 K)))).
+exact Run.
Qed.
End Qa0m.

Module Qdd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaK QaG QaZ Qav Qim.
Lemma stores_above(ws:list(word_lab 64))addr m m' floor:
floor<=w2n addr ->mem_stores addr ws ordinaryDomain m=Some m' ->
forall a,w2n a<floor ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m Low E a Below;cbn[mem_stores]in E.
- injection E as<-;reflexivity.
- unfold mem_store in E;destruct(classical_dec(pred_set.IN addr ordinaryDomain))as[inside|];[|discriminate].
destruct(YB5 _ inside)as[_ room];change(w2n addr+8<=33806089704)in room.
assert(Next:floor<=w2n(addr+byte.bytes_in_word)%w).
{ unfold word_add;rewrite w2n_n2w;change(w2n(byte.bytes_in_word:word 64))with 8;rewrite N.mod_small;[lia|change(w2n addr+8<18446744073709551616);lia]. }
rewrite(IH _ _ Next E a Below),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Lemma YrW {F} (s t:state 64 F)e value addr floor:
mapped s ->eval s e=Some(ValWord addr) ->floor<=w2n addr ->
evaluate(Store e value,s)=(None,t) ->forall a,w2n a<floor ->memory t a=memory s a.
Proof.
intros M A Low E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;destruct(eval s value);[|discriminate].
cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection E as<-|discriminate];exact(stores_above _ _ _ _ _ Low W).
Qed.
Lemma YaCS {F} (s t:state 64 F)q floor:
mapped s ->Ya s(strlit "rec")q ->floor<=w2n q ->w2n q+24<=dimword 64 ->
evaluate(Ya8U,s)=(None,t) ->
globals t=globals s/\ forall a,w2n a<floor ->memory t a=memory s a.
Proof.
intros M Q Low Room B.
destruct(Ya4 _ _ _ _ B)as(s1&W0&B1).
destruct(Ya4 _ _ _ _ B1)as(s2&W8&B2).
destruct(Ya4 _ _ _ _ B2)as(s3&W16&B3).
destruct(Ya4 _ _ _ _ B3)as(s4&Top&B4).
destruct(Ya4 _ _ _ _ B4)as(s5&Pos&End).
destruct(Ybj _ _ _ _ W0)as[L1 G1];destruct(Ybj _ _ _ _ W8)as[L2 G2];destruct(Ybj _ _ _ _ W16)as[L3 G3].
assert(Q1:Ya s1(strlit "rec")q)by(unfold Ya;rewrite L1;exact Q).
assert(Q2:Ya s2(strlit "rec")q)by(unfold Ya;rewrite L2;exact Q1).
pose proof(YrW _ _(Var Local(strlit "rec"))_ q floor M Q Low W0)as M0.
pose proof(YQ _ _ _ _ W0 M)as M1.
pose proof(YrW _ _ _ _ _ floor M1(Ybd _ _ _(n2w 8)Q1)ltac:(rewrite Yq by lia;lia)W8)as M8.
pose proof(YrW _ _ _ _ _ floor(YQ _ _ _ _ W8 M1) (Ybd _ _ _(n2w 16)Q2)ltac:(rewrite Yq by lia;lia)W16)as M16.
destruct(YcX _ _ _ _ Top)as(? &_& ->);destruct(YcX _ _ _ _ Pos)as(? &_& ->);destruct(YcX _ _ _ _ End)as(? &_& ->).
cbn[set_var set_locals globals memory];split;[congruence|intros a Below;rewrite M16,M8,M0 by assumption;reflexivity].
Qed.

Definition YaCT {F} hp fp ceiling(s:state 64 F) :=
exists sp,YaL s hp fp sp/\ YbI hp fp sp/\ w2n sp<=ceiling.
Local Opaque Yi evaluate.
Theorem YaCU {F} (s t:state 64 F)hp fp ceiling:
mapped s ->YaCT hp fp ceiling s ->
evaluate(Ya8Z,s)=(None,t) ->
YaCT hp fp ceiling t/\ YOT s t(w2n fp).
Proof.
intros M(sp&Ptrs&Order&Ceiling)E;destruct Ptrs as(H&Fp&Sp).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Be&_).
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
change(Some[ValWord(n2w 24)]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite Ya8a in Look.
destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
match type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
assert(Narg:Ya entry(strlit "n") (n2w 24)).
{ change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YyT _ entry z ret(proj1 M)Narg B)as(old&low&Old&Lower&Above&Room& -> &Mem&Globals).
change(globals entry)with(globals s)in*;rewrite Sp in Old;injection Old as<-;rewrite Fp in Lower;injection Lower as<-.
assert(Ord:w2n fp<=w2n sp)by(unfold YbI in Order;tauto).
specialize(Room Ord);change(w2n(n2w 24:word 64))with 24 in Room.
set(q:=Yp4(n2w 24)sp)in*.
match type of U with evaluate(_,?st)=_=>set(start:=st)in U end.
assert(Q:Ya start(strlit "rec")q)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaCS start u q(w2n fp) (YQ _ _ _ _ B M)Q Above ltac:(pose proof(w2n_lt sp);lia)U)as(G&NoWrite).
split.
- exists q;split.
+unfold YaL;change(globals(YcQ _ _ _))with(globals u);rewrite G;change(globals start)with(globals z);rewrite Globals,!FLOOKUP_UPDATE;auto.
+split;[|lia];unfold YbI in*;destruct Order as(lo&cap&floor&ord&endsp&Ah&Af&As0);repeat split;try assumption;try lia.
unfold q,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64) <<3)%w;rewrite<-align_bitwise_and;apply aligned_align.
- split;[exact Dom|split;[exact Be|]];intros a Below;change(memory u a=memory s a);rewrite NoWrite by assumption;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qdd.

Module Qiw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QaG QaK QfR QbL Qa0K Qa6.
Import option.
Import Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N.
Import SourceSemantics Parameters.
Import Qa0O QaK QaG QaZ Qav Qim Qdd QcD Qag Qa0F.
Definition region {F} (orig s:state 64 F)hp fp ceiling:=
mapped s/\ YaCT hp fp ceiling s/\ YOT orig s(w2n fp).
Definition successful(r:option(result 64)) :=
match r with None|Some panSem.Continue|Some panSem.Break|Some(panSem.Return _)=>True|_=>False end.
Definition YaCV {F} (p:prog 64) :=forall(orig s t:state 64 F)hp fp ceiling r,
region orig s hp fp ceiling ->evaluate(p,s)=(r,t) ->successful r ->region orig t hp fp ceiling.
Lemma region_same {F} (orig s t:state 64 F)hp fp ceiling:
region orig s hp fp ceiling ->memaddrs t=memaddrs s ->be t=be s ->code t=code s ->
memory t=memory s ->globals t=globals s ->region orig t hp fp ceiling.
Proof.
intros([C D] & (sp&Ptr&Ord&Cap) &Dom&Be&Mem)D' Be' C' M G.
unfold region,YaCT,YOT,mapped;split;[split;congruence|split].
- exists sp;unfold YaL in*;rewrite G;auto.
- repeat split;try congruence;intros a A;rewrite M;apply Mem,A.
Qed.
Lemma YaCW {F} (s u t:state 64 F)floor:
YOT s u floor ->YOT u t floor ->YOT s t floor.
Proof. intros(D&B&M) (D' &B' &M');split;[congruence|split;[congruence|intros a A;rewrite M',M by assumption;reflexivity]]. Qed.
Lemma region_read {F} p: @Y3z F p -> @YaCV F p.
Proof.
intros Read orig s t hp fp cap r Pre E _;pose proof(Read _ _ _(proj1(proj1 Pre))E)as MG;unfold Yy in MG;injection MG as M G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);eapply region_same;[exact Pre|exact D|exact B|exact(evaluate_code_invariant _ _ _ _ E)|exact M|exact G].
Qed.
Lemma YaCX {F} : @YaCV F Ya8Z.
Proof.
intros orig s t hp fp cap r(M&Arena&Keep)E ok;destruct r as[res|].
- destruct res;try contradiction;pose proof(YaBd Ya8Z eq_refl _ _ _ E);contradiction.
- destruct(YaCU _ _ _ _ _ M Arena E)as(A&W);split;[exact(YQ _ _ _ _ E M)|split;[exact A|exact(YaCW _ _ _ _ Keep W)]].
Qed.
Lemma region_seq {F} p q: @YaCV F p -> @YaCV F q -> @YaCV F(Seq p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[o u]eqn:A;destruct o;[injection E as<- <-;exact(P _ _ _ _ _ _ _ Pre A ok)|exact(Q _ _ _ _ _ _ _(P _ _ _ _ _ _ _ Pre A Logic.I)E ok)].
Qed.
Lemma region_if {F} g p q: @YaCV F p -> @YaCV F q -> @YaCV F(If g p q).
Proof.
intros P Q orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as<- <-;contradiction];destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YaCY {F} key shape e p: @YaCV F p -> @YaCV F(Dec key shape e p).
Proof.
intros P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:A;injection E as<- <-.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Pre A ok)end.
Qed.
Lemma YaCZ {F} key shape fn args p:
@Y1y F fn -> @YaCV F p -> @YaCV F(DecCall key shape fn args p).
Proof.
intros Read P orig s t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
rewrite(proj1(proj1 Pre))in E;destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:B;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:A;injection E as<- <-.
pose proof(region_read pc(Read _ _ _ _ L)orig(set_locals ls(dec_clock s))z hp fp cap _ Pre B Logic.I)as Post.
match type of A with evaluate(_,?st)=_=>exact(P orig st u hp fp cap o Post A ok)end.
Qed.
Lemma YaCa {F} g p: @YaCV F p -> @YaCV F(While g p).
Proof.
intros P orig s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp fp cap r Pre E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|n fs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[|injection E as<- <-;exact Pre].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;contradiction|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[o u]eqn:A;pose proof(evaluate_clock _ _ _ _ A)as spent;cbn[clock dec_clock set_clock]in spent.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
all:first[injection E as<- <-;exact(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)|apply(IH(clock u)ltac:(lia)u eq_refl t hp fp cap r(P orig(dec_clock s)u hp fp cap _ Pre A Logic.I)E ok)].
Qed.
Ltac validator_effect:=
first[exact YaCX|apply region_read;apply(Yf5 _ Yg5);reflexivity|
apply YaCY;validator_effect|apply region_seq;validator_effect|apply region_if;validator_effect|
apply YaCZ;[exact Ya8q|validator_effect]|
apply YaCa;validator_effect].
Theorem YaCb {F} : @YaCV F(Yh guestFn__rlp_validate_items_body).
Proof. unfold Yh;cbn[guestFn__rlp_validate_items_body body];validator_effect. Qed.
End Qiw.

Module Qa0n.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa0X Q8i QfR QU QZ QaG QaK Qa0 QbL.
Open Scope N_scope.

 
Lemma YaCc mem mem' lo hi top f fs offset:
0<offset<88 ->offset<>8 ->offset<>32 ->hi<=dimword 64 ->
witness_chain mem lo hi top(f::fs) ->
(forall a,a<>(top+n2w offset)%w ->mem' a=mem a) ->
witness_chain mem' lo hi top(f::fs).
Proof.
intros Range Kind Cursor Bound(NZ&L&U&Fields&prev&Link&Rest)Same.
assert(At:forall i,i<88 ->w2n(top+n2w i)%w=w2n top+i)
by(intros i I;apply Yq;lia).
assert(Distinct:forall i,i<88 ->i<>offset -> (top+n2w i)%w<>(top+n2w offset)%w).
{ intros i I D E;apply(f_equal w2n)in E;rewrite !At in E by lia;lia. }
cbn[witness_chain];split;[exact NZ|split;[exact L|split;[exact U|split]]].
- destruct f;cbn[YMl]in*;rewrite Same by(apply Distinct;lia);[exact Fields|].
rewrite(Same(top+n2w 32)%w)by(apply Distinct;lia);exact Fields.
- exists prev;split.
+rewrite Same;[exact Link|intro E;apply(f_equal w2n)in E;rewrite At in E by lia;lia].
+apply(YH9 fs mem mem' (w2n top+88));try assumption;try lia.
intros a H;apply Same;intros ->;rewrite At in H by lia;lia.
Qed.

Definition YaCd:=match snd Ylq with
|If _ _(If _(Dec _ _ _(DecCall _ _ _ _ tail))_) =>tail
|_=>panLang.Skip end.
Definition YaCe(descend:bool) :N:=if descend then 1 else 0.

Theorem YaCf {F} descend(s t:state 64 F)root data size hash lo hi f fs free:
Ya s YbJ root ->
FLOOKUP(locals s) (strlit "r")=Some(panSem.RStruct
[ValWord(n2w(YaCe descend));ValWord data;ValWord size;ValWord hash]) ->
hi<=dimword 64 ->witness_chain(memory s)lo hi root(f::fs) ->
evaluate(YaCd,s)=(None,t) ->
Ya t YbJ root/\ Ya t Ygv(n2w(YaCe descend)) /\
(if descend then Ya t(strlit "cur_p")data/\ Ya t(strlit "cur_n")size
else Ya t(strlit "result")data) /\
globals t=globals s/\ witness_chain(memory t)lo hi root(f::fs) /\
Yon free(f::fs) (YaCe descend)<Yon free(f::fs)2.
Proof.
intros Top R Bound Chain E;unfold YaCd in E.
cbv[Ylq snd QT.Yh Ast.guestFn__decode_witness_node_body body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite R in E.
destruct descend;cbn[YaCe]in*.
all:destruct(Ya4 _ _ _ _ E)as(u&Store&Assigns).
all:assert(Address:=Ybd s YbJ root(n2w 80)Top);unfold increment,YbJ in Address.
- assert(V:eval s(RField 3(Var Local(strlit "r")))=Some(ValWord hash))by(cbn[eval];rewrite R;reflexivity).
destruct(YbH _ _ _ _ _ _ Address V Store)as(_&_&Same).
destruct(Ybj _ _ _ _ Store)as[L G].
destruct(Ya4 _ _ _ _ Assigns)as(v&SetP&Rest).
destruct(Ya4 _ _ _ _ Rest)as(z&SetN&SetMode).
destruct(YcX _ _ _ _ SetP)as(p&P& ->).
cbn[eval]in P;rewrite L,R in P;injection P as<-.
destruct(YcX _ _ _ _ SetN)as(n&N0& ->).
cbn[eval set_var set_locals locals]in N0;rewrite FLOOKUP_UPDATE,L,R in N0;injection N0 as<-.
destruct(YcX _ _ _ _ SetMode)as(m& [= <-] & ->).
unfold Ya,YbJ,Ygv in*;cbn[set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE,L;repeat first[assumption|reflexivity|match goal with|- _/\ _=>split end];try assumption;try reflexivity;
try(eapply YaCc;[| | |exact Bound|exact Chain|exact Same];lia);
unfold Yon;lia.
- destruct(YbH s _ _(Const(n2w 0))_(n2w 0)Address eq_refl Store)as(_&_&Same).
destruct(Ybj _ _ _ _ Store)as[L G].
destruct(Ya4 _ _ _ _ Assigns)as(v&SetResult&SetMode).
destruct(YcX _ _ _ _ SetResult)as(p&P& ->).
cbn[eval]in P;rewrite L,R in P;injection P as<-.
destruct(YcX _ _ _ _ SetMode)as(m& [= <-] & ->).
unfold Ya,YbJ,Ygv in*;cbn[set_var set_locals locals globals memory];
rewrite !FLOOKUP_UPDATE,L;repeat first[assumption|reflexivity|match goal with|- _/\ _=>split end];try assumption;try reflexivity;
try(eapply YaCc;[| | |exact Bound|exact Chain|exact Same];lia);
unfold Yon;lia.
Qed.
End Qa0n.

Module Qa0o.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa0X Q8i QfR QU QZ QaG QaK Qa0 QbL.
Open Scope N_scope.

Import asm.


Definition YaCg:=match snd Ylq with
|If _ _(If _ _(If _ _(Dec _ _ _(Seq _(If _ _
(Dec _ _ _(Dec _ _ _(Seq _(Seq _ next)))))))))=>next
|_=>panLang.Skip end.

Lemma YaCh mem mem' root lo hi slot fs:
hi<=dimword 64 ->slot<15 ->witness_chain mem lo hi root(BranchFrame slot::fs) ->
mem' (root+n2w 32)%w=panSem.Word(n2w(slot+1)) ->
(forall x,x<>(root+n2w 32)%w ->mem' x=mem x) ->
witness_chain mem' lo hi root(BranchFrame(slot+1)::fs).
Proof.
intros Cap I(NZ&L&U& (_&Kind&_) &prev&Link&Rest)Written Other.
assert(At:forall i,i<88 ->w2n(root+n2w i)%w=w2n root+i)
by(intros i LT;apply Yq;lia).
cbn[witness_chain YMl];split;[exact NZ|split;[exact L|split;[exact U|split]]].
- split;[lia|split;[|exact Written]]. rewrite Other;[exact Kind|].
intro E;apply(f_equal w2n)in E;rewrite !At in E by lia;lia.
- exists prev;split.
+rewrite Other;[exact Link|intro E;apply(f_equal w2n)in E;rewrite At in E by lia;lia].
+apply(YH9 fs mem mem' (w2n root+88));auto;try lia.
intros a A;apply Other;intros ->;rewrite At in A by lia;lia.
Qed.

Theorem YaCi {F} (s t:state 64 F)root lo hi slot fs free:
slot<15 ->Ya s YbJ root ->Ya s(strlit "i") (n2w slot) ->
hi<=dimword 64 ->witness_chain(memory s)lo hi root(BranchFrame slot::fs) ->
evaluate(YaCg,s)=(None,t) ->
Ya t YbJ root/\ Ya t(strlit "slot") (n2w(slot+1)) /\
Ya t Ygv(n2w 2) /\ globals t=globals s/\
witness_chain(memory t)lo hi root(BranchFrame(slot+1)::fs) /\
Yon free(BranchFrame(slot+1)::fs)2<Yon free(BranchFrame slot::fs)0.
Proof.
intros Small Top Index Cap Chain Run.
destruct(Ya4 _ _ _ _ Run)as(u&Inc&Test).
destruct(YcX _ _ _ _ Inc)as(i&I& ->).
pose proof(Ybd s _ _(n2w 1)Index)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in I;injection I as<-.
set(u:=set_var(strlit "i") (ValWord(n2w(slot+1)))s)in*.
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
assert(IU:Ya u(strlit "i") (n2w(slot+1))).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite IU in Test;cbn[ValWord word_cmp]in Test.
assert(Cmp:word_lt(n2w(slot+1):word 64) (n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1)mod 18446744073709551616)=false/\
(slot+1)mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Cmp in Test.
destruct(Ya4 _ _ _ _ Test)as(v&Store&Assigns).
assert(TU:Ya u YbJ root).
{ unfold u,Ya,YbJ;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
pose proof(Ybd u _ _(n2w 32)TU)as Addr;unfold increment,YbJ in Addr.
destruct(YbH u v _(Var Local(strlit "i"))_ _ Addr IU Store)as(_&W&Other).
pose proof(YaCh(memory u) (memory v)root lo hi slot fs Cap Small Chain W Other)as New.
destruct(Ybj _ _ _ _ Store)as(L&G).
destruct(Ya4 _ _ _ _ Assigns)as(z&S&M).
assert(IV:Ya v(strlit "i") (n2w(slot+1)))by(unfold Ya;rewrite L;exact IU).
pose proof(YN4 _ _ _ _ _ IV S)as ->.
destruct(YcX _ _ _ _ M)as(m& [= <-] & ->).
unfold Ya,Ygv,YbJ in*;cbn[set_var set_locals locals globals memory];rewrite !FLOOKUP_UPDATE,L;
repeat first[assumption|reflexivity|match goal with|- _/\ _=>split end].
apply Ya9z,Small.
Qed.
End Qa0o.

Module Qa0p.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa0X Q8i QfR QU QZ QaG QaK Qa0 QbL.
Open Scope N_scope.

Import asm.


Import Qa0n Qa0o Qe5 Qak.

Import Qdd Qav Qim QaZ Qa0O QaD QQ QU5.

Lemma YaCj {F} (s t:state 64 F)q after finish top:
Ya s(strlit "rec")q ->Ya s(strlit "after")after ->
Ya s(strlit "end")finish ->Ya s YbJ top ->
w2n q+24<=dimword 64 ->evaluate(Ya8U,s)=(None,t) ->
forall a,w2n a<w2n q \/w2n q+24<=w2n a ->memory t a=memory s a.
Proof.
intros Q A Fin Top Room B.
destruct(Ya4 _ _ _ _ B)as(s1&W0&B1).
destruct(Ya4 _ _ _ _ B1)as(s2&W8&B2).
destruct(Ya4 _ _ _ _ B2)as(s3&W16&B3).
destruct(Ya4 _ _ _ _ B3)as(s4&SetT&B4).
destruct(Ya4 _ _ _ _ B4)as(s5&SetP&SetE).
destruct(Ybj _ _ _ _ W0)as[L1 _].
destruct(Ybj _ _ _ _ W8)as[L2 _].
assert(Q1:Ya s1(strlit "rec")q)by(unfold Ya;rewrite L1;exact Q).
assert(Q2:Ya s2(strlit "rec")q)by(unfold Ya;rewrite L2,L1;exact Q).
assert(F1:Ya s1(strlit "end")finish)by(unfold Ya;rewrite L1;exact Fin).
assert(T2:Ya s2 YbJ top)by(unfold Ya;rewrite L2,L1;exact Top).
destruct(YbH s s1(local_word "rec") (local_word "after")_ _ Q A W0)as(_&_&M0).
destruct(YbH s1 s2 _(local_word "end")_ _(Ybd _ _ _(n2w 8)Q1)F1 W8)as(_&_&M8).
destruct(YbH s2 s3 _(local_word "top")_ _(Ybd _ _ _(n2w 16)Q2)T2 W16)as(_&_&M16).
destruct(YcX _ _ _ _ SetT)as(? &_& ->).
destruct(YcX _ _ _ _ SetP)as(? &_& ->).
destruct(YcX _ _ _ _ SetE)as(? &_& ->).
intros a Outside;cbn[set_var set_locals memory].
rewrite M16,M8,M0;try reflexivity;intros ->;rewrite ?Yq in Outside by lia;lia.
Qed.

Theorem YaCk {F} (s t:state 64 F)hp fp ceiling after finish top:
mapped s ->YaCT hp fp ceiling s ->
Ya s(strlit "after")after ->Ya s(strlit "end")finish ->Ya s YbJ top ->
evaluate(Ya8Z,s)=(None,t) ->
YaCT hp fp ceiling t/\ YOT s t(w2n fp) /\
forall a,ceiling<=w2n a ->memory t a=memory s a.
Proof.
intros M Arena A Fini Top E.
destruct(YaCU _ _ _ _ _ M Arena E)as[Post Below];split;[exact Post|split;[exact Below|]].
destruct Arena as(sp& [Hp[Fp Sp]] &Order&Ceiling).
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&b&ls&sh&ret&z&u&Args&Look&B&U& ->).
change(Some[ValWord(n2w 24)]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite Ya8a in Look.
destruct(_&&_)%bool;[injection Look as<- <- <-|discriminate Look].
match type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
assert(Narg:Ya entry(strlit "n") (n2w 24)).
{ change(FLOOKUP(FEMPTY|+ (strlit "n",ValWord(n2w 24:word 64))) (strlit "n")=Some(ValWord(n2w 24:word 64)));rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(YyT _ entry z ret(proj1 M)Narg B)as(old&low&Old&Lower&Above&Room& -> &Mem&Globals).
change(globals entry)with(globals s)in*;rewrite Sp in Old;injection Old as<-;rewrite Fp in Lower;injection Lower as<-.
specialize(Room ltac:(unfold YbI in Order;tauto));change(w2n(n2w 24:word 64))with 24 in Room.
set(q:=Yp4(n2w 24)sp)in*.
match type of U with evaluate(_,?st)=_=>set(start:=st)in U end.
assert(Pre:Ya start(strlit "rec")q/\ Ya start(strlit "after")after/\
Ya start(strlit "end")finish/\ Ya start YbJ top).
{ unfold start,Ya,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pre as(Q&A' &F' &T').
pose proof(w2n_lt sp).
intros a X;change(memory u a=memory s a).
rewrite(YaCj start u q after finish top Q A' F' T' ltac:(lia)U a ltac:(right;lia)).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qa0p.

Module QKJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qa0X Q8i QfR QU QZ QaG QaK Qa0 QbL.
Open Scope N_scope.

Import asm.


Import Qa0n Qa0o Qak.

Import Qav Qim QaZ Qa0O QaD QQ QU5.

Import QN QT Qa0p Qiw Qa0Q Qa0P Qa0R Qa0H Qe5 QcD Qag Qa0F Qxq Qdd QdY.
Import panProps.

Definition Yu2 {F} (s t:state 64 F)ceiling:=
forall a,ceiling<=w2n a ->memory t a=memory s a.
Local Opaque evaluate Yi.

Lemma YaCl {F} (s t:state 64 F)hp fp ceiling top finish:
mapped s ->YaCT hp fp ceiling s ->
Ya s YbJ top ->Ya s(strlit "end")finish ->
evaluate(Ya8r,s)=(None,t) ->Yu2 s t ceiling.
Proof.
intros M Arena Top End E;rewrite Ya8u in E.
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&b&ls&sh&h&z&u&Args&Look&B&U& ->).
rewrite(proj1 M)in Look.
pose proof(Ya8q _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as Keep.
unfold Yy in Keep;injection Keep as Mem G.
set(s1:=set_var(strlit "h")h(set_locals(locals s)z))in*.
destruct(YdU _ _ _ _ _ _ U)as(payload&v&Vp&V& ->).
set(s2:=set_var(strlit "payload")payload s1)in*.
destruct(YdU _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
destruct(YAX _ _ _ _ Va)as(a&bword&_&_& ->).
set(s3:=set_var(strlit "after") (ValWord(a+bword)%w)s2)in*.
assert(M3:mapped s3)by(eapply(YQ _ _ _ _ B);exact M).
assert(A3:YaCT hp fp ceiling s3).
{ destruct Arena as(sp&Ptr&Order&Cap);exists sp;split;[|auto].
change(YaL z hp fp sp);unfold YaL;rewrite G;exact Ptr. }
assert(Loc:Ya s3 YbJ top/\ Ya s3(strlit "end")finish/\
Ya s3(strlit "after") (a+bword)%w).
{ unfold Ya,s3,s2,s1,YbJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(T3&F3&After).
rewrite(evaluate_eqn Ya8c)in Y;cbn[Ya8c evaluate_body]in Y.
destruct(eval s3 _)as[[[w]| | ]|];try discriminate Y.
intros x High;change(memory y x=memory s x).
destruct(negb _).
- destruct(YaCk s3 y hp fp ceiling _ _ _ M3 A3 After F3 T3 Y)as(_&_&H).
rewrite H by assumption;exact(f_equal(fun m=>m x)Mem).
- destruct(YcX _ _ _ _ Y)as(? &_& ->);exact(f_equal(fun m=>m x)Mem).
Qed.

Lemma YaCm {F} (s t:state 64 F)hp fp ceiling base limit pos finish top floor ends:
mapped s ->YaCT hp fp ceiling s ->YBj s base limit pos finish top floor ends ->
evaluate(snd Yul,s)=(None,t) ->Yu2 s t ceiling.
Proof.
intros M A(P&End&Top&_)E;rewrite Ya8x,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| | ]|];try discriminate E.
destruct(negb _).
- assert(R:@Y3z F Ya7C)by(apply(Yf5 _ Yg5);reflexivity).
pose proof(R _ _ _(proj1 M)E)as Eq;unfold Yy in Eq;injection Eq as Mem G.
intros x _;now rewrite Mem.
- exact(YaCl s t hp fp ceiling top finish M A Top End E).
Qed.

Theorem YaCn {F} (s t:state 64 F)hp fp ceiling base limit n:
mapped s ->YaCT hp fp ceiling s ->Ya7A base limit s n ->
evaluate(While(fst Yul) (snd Yul),s)=(None,t) ->Yu2 s t ceiling.
Proof.
revert s t;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s t M Arena Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(fst Yul))as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Go;[|injection Run as<-;intros x _;reflexivity].
destruct Inv as[[Stop _]|(pos&finish&top&floor&ends&Live& ->)].
{ rewrite Ya90 in G;cbn[eval local_word]in G;rewrite Stop in G;
change(Some(ValWord(n2w 0:word 64))=Some(ValWord w))in G;injection G as<-;discriminate Go. }
destruct(clock s=?0);[discriminate Run|].
destruct(evaluate(snd Yul,dec_clock s))as[[r|]u]eqn:E.
- destruct r;try discriminate Run.
+exfalso;exact(break_free_sound(snd Yul)eq_refl(dec_clock s)u E).
+exfalso;exact(Ya8w(snd Yul)eq_refl(dec_clock s)u E).
- destruct(Ya8y(dec_clock s)u base limit pos finish top floor ends M Live E)as(m&smaller&next).
assert(Eff:@YaCV F(snd Yul)).
{ cbv[Yul snd QT.Yh Ast.guestFn__rlp_validate_items_body body];validator_effect. }
assert(Start:region s(dec_clock s)hp fp ceiling)by(split;[exact M|split;[exact Arena|repeat split;reflexivity]]).
destruct(Eff _ _ _ _ _ _ _ Start E Logic.I)as(Mu&Au&Below).
pose proof(YaCm(dec_clock s)u hp fp ceiling base limit pos finish top floor ends M Arena Live E)as Prior.
intros x X;rewrite(IH _ smaller u t Mu Au next Run x X);exact(Prior x X).
Qed.
Lemma YaCo {F} p:falls_without_continue p=true ->
forall(s t:state 64 F)v,evaluate(p,s)<>(Some(panSem.Return v),t).
Proof.
induction p;intros ok st t vret E;try discriminate ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u]eqn:B;injection E as ->_;exact(IHp ok _ _ vret B).
- destruct(eval st e);[destruct(is_valid_value _ _ _ _)|];discriminate E.
- destruct(eval st e)as[[[w]|fs|nm fs]|], (eval st e0);try discriminate E;destruct(mem_stores _ _ _ _);discriminate E.
- apply Bool.andb_true_iff in ok as[A B];destruct(evaluate(p1,st))as[[r|]u]eqn:U.
+injection E as -> ->;exact(IHp1 A _ _ vret U).
+exact(IHp2 B _ _ vret E).
- apply Bool.andb_true_iff in ok as[A B];destruct(eval st e)as[[[w]|fs|nm fs]|];try discriminate E.
destruct(negb _);[exact(IHp1 A _ _ vret E)|exact(IHp2 B _ _ vret E)].
- destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r z]eqn:U;injection E as ->_;exact(IHp ok _ _ vret U).
Qed.

Lemma YaCp {F} g p:falls_without_continue p=true ->
forall(s t:state 64 F)v,evaluate(While g p,s)<>(Some(panSem.Return v),t).
Proof.
intros Shape s;remember(clock s)as n;revert s Heqn;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s ->t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[r u]eqn:B.
assert(Small:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;lia).
destruct r as[r|];[destruct r|];try discriminate E;try exact(IH _ Small u eq_refl t v E).
injection E as -> ->;exact(YaCo p Shape _ _ _ B).
Qed.

Theorem YaCq {F} (s t:state 64 F)hp fp ceiling value:
mapped s ->YaCT hp fp ceiling s ->
evaluate(QT.Yh Ast.guestFn__rlp_validate_items_body,s)=(Some(panSem.Return value),t) ->
Yu2 s t ceiling.
Proof.
intros M Arena E;rewrite Ya9R in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&u& [= <-] &B1& ->).
destruct(returned_decl _ _ _ _ _ _ _ B1)as(pos&v&P&B2& ->).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(finish&y&End&B3& ->).
destruct(YAX _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(one&z& [= <-] &Z& ->).
match type of Z with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=YrB base(base+len)%w).
assert(off:YrB base base=0)by(unfold YrB;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:Ya7A base limit entry(Ya79 base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold YBj,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Z;cbn[evaluate_body]in Z;rewrite fix_clock_evaluate in Z.
destruct(evaluate(While(fst Yul) (snd Yul),entry))as[[r|]final]eqn:Loop.
- injection Z as -> ->;exfalso;exact(YaCp _(snd Yul)eq_refl _ _ _ Loop).
- rewrite evaluate_eqn in Z;cbn[evaluate_body eval]in Z;destruct(_<=?_) ;[injection Z as _<-|discriminate Z].
exact(YaCn entry final hp fp ceiling base limit _ M Arena ranked Loop).
Qed.
End QKJ.

Module Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition normal_or_return(r:option(result 64)) :=
match r with None|Some(panSem.Return _)=>True|_=>False end.

Lemma YbC {F} f args(s t:state 64 F)r:
evaluate(Call(Some(None,None))f args,s)=(r,t) ->normal_or_return r ->
exists vs p ls rt v u,extra.OPT_MMAP(eval s)args=Some vs/\
lookup_code(code s)f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
r=None/\ t=set_locals(locals s)u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;
[destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L|];try(intros[= <- <-];contradiction).
destruct(clock s=?0);[intros[= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[z|]u]eqn:E;[destruct z|];try(intros[= <- <-];contradiction).
destruct(negb _);[intros[= <- <-];contradiction|intros[= <- <-]_;eauto 12].
Qed.

Definition YaCr eid key fn args:prog 64:=
Seq(Call(Some(None,None))fn args) (Raise eid(Var Local key)).
Lemma YaCs {F} eid key fn args(s t:state 64 F)r:
evaluate(YaCr eid key fn args,s)=(r,t) ->normal_or_return r ->False.
Proof.
unfold YaCr;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Call _ _ _,s))as[[z|]u]eqn:E.
- intros[= <- <-]Good;destruct(YbC _ _ _ _ _ E Good)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate.
- rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval u(Var Local key));try(intros[= <- <-];contradiction).
destruct(_&&_)%bool;intros[= <- <-];contradiction.
Qed.

Lemma YaCt {F} f args eid key fn cleanup(s t:state 64 F)r:
evaluate(Call(Some(None,Some(eid,(key,YaCr eid key fn cleanup))))f args,s)=(r,t) ->
normal_or_return r ->
exists vs p ls rt v u,extra.OPT_MMAP(eval s)args=Some vs/\
lookup_code(code s)f vs=Some(p,(ls,rt)) /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
r=None/\ t=set_locals(locals s)u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;
[destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L|];try(intros[= <- <-];contradiction).
destruct(clock s=?0);[intros[= <- <-];contradiction|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[z|]u]eqn:E;[destruct z|];try(intros[= <- <-];contradiction).
- destruct(negb _);[intros[= <- <-];contradiction|intros[= <- <-]_;eauto 12].
- destruct(bool_decide _);[destruct(FLOOKUP _ _) |];try(intros[= <- <-];contradiction).
destruct(_&&_)%bool;[intros H G;exfalso;eapply YaCs;eassumption|intros[= <- <-];contradiction].
Qed.

Lemma Ydq {F} (p q:prog 64) (s t:state 64 F)v:
(forall(a b:state 64 F)w,evaluate(p,a)<>(Some(panSem.Return w),b)) ->
evaluate(Seq p q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(p,s)=(None,u) /\ evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros No E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:P;[injection E as -> ->;exfalso;exact(No _ _ _ P)|eauto].
Qed.
Lemma mark_lookup:FLOOKUP Yi(strlit "scratch_mark")=
Some([],(Yh guestFn_scratch_mark,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma release_lookup:FLOOKUP Yi(strlit "scratch_release")=
Some([(strlit "m",One)],(Yh guestFn_scratch_release,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma validate_lookup:FLOOKUP Yi(strlit "_rlp_validate_items_body")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn__rlp_validate_items_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma mark_result {F} pc ls rt(s t:state 64 F)sp v:
lookup_code Yi(strlit "scratch_mark") []=Some(pc,(ls,rt)) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
v=ValWord sp/\ t=empty_locals(set_locals ls(dec_clock s)).
Proof.
unfold lookup_code;rewrite mark_lookup;destruct(_&&_)%bool;[intros[= <- <- <-]P E|discriminate].
rewrite evaluate_eqn in E;cbn[Yh guestFn_scratch_mark body evaluate_body eval set_locals dec_clock set_clock globals]in E;rewrite P in E.
destruct(_<=?_)eqn:Ok;[injection E as<- <-;auto|discriminate E].
Qed.
Lemma YaCu {F} pc ls rt(s t:state 64 F)sp v:
lookup_code Yi(strlit "scratch_release") [ValWord sp]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s|+ (strlit "scratch_ptr",ValWord sp) /\ memory t=memory s.
Proof.
unfold lookup_code;rewrite release_lookup;destruct(_&&_)%bool;[intros[= <- <- <-]E|discriminate].
unfold Yh in E;cbn[guestFn_scratch_release body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body]in E.
match type of E with context[eval ?entry ?ex]=>assert(V:eval entry ex=Some(ValWord sp))by(change(FLOOKUP(FEMPTY|+ (strlit "m",ValWord sp)) (strlit "m")=Some(ValWord sp));rewrite FLOOKUP_UPDATE;reflexivity);rewrite V in E end.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_);[injection E as<- <-;auto|discriminate E].
Qed.

Lemma Ypb {F} (s t:state 64 F)v:
evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return v),t) ->t=empty_locals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(_<=?_);[intros[=_<-];reflexivity|discriminate]. Qed.

Definition YaCv {F} (s t:state 64 F)hp fp sp:=
YaL t hp fp sp/\ YOT s t(w2n fp) /\ Yu2 s t(w2n sp).

Theorem YaCw {F} (s t:state 64 F)hp fp sp v:
mapped s ->YaL s hp fp sp ->YbI hp fp sp ->
evaluate(Yh guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->
YaCv s t hp fp sp.
Proof.
intros M Ptr Ord E;destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Endian&_).
unfold Yh in E;cbn[guestFn_rlp_validate_items body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite(proj1 M)in L.
destruct(mark_result pc ls rt s z sp mark L(proj2(proj2 Ptr))Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero&y& [= <-] &Body& ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set(start:=entry)in*;set(h:=handler)in*end.
assert(No:forall(a b:state 64 F)v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YaCt _ _ _ _ _ _ a b _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ No Body)as(middle&Hand&Tail).
destruct(YaCt _ _ _ _ _ _ start middle _ Hand I)as(vs&body0&ls0&sh&result0&parsed&A&L0&Run&_& ->).
assert(C:code start=Yi)by exact(proj1 M).
unfold lookup_code in L0;rewrite C,validate_lookup in L0;destruct(_&&_)%bool;[injection L0 as<- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>set(input:=entry)in*end.
assert(Arena:YaCT hp fp(w2n sp)input)by(exists sp;split;[exact Ptr|split;[exact Ord|lia]]).
assert(R:region s input hp fp(w2n sp))by(split;[exact M|split;[exact Arena|repeat split;reflexivity]]).
destruct(YaCb s input parsed hp fp _ _ R Run I)as(Mp& (temp&Pp&_&_) &Lower).
pose proof(YaCq input parsed hp fp _ _ M Arena Run)as Upper.
assert(NoR:forall(a b:state 64 F)v,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YbC _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbC _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya start(strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn[extra.OPT_MMAP eval set_locals locals]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_locals code]in Look;rewrite(proj1 Mp)in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
pose proof(Ypb _ _ _ Finish)as Final. subst y.
unfold YaCv;split.
- change(YaL done0 hp fp sp);destruct Pp as(H&P&_);unfold YaL;rewrite G,!FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
- split;[split;[exact Dom|split;[exact Endian|]]|];intros a Bound;change(memory done0 a=memory s a);rewrite Mem;[apply(proj2(proj2 Lower))|apply Upper];exact Bound.
Qed.
End Qay.

Module QLz.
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
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Definition YaCx:=Yh guestFn_sha256_block.
Lemma YaCy:FLOOKUP Yi(strlit "sha256_block") =
Some([(strlit "stp",One);(strlit "blk",One)],(YaCx,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Definition YaCz:=Op Add[Var Local(strlit "blk");panLang.Const(n2w 0)] :exp 64.
Lemma YaD0 {F} (s:state 64 F)k a b:eval s a=None ->eval s(panLang.Shift k a b)=None.
Proof. intro E;cbn[eval];rewrite E;reflexivity. Qed.
Lemma YaD1 {F} (s t:state 64 F)w value:
memaddrs s=ordinaryDomain ->Ya s(strlit "blk")w ->
evaluate(YaCx,s)=(Some(panSem.Return value),t) ->YIa w.
Proof.
intros D W E;destruct(Classical_Prop.classic(YIa w))as[H|bad];[exact H|exfalso].
assert(Addr:eval s YaCz=Some(ValWord w)).
{ cbn[YaCz eval extra.OPT_MMAP];rewrite W;
change(Some(ValWord(w+(n2w 0+n2w 0))%w)=Some(ValWord w));rewrite !(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ya5n true s YaCz w D Addr bad)as No.
change(eval s(LoadByte YaCz)=None)in No.
assert(ShiftFail:eval s(panLang.Shift ast.Lsl(LoadByte YaCz) (panLang.Const(n2w 24)))=None)
by(apply YaD0,No).
unfold YaCx,Yh in E;cbn[guestFn_sha256_block body]in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
match type of E with context[eval s(Op ?op ?args)] =>
assert(Failed:eval s(Op op args)=None)by
(eapply Ya5o;[left;reflexivity|exact ShiftFail]);rewrite Failed in E;discriminate E end.
Qed.

Lemma YaD2 {F} (s t:state 64 F)stp addr w:mapped s ->eval s addr=Some(ValWord w) ->
evaluate(discard "sha256_block" [stp;addr],s)=(None,t) ->YIa w.
Proof.
intros M V E;unfold discard in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite V in E;destruct(eval s stp);try discriminate E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),YaCy in E;destruct(_&&_)%bool;[|discriminate E].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
match type of E with context[evaluate(YaCx,?entry)] =>
destruct(evaluate(YaCx,entry))as[[exit|]u]eqn:B;[destruct exit|];try discriminate E;
exact(YaD1 entry u w _(proj2 M)eq_refl B)end.
Qed.
End QLz.
