From Candidate Require Import ProofBatch0022 ProofBatch0006 ProofBatch0005 ProofBatch0000 ProofBatch0009 ProofBatch0014 ProofBatch0015 ProofBatch0016 ProofBatch0011 ProofBatch0026 ProofBatch0028 ProofBatch0004 ProofBatch0007 ProofBatch0023 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0024 ProofBatch0017 ProofBatch0003 ProofBatch0018 ProofBatch0031 ProofBatch0001 ProofBatch0030 ProofBatch0025 ProofBatch0032 ProofBatch0035 ProofBatch0033 ProofBatch0034 ProofBatch0013 ProofBatch0038 ProofBatch0036 ProofBatch0037 ProofBatch0012 ProofBatch0019 ProofBatch0021 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module Q9M.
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
Import Qbt QeS Qae.
Import Qat QaM QcE.
Lemma Yktw {F} root(start s t:state 64 F)key sh fn args q ret vs pc ls rt val mid:
reached root start(DecCall key sh fn args q)s ->
evaluate(DecCall key sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
reached root start q(set_var key val(set_locals(locals s)mid)).
Proof.
intros R E A L B;destruct(YAU _ _ _ _ _ _ _ _ _ _ R E)as(vs2 & p2 & ls2 & rt2 & v2 & z & last & A2 & L2 & _ & B2 & Site & _).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-;exact Site.
Qed.
Lemma YkrI {F} root(start s t:state 64 F)fn args q ret vs pc ls rt value mid:
reached root start(Seq(Call(Some(None,None))fn args)q)s ->
evaluate(Seq(Call(Some(None,None))fn args)q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
reached root start q(set_locals(locals s)mid).
Proof.
intros R E A L B;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
set(call:=Call(Some(None,None))fn args)in *;destruct(evaluate(call,s))as[[r|]u]eqn:Run.
{ injection E as -> <-;exfalso;exact(Yih call eq_refl _ _ _ Run). }
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs2 & pc2 & ls2 & sh2 & v2 & z & A2 & L2 & B2 & _ & ->).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-.
eapply reached_child;[exact R|apply seq_right_run;exact Run].
Qed.
End Q9M.

Module Qrv.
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
Import Qbt QaM QeS Qae Qat.
Definition YjGm:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)].
Definition YdGB:=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]
(Seq YjGm(Dec(strlit "frame")One(Const(n2w 0))YdI)).
Example message_setup_shape:Ybe=Seq Skip YdGB.
Proof. reflexivity. Qed.
Local Opaque YdI guestAst Yi evaluate.
Lemma Yh3U {F} (s z:state 64 F)base pc ls sh value :
code s=Yi ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 96)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+96<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
forall j,j<12 ->memory z(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C L A Room Clear;unfold lookup_code in L;rewrite C,YX1 in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros j J;refine(YbBu 96 _ z base value ltac:(vm_compute;reflexivity)eq_refl _ _ A Room Clear j J).
all:unfold Ya;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 96)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import Q9M.
Theorem YjG5 {F} (s t:state 64 F)base ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n Yy ->aligned 3 base ->
evaluate(Ybe,s)=(Some(panSem.Return ret),t) ->
exists(route last:state 64 F),reached Ybe s YdI route /\Ya route(strlit "out")base /\Yj route base 80=panSem.Word(n2w 0) /\
Yj route base 88=panSem.Word(n2w 0) /\w2n base+96<=w2n Yy /\
code route=Yi /\evaluate(YdI,route)=(Some(panSem.Return ret),last) /\memory last=memory t.
Proof.
intros C Hp Lim Align E;assert(Ar:reached Ybe s YdGB s)by(rewrite message_setup_shape;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite message_setup_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & p & ls & rt & val & u & v & Args & Look & Body & Rest & ->).
pose proof(Yktw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ar E Args Look Body)as AllocReach.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ Body)as Cu.
apply(YdK _ _(n2w 96)_)in Body;[|exact C|unfold Ya;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 96:word 64)))(strlit "n")=Some(ValWord(n2w 96)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Body as(hp & At & Reserve & Ceiling & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in At;rewrite Hp in At;injection At as <-.
pose proof(Reserve Lim)as Fits;change(w2n(n2w 96:word 64))with 96 in Fits.
assert(Room:w2n base+96<=dimword 64)by(pose proof(w2n_lt Yy);lia).
set(nd:=set_var _ _ _)in Rest;destruct(Yp5 _ _ _ _ _ _ Rest)as(vs & pc & ls & sh & value & z & Args & L & Clear & Tail).
pose proof(YkrI _ _ _ _ _ _ _ _ _ _ _ _ _ _ AllocReach Rest Args L Clear)as BeforeFrame.
cbn[extra.OPT_MMAP eval]in Args;unfold nd in Args;cbn[set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
assert(Cn:code nd=Yi)by(unfold nd;cbn[set_var set_locals code];rewrite Cu;exact C).
pose proof(Yh3U nd z base pc ls sh value Cn L Align Room Clear)as Words.
rewrite evaluate_eqn in Tail;cbn[evaluate_body eval shape_of]in Tail.
lazymatch type of Tail with context[evaluate(YdI,?st)]=>set(route:=st)in * end.
destruct(evaluate(YdI,route))as[r last]eqn:R;destruct(bool_decide _)in Tail;[injection Tail as -> <-|discriminate Tail].
exists route,last;split;[eapply reached_child;[exact BeforeFrame|apply dec_run;reflexivity]|]. split;[unfold route,nd,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Words 10 ltac:(vm_compute;reflexivity))|split;[exact(Words 11 ltac:(vm_compute;reflexivity))|split;[lia|split;[|auto]]]].
change(code z=Yi);exact(eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cn).
Qed.
End Qrv.

Module QMi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Section Observer.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YWD root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(YaE observe writer_family)(functions guestAst)=true.
Theorem Yarf:Yf4 start ->YhO root=true ->
forall p s,reached root start p s ->observe p=true ->lower<=clock s ->Yf4 s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:(YhO p=true /\(lower<=clock s ->Yf4 s)) \/(excludes_site observe writer_family p=true)).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+ destruct(Yb0u _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(Ygvs root start lower Code Base Releases _ _ _ _ Path(conj Safe Range)H)].
* right;destruct Writer as(f & args & ls & sh & W & _ & Enter & _).
exact(Yeh observe writer_family Table _ _ _ _ _ _ C Enter(writer_allowed f W)).
+ right;exact(YDk observe writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaT observe writer_family Table p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Observer.
Definition Yc0l(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example output_allocation_exclusion:forallb(YaE Yc0l writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_init_exclusion:forallb(YaE Yc0l Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlfZ {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Yc0l p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT Yc0l Yjl output_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel Yc0l output_allocation_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.

Import SourceSemantics.
Import Qa8 QY Qaa.
Import HostMemory.
Local Transparent Yi.
Local Opaque guestAst evaluate.
End QMi.

Module QaVQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qtq QaUi QaXB QawD QAb.
Definition Yajr(p:word64)(size:N)(q:word64)(len:N):Prop:=
w2n p+size<=w2n q \/w2n q+len<=w2n p.
Definition after_workspace(st pad p:word64):Prop:=
w2n st+200<=w2n p /\w2n pad+136<=w2n p.
Theorem YkbN {F} (s:state 64 F)node hp st pad:
let child:=YmR(memory s)node in let len:=length_at(memory s)node in
let value:=theWord(memory s(node+n2w 160)%w)in let vlen:=theWord(memory s(node+n2w 168)%w)in
let ptr:=byte_align value in
mapped s ->sourceBase<=w2n node ->aligned 3 node ->w2n node+176<=w2n hp ->w2n hp<=w2n Yy ->
aligned 3 st ->aligned 3 pad ->after_workspace st pad node ->memory s node=panSem.Word(n2w 3) ->
w2n vlen<=heapEnd ->
((n2w 0<+vlen)%w=true ->memaddrs s ptr /\w2n ptr+8<=w2n hp /\after_workspace st pad ptr /\Yajr ptr 8 node 176) ->
(forall i,i<16 ->child i<>n2w 0 ->w2n(child i)+32<=w2n hp /\after_workspace st pad(child i) /\Yajr(child i)32 node 176) ->
(forall i,i<16 ->YX5(child i)(tag_at(memory s)node i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)<=heapEnd /\
(forall j,j<16 ->child j<>n2w 0 ->child i=child j \/Yajr(child i)32(child j)32) /\
((n2w 0<+vlen)%w=true ->Yajr ptr 8(child i)32)) ->
YazY s node hp st pad.
Proof.
intros child len value vlen ptr(_ & D)Base Al Room Lim As Ap Ws Kind VL Value Children Digest.
pose proof(w2n_lt hp)as Bound;destruct Ws as(St & Pad).
assert(A:forall i,i<=168 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply Yq;lia).
assert(Addr:forall i,i<=168 ->i mod 8=0 ->ordinaryDomain(node+n2w i)%w).
{ intros i I Mod;apply Y5E;try(rewrite A by lia);try(change(w2n Yy)with scratchStart in Lim;lia).
apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+i)mod 8=0);lia. }
set(tag:=tag_at(memory s)node).
set(frame:=Ya86(memory s)node child tag value vlen).
set(low:=fun a=>YbbU node child tag a \/YaFV node value vlen a).
assert(Cases:forall a,low a ->(w2n node+32<=w2n a<=w2n node+168) \/
(exists i,i<16 /\child i<>n2w 0 /\w2n(child i)<=w2n a<=w2n(child i)+16) \/
((n2w 0<+vlen)%w=true /\a=ptr)).
{ intros a[(i & I & [->|[Non[->|[_ ->]]]])|[[<-|[<-|[]]]|[Pos ->]]].
- left;unfold slot_address;rewrite A by lia;lia.
- right;left;exists i;repeat split;auto;lia.
- right;left;exists i;destruct(Children i I Non)as(CS & _);rewrite Yq by lia;repeat split;auto;lia.
- left;rewrite A by lia;lia.
- left;rewrite A by lia;lia.
- auto. }
assert(Protected:forall a,low a -> w2n a+8<=w2n hp /\after_workspace st pad a /\
(w2n a<w2n node \/w2n node+32<=w2n a)).
{ intros a Live;destruct(Cases a Live)as[Within|[(i & I & Non & CR)|(Pos & ->)]].
- unfold after_workspace;repeat split;lia.
- destruct(Children i I Non)as(CS & (S & P) & Apart);unfold Yajr in Apart;unfold after_workspace;repeat split;lia.
- destruct(Value Pos)as(_ & VS & (S & P) & Apart);unfold Yajr in Apart;unfold after_workspace;repeat split;lia. }
assert(Safe:forall a,cells frame a ->(w2n a<w2n node \/w2n node+32<=w2n a) /\after_workspace st pad a).
{ intros a[M|[V|High]];[specialize(Protected a(or_introl M))|specialize(Protected a(or_intror V))|];unfold after_workspace in *;intuition lia. }
unfold YazY;fold child tag len value vlen frame.
split;[exact Kind|split;[rewrite D;apply Addr;lia|split;[rewrite D;apply Addr;lia|]]].
split;[intros Pos;exact(proj1(Value Pos))|split;[exact VL|split;[intros a R;exact(proj1(Protected a R))|]]].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intros i I;unfold slot_address;apply Addr;lia|split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]]].
split;[intros a H[X Y];destruct(Safe _ H)as(_ & S & P);lia|split;[intros a H[X Y];destruct(Safe _ H)as(_ & S & P);lia|]].
intros i I Need;destruct(Digest i I Need)as(Dom & Size & Distinct & ValueApart).
destruct(Children i I(proj1 Need))as(CS & _ & Apart);unfold Yajr in Apart.
split;[exact Dom|split;[change heapEnd with 33806089704 in Size;change(dimword 64)with 18446744073709551616;lia|]].
set(a:=(child i+n2w 24)%w);assert(Loc:w2n a=w2n(child i)+24)by(unfold a;apply Yq;lia).
intros[M|[V|High]];[pose proof(Cases a(or_introl M))as R|pose proof(Cases a(or_intror V))as R|lia];
destruct R as[Own|[(j & J & Non & Site)|(Pos & Eq)]];try lia;
first[destruct(Distinct j J Non)as[E|Disj];[rewrite E in Loc;lia|unfold Yajr in Disj;lia]|
specialize(ValueApart Pos);unfold Yajr in ValueApart;subst a;rewrite <-Eq in ValueApart;lia].
Qed.
End QaVQ.

Module Qpq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Definition YIr f:=List.existsb(fun k=>bool_decide(f=k))(map strlit["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition Yd2Q(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "mark") && bool_decide(f=strlit "scratch_mark") || bool_decide(k=strlit "nd") && bool_decide(f=strlit "alloc")
|Dec k _ _ _=>bool_decide(k=strlit "k")
|If(Cmp _(Var Local k)_)_ _=>bool_decide(k=strlit "found")
|_=>false end.
Example early_trie_exclusion:forallb(YaE Yd2Q YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye8H {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site Yd2Q YIr a=true ->Yd2Q p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_trie_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ylf6 {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Yd2Q p=true ->reached QG.entry_call s p u ->
YbY u Yc3 Yc2 YF.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ye8H Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ye8H Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ye8H YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
exact(Yaaj entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import Qayf Qab Qaqg.


Import SourceSemantics.
Import QaVQ.
Local Transparent Yi.
Local Opaque guestAst.
End Qpq.

Module QFQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(f=strlit "alloc") && List.existsb(fun name=>bool_decide(name=k))(map strlit["al_addrs";"al_keys";"txh"])|_=>false end.
Example early_array_exclusion:forallb(YaE transaction_array_mark YIr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site transaction_array_mark YIr a=true ->transaction_array_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.


Example array_writers_exclusion:forallb(YaE transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaE transaction_array_mark Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
transaction_array_mark p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT transaction_array_mark Yjl array_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QFQ.

Module Q9i.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Definition YaH1:=match YA2 with
|DecCall _ _ _ _(Dec _ _ _(Seq _(Seq(While _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ inner)_)))))_)))=>inner|_=>panLang.Skip end.
Definition Yb2b:=indexed_address(strlit "al_keys")(strlit "k")52.
Definition Ybgu:exp 64:=Op Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)].
Definition Ybgs:=match YaH1 with Seq(panLang.Call _ _[_;a;_])(Seq(panLang.Call _ _[_;b;_])_) =>(a,b)|_=>(panLang.Const(n2w 0),panLang.Const(n2w 0))end.
Definition Ydlb(x:mlstring):prog 64:=panLang.Assign Local x(increment x(n2w 1)).
Example key_copy_shape:YaH1=
Seq(copy_call Yb2b(fst Ybgs)(panLang.Const(n2w 20)))
(Seq(copy_call Ybgu(snd Ybgs)(panLang.Const(n2w 32)))
(Seq(Ydlb(strlit "k"))(Ydlb(strlit "j")))).
Proof. reflexivity. Qed.
Definition YaB4(keys:word 64)(k:N):=w2n keys+52*k<=heapEnd+32.
Theorem Ygfo {F}(s t:state 64 F)keys k:
mapped s ->Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->YaB4 keys k ->
evaluate(YaH1,s)=(None,t) ->
Ya t(strlit "k")(n2w(k+1)) /\YaB4 keys(k+1) /\
forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys K Room Run;unfold YaB4 in *;rewrite key_copy_shape in Run.
destruct(Ya3 _ _ _ _ Run)as(u & One & Tail);destruct(Ya3 _ _ _ _ Tail)as(v & Two & Rest).
destruct(Ya3 _ _ _ _ Rest)as(w & Inc & Next).
set(base:=Ygh keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,Ygh;rewrite word_mul_n2w;apply Yq;change heapEnd with 33806089704 in *;change(dimword 64)with 18446744073709551616 in *;lia).
assert(D:eval s Yb2b=Some(ValWord base))by(exact(Yud s _ _ _ _ _ Keys K)).
destruct(QfZ.copy_call_range s u Yb2b(fst Ybgs) (panLang.Const(n2w 20))base 20(proj1 M)D eq_refl eq_refl ltac:(change heapEnd with 33806089704 in *;change(dimword 64)with 18446744073709551616 in *;lia)One)as(Lu & W1).
assert(Du:eval u Yb2b=Some(ValWord base))by(apply Yud;unfold Ya;rewrite Lu;assumption).
assert(D2:eval u Ybgu=Some(ValWord(base+n2w 20)%w)).
{ unfold Ybgu;cbn[eval extra.OPT_MMAP];rewrite Lu;unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yq;change heapEnd with 33806089704 in *;change(dimword 64)with 18446744073709551616 in *;lia).
pose proof(YP _ _ _ _ One M)as Mu.
destruct(QfZ.copy_call_range u v Ybgu(snd Ybgs) (panLang.Const(n2w 32))_ 32(proj1 Mu)D2 eq_refl eq_refl ltac:(change heapEnd with 33806089704 in *;change(dimword 64)with 18446744073709551616 in *;lia)Two)as(Lv & W2).
assert(Writable:YHs(base+n2w 20)%w).
{ apply NNPP;intro No;pose proof(Ygof u Ybgu(snd Ybgs)_ Mu D2 No)as Fail;unfold fails in Fail;change(evaluate(discard "memcpy" [Ybgu;snd Ybgs;panLang.Const(n2w 32)],u)=(None,v))in Two;rewrite Two in Fail;exact Fail. }
unfold YHs in Writable.
destruct(YcU _ _ _ _ Inc)as(kw & Vk & ->);destruct(YcU _ _ _ _ Next)as(jw & Vj & ->).
assert(Kv:Ya v(strlit "k")(n2w k))by(unfold Ya;rewrite Lv,Lu;exact K).
rewrite(Ybc _ _ _ _ Kv),word_add_n2w in Vk;injection Vk as <-.
split;[apply Yav;[discriminate|apply YaS]|split;[lia|]].
intros a Low;change(memory v a=memory s a);rewrite W2,W1 by(left;lia);reflexivity.
Qed.
End Q9i.

Module Qvy.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaV Qbr QCx.
Open Scope N_scope.
Local Opaque evaluate.
Import Qbv Qh2 Qf2.
Import Qdf.
Lemma YaCD {F}(P:state 64 F->Prop)g body:
ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) ->
(forall s t,P s ->evaluate(body,s)=(None,t) ->P t) ->
forall s t,P s -> evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as <-;exact Inv].
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
- pose proof(YfQ body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step _ _(Tick _ Inv)B)Run).
Qed.
End Qvy.

Module Q4h.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Definition Y74:=match YA2 with DecCall _ _ _ _(Dec _ _ _(Seq _(Seq(While _ row)_)))=>row|_=>panLang.Skip end.
Definition YdCx:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nal")):exp 64.
Definition Yb2c:=Cmp Less(Var Local(strlit "j"))(Var Local(strlit "ns")):exp 64.
Definition Yawq {F}(initial:state 64 F)(keys:word 64)(s:state 64 F):=
mapped s /\Ya s(strlit "al_keys")keys /\(exists k,Ya s(strlit "k")(n2w k) /\YaB4 keys k) /\
forall a,w2n a+8<=w2n keys ->memory s a=memory initial a.
Lemma YeDv {F}(initial s t:state 64 F)keys:Yawq initial keys s ->mapped t ->
FLOOKUP(locals t)(strlit "al_keys")=FLOOKUP(locals s)(strlit "al_keys") ->
FLOOKUP(locals t)(strlit "k")=FLOOKUP(locals s)(strlit "k") ->memory t=memory s ->Yawq initial keys t.
Proof. intros(_ & A & (k & K & R) & W)M Ak Kk Mem;split;[exact M|split;[unfold Ya;rewrite Ak;exact A|split;[exists k;unfold Ya;rewrite Kk;auto|intros a L;rewrite Mem;exact(W a L)]]]. Qed.
Lemma YjeL {F}(initial s t:state 64 F)keys:Yawq initial keys s ->
evaluate(While Yb2c YaH1,s)=(None,t) ->Yawq initial keys t.
Proof.
apply(YaCD(Yawq initial keys)Yb2c YaH1 eq_refl(fun _ H=>H)).
intros u v(M & Keys & (k & K & R) & W)Run.
destruct(Ygfo u v keys k M Keys K R Run)as(Kv & Room & Keep).
split;[exact(YP _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaP.Ybl(strlit "al_keys")YaH1 eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
End Q4h.

Module Q56.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Definition YdCt:=match YA2 with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Yete:=match YdCt with Dec _ _ _(Seq _(Seq _ rest))=>rest|_=>panLang.Skip end.
Definition YjmT:=[declaration_tail;seq_second;seq_second].
End Q56.

Module Qaac.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Definition YiJY(p:prog 64):=match p with Seq(panLang.Store _(Var Local nm))_=>bool_decide(nm=strlit "al_addrs")|_=>false end.
Lemma Yjnd:unique_route(binding_tail::YjmT)YiJY YA2 Yete.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qaac.

Module QZX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg1 QcJ QY Qou QaF QaP Qq3 QvB QzE Qaa QN QmU Qav QJ QU.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Q5a QZ Qtc Qa7 QaJ Qat QvO.
Import Q4g QaC QaY QbN Qfb Qbd QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Q0m QVE QaZ QJ Qbd.
Import QZW Qbz Qae Qad.
Import alist.
Definition Yd8Q:=Panop Mul[increment(strlit "nal")(n2w 1);panLang.Const(n2w 8)]:exp 64.
Definition Yop:=DecCall(strlit "al_addrs")One(strlit "alloc")[Yd8Q]Y7a.


Example address_array_route:unique_route(binding_tail::YaL6)(Yfy "al_keys")Yop YA2.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybba {F}(s u:state 64 F)array n:
code s=Yi ->Yo s array ->w2n array<=w2n Yy ->
Ya s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->
child_run Yop s Y7a u ->
let stop:=Yaa array(n2w((n+1)*8))in
Ya u(strlit "al_addrs")array /\w2n array+(n+1)*8<=w2n stop /\w2n stop<=w2n Yy /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord stop) /\
locals u=locals s |+ (strlit "al_addrs",ValWord array).
Proof.
intros C H Fit Nl Small Edge;destruct(YoS _ _ _ _ _ _ _ _ s u address_array_route C Edge)as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
assert(Bytes:eval s Yd8Q=Some(ValWord(n2w((n+1)*8)))).
{ cbn[Yd8Q eval extra.OPT_MMAP];rewrite(Ybc _ _ _ _ Nl);change(Some(ValWord((((n2w n:word 64)+n2w 1)*n2w 8)%w))=Some(ValWord(n2w((n+1)*8))));rewrite word_add_n2w,word_mul_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st z _ ret C eq_refl Call)as(p & Ptr & Space & Lim & -> & Mem & G)end.
change(Yo s p)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by exact Small.
cbn zeta;split;[apply YaS|split;[exact Space|split;[exact Lim|split;[exact Mem|split;[exact G|reflexivity]]]]].
Qed.
End QZX.

Module QEz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS QbY.
Import Qdb QcN Qam QZX QaZ Qd5 Qbz Q7C QZW QmU.
Definition YeW(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(f=strlit "te_new")|_=>false end.
Example env_writers_exclusion:forallb(YaE YeW writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example env_init_exclusion:forallb(YaE YeW Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcDY {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YeW p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT YeW Yjl env_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel YeW env_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Definition Yeo:=match find_binding(strlit "te")Yar with Some b=>b|_=>panLang.Skip end.
Definition YamL:=match Yeo with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YcPw:=spine_route(Yfy "al_addrs")YamL.
Example environment_to_addresses:unique_route(binding_tail::YcPw)(Yfy "al_addrs")Yeo Yop /\
spine_check YcPw(Yfy "al_addrs")(Yfy "al_addrs")YamL=true /\slot_route(strlit "te")YcPw YamL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QEz.

Module QOb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qi3 QdQ.
Import QaJ Qad Qbjg Qne QaX QaF Qdr Qae.
Local Opaque evaluate Yi.
Theorem YdHp {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists te,Yo s te /\ret=ValWord te /\Yo t(Yaa te(n2w 200)) /\
(w2n te<=w2n Yy ->w2n te+200<=w2n(Yaa te(n2w 200))).
Proof.
intros C E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 200)val C eq_refl B)as(m & Hp & Space & Lim & -> & Mem & G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as <-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YX1 in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YaW6 st z _ Ce Clear)as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa m(n2w 200))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yaa m(n2w 200))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QOb.

Module QabV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Definition be_address(off:N):exp 64:=Op Add[Var Global(strlit "be");panLang.Const(n2w off)].
Definition Yfkv:=panLang.Store(be_address 32)(panLang.Load One(increment(strlit "hdr")(n2w 24))).
Fixpoint after_beneficiary(p:prog 64):prog 64:=match p with
|Seq(panLang.Store(Op Add[Var Global nm;panLang.Const off])_)b=>if(w2n off=?32) &&bool_decide(nm=strlit "be")then b else after_beneficiary b
|Seq _ b=>after_beneficiary b|_=>panLang.Skip end.
Definition YhJw:=after_beneficiary Yall.
Definition Ydjw:=before_mark(Ylj "execute_block")YhJw.
Lemma Yero {F}(s:state 64 F)be off:FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
eval s(be_address off)=Some(ValWord(be+n2w off)%w).
Proof. intro H;cbn[be_address eval extra.OPT_MMAP];rewrite H;change(Some(ValWord(be+(n2w off+n2w 0))%w)=Some(ValWord(be+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition YcIU(p:prog 64):=forall F(s t:state 64 F)be,mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s /\memory t(be+n2w 32)%w=memory s(be+n2w 32)%w.
Lemma YhJv off e:40<=off<120 ->YcIU(panLang.Store(be_address off)e).
Proof. intros L F s t be M B Fit Run;split;[exact(proj2(Ybi _ _ _ _ Run))|].
apply(Ysh s t(be_address off)e(be+n2w off)%w(w2n be+40)M(Yero s be off B));[rewrite Yq by lia;lia|exact Run|rewrite Yq by lia;lia].
Qed.
Lemma YhJu p q:YcIU p ->YcIU q ->YcIU(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(Ya3 _ _ _ _ Run)as(u & X & Y);destruct(P F s u be M B Fit X)as(G & W);
destruct(Q F u t be(YP _ _ _ _ X M)ltac:(rewrite G;exact B)Fit Y)as(Gt & Wt);split;congruence. Qed.
Lemma YfuR:YcIU Ydjw.
Proof. repeat first[apply YhJu|apply YhJv;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;auto]]. Qed.


Theorem YhJt {F}(s t:state 64 F)be hdr key:
mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->Ya s(strlit "hdr")hdr ->
w2n be+120<dimword 64 ->memory s(hdr+n2w 24)%w=panSem.Word key ->
evaluate(Seq Yfkv Ydjw,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\memory t(be+n2w 32)%w=panSem.Word key.
Proof.
intros M B H Fit K Run;destruct(Ya3 _ _ _ _ Run)as(u & Put & Rest).
pose proof(proj1(copy_address_value s u _ _ _ _ key(Yero _ _ _ B)(Ybc _ _ _ _ H)K Put))as Cell.
pose proof(proj2(Ybi _ _ _ _ Put))as G;assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord be))by(rewrite G;exact B).
destruct(YfuR F u t be(YP _ _ _ _ Put M)Bu Fit Rest)as(Gt & Keep);split;[rewrite Gt;exact Bu|rewrite Keep;exact Cell].
Qed.
End QabV.

Module QabG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Definition Ycgv(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local dst;panLang.Const off])(Op Add[Var Local src;panLang.Const delta]))_=>
bool_decide(dst=strlit "h") && bool_decide(src=strlit "raw") &&(w2n off=?24)&&(w2n delta=?32)|_=>false end.


Definition YavZ:=match prefix_target Ycgv[]byte_tail with Some q=>q|_=>panLang.Skip end.
Definition YexW:=match YfU with Dec _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Yecw:=spine_route Ychb YexW.
Definition Yce0:=spine_route Ycgv byte_tail.
Definition YdOj:=path_mark(seq_second::Yce0)Ycgv.
Example raw_header_route:unique_route(declaration_tail::declaration_tail::Yecw)YdOj YfU(Seq YauM byte_tail) /\
slot_route(strlit "raw")Yecw YexW=true /\
unique_route(seq_second::Yce0)Ycgv(Seq YauM byte_tail)YavZ /\
slot_route(strlit "raw")Yce0 byte_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QabG.

Module QacS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Lemma Yg9K {F}(s t:state 64 F)ret:evaluate(Yh guestFn_ssz_fail,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;change(evaluate(Seq(Raise(strlit "SszErr")(loc "code"))(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP(eshapes s)_),(eval s(loc "code"));try discriminate;destruct(_ && _)%bool;discriminate.
Qed.
Definition Yasr:prog 64:=If(Cmp Lower(loc "len")(panLang.Const(n2w 540)))(discard "ssz_fail"[panLang.Const(n2w 50)])panLang.Skip.
Lemma Yheo {F}(s t:state 64 F)ret n:code s=Yi ->Ya s(strlit "len")n ->
evaluate(decoder,s)=(Some(panSem.Return ret),t) ->540<=w2n n.
Proof.
intros C Len Run;set(tail:=match decoder with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq Yasr tail,s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB Yasr tail s t ret eq_refl Run)as(u & Gate & _).
unfold Yasr,loc in Gate;rewrite evaluate_eqn in Gate;cbn[evaluate_body eval]in Gate;rewrite Len in Gate;cbn[ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 540:word 64))with 540 in Gate.
destruct(N.ltb_spec(w2n n)540)as[Low|Good]in Gate;[|lia].
change(evaluate(discard "ssz_fail"[panLang.Const(n2w 50)],s)=(None,u))in Gate.
destruct(YbI _ _ _ _ _ Gate Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
assert(Fn:FLOOKUP Yi(strlit "ssz_fail")=Some([(strlit "code",One)],(Yh guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exfalso;eapply Yg9K;exact Body.
Qed.
Lemma YimH {F}(s t:state 64 F)ret(raw n bound:word 64):
code s=Yi ->Ya s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->
w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound.
Proof. intros C L E Fit;pose proof(Yheo s t ret n C L E);rewrite Yq by(pose proof(w2n_lt bound);lia);lia. Qed.
End QacS.

Module Qdiv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Import Qgk.

Import list.
Import option.
Definition Ybrm(bits:N)(e:exp 64):=forall F(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w /\w2n w<2^bits.
Lemma YjS3 x y bits:0<bits ->x<2^bits ->y<2^bits ->N.lor x y<2^bits.
Proof.
intros B X Y;destruct(N.eq_dec x 0)as[->|Nx];[rewrite N.lor_0_l;exact Y|].
destruct(N.eq_dec y 0)as[->|Ny];[rewrite N.lor_0_r;exact X|].
destruct(N.eq_dec(N.lor x y)0)as[->|Nz];[lia|].
apply(proj2(N.log2_lt_pow2(N.lor x y)bits ltac:(lia)));rewrite N.log2_lor;apply N.max_lub_lt;[apply(proj1(N.log2_lt_pow2 x bits ltac:(lia))),X|apply(proj1(N.log2_lt_pow2 y bits ltac:(lia))),Y].
Qed.
Lemma Ydkw e:Ybrm 8(LoadByte e).
Proof.
intros F s v V;cbn[eval]in V;destruct(eval s e)as[[[a]| | ]|]in V;try discriminate V.
destruct(mem_load_byte _ _ _ _)as[x|]in V;try discriminate V;injection V as <-.
exists(w2w x);split;[reflexivity|unfold w2w;rewrite w2n_n2w;pose proof(w2n_lt x)as X;change(w2n x<256)in X;rewrite N.mod_small;[exact X|change(w2n x<18446744073709551616);lia]].
Qed.
Lemma Yeeo e bits shift:shift<64 ->Ybrm bits e ->
Ybrm(bits+shift)(panLang.Shift ast.Lsl e(panLang.Const(n2w shift))).
Proof.
intros Small Bound F s v V;cbn[eval]in V;destruct(eval s e)as[x|]eqn:First in V;try discriminate V.
destruct(Bound F s x First)as(w & -> & Fit);change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl w(w2n(n2w shift:word 64)))=Some v)in V;rewrite w2n_n2w,N.mod_small in V by(change(shift<18446744073709551616);lia).
unfold wordLang.word_sh in V;change(dimindex 64)with 64 in V;rewrite(proj2(N.leb_gt _ _)Small)in V;rewrite andb_false_r in V;injection V as <-.
exists(word_lsl w shift);split;[reflexivity|unfold word_lsl;change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 shift);[lia|]].
rewrite w2n_n2w,N.pow_add_r;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply N.mul_lt_mono_pos_r;[pose proof(N.pow_nonzero 2 shift ltac:(discriminate));lia|exact Fit]].
Qed.
Lemma Ydux small big e:small<=big ->Ybrm small e ->Ybrm big e.
Proof. intros Le B F s v V;destruct(B F s v V)as(w & -> & W);exists w;split;[reflexivity|eapply N.lt_le_trans;[exact W|apply N.pow_le_mono_r;lia]]. Qed.
Lemma YhKM {F}(s:state 64 F)bits es:0<bits ->List.Forall(Ybrm bits)es ->
forall ws,extra.OPT_MMAP(eval s)es=Some ws ->exists words0,ws=map ValWord words0 /\
w2n(FOLDR word_or(n2w 0)words0:word 64)<2^bits.
Proof.
intros B All;induction All as[|e es E Rest IH];intros ws V;cbn[extra.OPT_MMAP]in V.
- injection V as <-;exists[];split;[reflexivity|change(0<2^bits);pose proof(N.pow_nonzero 2 bits ltac:(discriminate));lia].
- destruct(eval s e)as[v|]eqn:Ev in V;try discriminate V;destruct(extra.OPT_MMAP(eval s)es)as[tail|]eqn:T in V;try discriminate V;injection V as <-.
destruct(E F s v Ev)as(w & -> & W);destruct(IH tail T)as(words0 & -> & Fold).
exists(w::words0);split;[reflexivity|cbn[FOLDR];unfold word_or at 1;rewrite w2n_n2w;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply YjS3;assumption]].
Qed.
Lemma YhOv es bits:0<bits ->List.Forall(Ybrm bits)es ->Ybrm bits(Op Or es).
Proof.
intros B All F s v V;cbn[eval]in V;destruct(extra.OPT_MMAP(eval s)es)as[ws|]eqn:E in V;try discriminate V.
destruct(YhKM s bits es B All ws E)as(words0 & -> & W).
destruct(EVERY _ _)in V;try discriminate V.
assert(Ids:MAP(fun x:panSem.v 64=>match x with Val(Word w)=>w|_=>ARB end)(map ValWord words0)=words0)by(clear -words0;induction words0 as[|w ws IH];[reflexivity|cbn[MAP map ValWord];f_equal;exact IH]).
rewrite Ids in V;injection V as <-;eexists;split;[reflexivity|exact W].
Qed.
End Qdiv.

Module QWk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Import Qgk.

Import list.
Import Qdiv.
Definition YahT:=Yh guestFn_ssz_split_var_list.
Definition YcB2:=match declaration_named(strlit "first")YahT with Some p=>p|_=>panLang.Skip end.
Definition YdYw:=match YcB2 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition YbQA:=match YcB2 with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example installed_split_first:Ybrm 32 YdYw.
Proof.
apply YhOv;[reflexivity|].
constructor;[apply(Ydux 8 32);[lia|apply Ydkw]|].
constructor;[apply(Ydux(8+8)32);[lia|apply Yeeo;[reflexivity|apply Ydkw]]|].
constructor;[apply(Ydux(8+16)32);[lia|apply Yeeo;[reflexivity|apply Ydkw]]|].
constructor;[apply(Ydux(8+24)32);[lia|apply Yeeo;[reflexivity|apply Ydkw]]|constructor].
Qed.
Definition Ycbm:=match declaration_named(strlit "count")YbQA with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition YaEn:=match find_binding(strlit "arr")Ycbm with Some p=>p|_=>panLang.Skip end.
Definition YdYr(p:prog 64):=match p with DecCall k _ f[Panop Mul[Var Local n;panLang.Const stride]] (Dec i _ _(Dec prev _ _ _))=>
bool_decide(k=strlit "arr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=strlit "count")&&(w2n stride=?16)&&bool_decide(prev=strlit "prev")|_=>false end.
Lemma Ygcr:unique_route[declaration_tail;seq_second;declaration_tail;seq_second]YdYr YcB2 YaEn.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhBp {F}(start last:state 64 F):code start=Yi ->
reached QG.entry_call start YaEn last ->
exists count,Ya last(strlit "count")count /\w2n count<1073741824.
Proof.
intros C At;destruct(Ye9 _ _ _ _ _ _ Ygcr C At)as(s & Site & q1 & u & [= <-] & D1 & q2 & v & [= <-] & Guard & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Lim & _ & ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V)as(first & -> & Small)end.
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>
assert(I:Ya st(strlit "first")first)by(unfold Ya;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(QaP.Ybl(strlit "first")guard eq_refl u st _ G Logic.I);apply YaS end);
cbn[eval]in V;rewrite I in V;injection V as <- end.
exists(word_lsr first 2);split.
- unfold Ya;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(QaP.Ybl(strlit "count")guard eq_refl _ _ _ E Logic.I);apply YaS end.
- rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in Small;lia.
Qed.
End QWk.

Module QVt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Definition YaYp(k:mlstring):exp 64:=Op Add[loc "arr";Panop Mul[Op Sub[Var Local k;panLang.Const(n2w 1)];panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma YdNu {F}(s:state 64 F)k arr j:Ya s(strlit "arr")arr ->Ya s k(n2w j) ->
eval s(YaYp k)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w).
Proof.
intros A I;cbn[YaYp loc eval extra.OPT_MMAP];rewrite A,I.
change(Some(ValWord(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w)).
rewrite <-word_mul_n2w;assert(W:(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w=((arr-n2w 8)+n2w j*n2w 16)%w)by stack_removeProof.wring;rewrite W;reflexivity.
Qed.
Definition YaFF {F}(s t:state 64 F) (arr:word 64):=forall a,w2n a+16<=w2n arr ->memory t a=memory s a.
Lemma YgGO {F}(s t:state 64 F)k e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s k(n2w j) ->
8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(YaYp k)e,s)=(None,t) ->YaFF s t arr.
Proof.
intros M A I Range J Run;pose proof(YdNu s k arr j A I)as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8)by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(Ysh s t(YaYp k)e _(w2n arr-8)M Addr);[rewrite Yq by(change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
Lemma Ylhb {F}(s t:state 64 F)e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->
w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->YaFF s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(Ysh s t(indexed_address(strlit "arr")(strlit "i")16)e _(w2n arr)M(Yud _ _ _ _ _ _ A I));[unfold Ygh;rewrite word_mul_n2w,Yq by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
End QVt.

Module QUp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Definition Ya9R:=match YaEn with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition split_row:=match Ya9R with Dec _ _ _(Dec _ _ _(Seq(While _ row)_))=>row|_=>panLang.Skip end.
Definition YSG:=Cmp Less(loc "i")(loc "count"):exp 64.
Definition YdNg:=panLang.Store(YaYp(strlit "i"))(Op Sub[loc "o";loc "prev"]).
Definition YajS:prog 64:=If(Cmp Less(panLang.Const(n2w 0))(loc "i"))YdNg panLang.Skip.
Definition YgJf:=panLang.Store(indexed_address(strlit "arr")(strlit "i")16)(Op Add[loc "p";loc "o"]).
Definition Ybzl:=match split_row with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition Ylg8:=match split_row with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Lemma YcB5:split_row=Dec(strlit "o")One Ylg8(Seq Ybzl(Seq YajS(Seq YgJf(Seq(panLang.Assign Local(strlit "prev")(loc "o"))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))))))).
Proof. reflexivity. Qed.
Lemma Ykfk {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(YajS,s)=(None,t) ->YaFF s t arr.
Proof.
intros M A I Fit J E;unfold YajS in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i")))as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[exact(YgGO s t _ _ arr j M A I Fit J E)|rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity].
Qed.
Theorem Ylhk {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->
YaFF s t arr /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite YcB5 in Run.
destruct(YdH _ _ _ _ _ _ Run)as(o & last & Ov & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ya3 _ _ _ _ Body)as(u & Check & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & Maybe & R);destruct(Ya3 _ _ _ _ R)as(z & Put & Bumps).
assert(Me:mapped en)by exact M.
pose proof(Ydf _(YsA 3)Ybzl eq_refl en u _(proj1 Me)Check)as Data.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yav;[discriminate|exact A]);assert(Ie:Ya en(strlit "i")(n2w j))by(apply Yav;[discriminate|exact I]).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl _ Ybzl eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite(QaP.Ybl _ Ybzl eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:Ya v(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl _ YajS eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:Ya v(strlit "i")(n2w j))by(unfold Ya;rewrite(QaP.Ybl _ YajS eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(YP _ _ _ _ Check Me)as Mu;pose proof(Ykfk u v arr j Mu Au Iu Fit J Maybe)as P.
pose proof(Ylhb v z _ arr j(YP _ _ _ _ Maybe Mu)Av Iv(proj2 Fit)J Put)as W.
destruct(Ya3 _ _ _ _ Bumps)as(y & Prev & Next);destruct(YcU _ _ _ _ Prev)as(pv & Pv & ->);destruct(YcU _ _ _ _ Next)as(iv & Iv0 & ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data)as D;change(memory u=memory s)in D;rewrite D;reflexivity.
- pose proof(YhS(strlit "i")split_row 1 eq_refl s _ I)as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
End QUp.

Module QXB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Lemma Ye9A {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->
j<=n ->n<1073741824 ->eval s YSG=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn[YSG loc eval];rewrite I,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Ylg3 {F} arr n:forall j(s t:state 64 F),mapped s ->Ya s(strlit "arr")arr ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->
j<=n ->n<1073741824 ->evaluate(While YSG split_row,s)=(None,t) ->YaFF s t arr.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ye9A s j n I C J N)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as <-;intros a _;reflexivity. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ split_row eq_refl _ _ _ Row)as Flow;destruct r;try discriminate;contradiction. }
destruct(Ylhk(dec_clock s)u arr j M A I Fit ltac:(lia)Row)as(W & Id).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl(strlit "arr")split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:Ya u(strlit "count")(n2w n))by(unfold Ya;rewrite(QaP.Ybl(strlit "count")split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
pose proof(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YP _ _ _ _ Row M)Au Id Cu Fit ltac:(lia)N Run)as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End QXB.

Module Qbyy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Definition YlgW:=panLang.Store(YaYp(strlit "count"))(Op Sub[loc "len";loc "prev"]).
Definition Ycbs:=panLang.Return(panLang.RStruct[loc "arr";loc "count"]).
Lemma YcBZ:Ya9R=
Dec(strlit "i")One(panLang.Const(n2w 0))(Dec(strlit "prev")One(loc "first")(Seq(While YSG split_row)(Seq YlgW Ycbs))).
Proof. reflexivity. Qed.
Lemma YlgM {F}(s t:state 64 F)ret arr n:mapped s ->
Ya s(strlit "arr")arr ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->n<1073741824 ->
evaluate(Ya9R,s)=(Some(panSem.Return ret),t) ->YaFF s t arr.
Proof.
intros M A C Fit N Run;rewrite YcBZ in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & u & [= <-] & U & ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(prev & v & P & V & ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st)in V end.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yav;[discriminate|apply Yav;[discriminate|exact A]]).
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yav;[discriminate|apply Yav;[discriminate|exact C]]).
assert(I:Ya en(strlit "i")(n2w 0))by(apply Yav;[discriminate|apply YaS]).
destruct(Qav.Ydl(While YSG split_row)_ _ _ _(fun st fin r E=>YfQ(While YSG split_row)eq_refl st fin(Some(panSem.Return r))E)V)as(z & Loop & Finish).
pose proof(Ylg3 arr n 0 en z M Ae I Ce Fit(N.le_0_l _)N Loop)as Keep.
assert(Az:Ya z(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl(strlit "arr") (While YSG split_row)eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:Ya z(strlit "count")(n2w n))by(unfold Ya;rewrite(QaP.Ybl(strlit "count") (While YSG split_row)eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(YcM _ _ _ _ _ _ Finish)as(last & Put & End).
pose proof(YgGO z last _ _ arr n(YP _ _ _ _ Loop M)Az Cz Fit N Put)as W.
unfold Ycbs in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval last _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem Yg9c {F}(s t:state 64 F)ret arr n:mapped s ->Yo s arr ->8<=w2n arr<=w2n Yy ->
Ya s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(YaEn,s)=(Some(panSem.Return ret),t) ->
YaFF s t arr.
Proof.
intros M H Fit Count N Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st u _ val(proj1 M)eq_refl Call)as(h & Hp & _ & _ & -> & Mem & _)end.
change(Yo s h)in Hp;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in Tail end.
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yav;[discriminate|exact Count]).
pose proof(YlgM en last ret arr n(YP _ _ _ _ Call M) (YaS _ _ _)Ce Fit N Tail)as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qbyy.

Module QaeF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qbyy.
Definition YaEo:=match YahT with Seq g _=>g|_=>panLang.Skip end.
Definition YabC:=match YahT with Seq _ p=>p|_=>panLang.Skip end.
Lemma Yg9j:prefix_target YdYr[]YabC=Some YaEn.
Proof. reflexivity. Qed.
Theorem YcpQ {F}(start s t:state 64 F)ret arr:mapped start ->mapped s ->reached QG.entry_call start YahT s ->
Yo s arr ->8<=w2n arr<=w2n Yy ->evaluate(YahT,s)=(Some(panSem.Return ret),t) ->YaFF s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms)as Cs;change(evaluate(Seq YaEo YabC,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YaEo,s))as[r u]eqn:G in Run.
pose proof(Ydf _(YsA 3)YaEo eq_refl s u r(proj1 M)G)as MG.
destruct r as[r|]in G,MG,Run.
{ injection Run as _ <-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached QG.entry_call start YabC u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(YgP _ _ _ _ Yg9j _ _ _ _ _ Su Run)as(b & last & P & At & _ & Body).
destruct(YfW _ _ _ _ _ P)as(pre & Cut & Before).
pose proof(YP _ _ _ _ G M)as Mu.
pose proof(Ydf _(YsA 3) (before_mark YdYr YabC)eq_refl u pre _(proj1 Mu)Cut)as Clean.
assert(B:Yx b=Yx s)by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:Yo b arr)by(unfold Yo;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(YhBp start b Cs At)as(cnt & Count & Limit).
rewrite <-(n2w_w2n cnt)in Count.
assert(Mb:mapped b)by exact(path_mapped _ _ _ _ Ms At).
pose proof(Yg9c b last ret arr(w2n cnt)Mb Hb Fit Count Limit Body)as W.
destruct(YrI _ _ _ _ _ P _ _ Body)as(z & R & Out);rewrite Run in R;injection R as <-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
End QaeF.

Module Qabo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.


Definition YinI(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local k;panLang.Const off])(Var Local src))_=>
bool_decide(k=strlit "pl") &&(w2n off=?0)&&bool_decide(src=strlit "p")|_=>false end.
Definition YaFh:=marked_tail YinI decoder.
End Qabo.

Module QVk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.
Lemma Ygsv {F}(s t:state 64 F)r b:code s=Yi ->Ya s(strlit "b")b ->b<>n2w 0 ->
evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B NZ E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yauo,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yauo Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2(b=n2w 0)NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Yf6 no_reads YgZ(Seq YaRL YarA)eq_refl s t r C E).
Qed.
Lemma Yg9O {F}:@Y1L F(Yh guestFn_ssz_check_offsets).
Proof. apply(Ydf _(YsA 3)_);vm_compute;reflexivity. Qed.
Definition Yet2:=match Yh guestFn_ssz_fixed_list_count with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YbZe {F}(s t:state 64 F)ret size:code s=Yi ->Ya s(strlit "sz")size ->size<>n2w 0 ->
evaluate(Yh guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C Size Nonzero E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;destruct(FLOOKUP(locals s)(strlit "len"))as[v|]eqn:L in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Body with evaluate(_,?entry)=_=>pose proof(Ygsv entry z _ size C eq_refl Nonzero Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ydf _(YsA 3)Yet2 eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Tail)as Rem end.
exact(eq_trans Rem D).
Qed.
End QVk.

Module Q76.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QaeF Qabo QVk Qid Qgk.
Definition YbBa {F}(s:state 64 F)(keys:list mlstring):=forall k,List.In k keys ->forall v,FLOOKUP(locals s)k=Some v ->exists w,v=ValWord w.
Definition Ybwu keys(p:prog 64):=forall F(s t:state 64 F)pl scratch,
mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->w2n pl+136<dimword 64 ->YbBa s keys ->
evaluate(p,s)=(None,t) ->globals t=globals s /\memory t pl=memory s pl.
Lemma payload_protects_upper keys off e:0<off<136 ->Ybwu keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybi _ _ _ _ Put))|].
eapply(Ysh s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybc _ _ _ _ Pl));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Definition Yaw1(off:N):exp 64:=if off=?0 then Var Global(strlit "ssz_offs")else Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->Ybwu keys(panLang.Store(Yaw1 off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybi _ _ _ _ Put))|].
destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Words k InK v V)as(w & ->).
assert(D:eval s(Yaw1 off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold Yaw1;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(YaeB _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->Ybwu keys p.
Proof. intros H F s t pl scratch M _ _ _ _ _ E;pose proof(Ydf _(YbP 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs pl)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaP.framed k x=true) ->Ybwu keys x ->Ybwu keys y ->Ybwu keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch M P Sc Before Fit W E;destruct(Ya3 _ _ _ _ E)as(u & H & T).
destruct(X F s u pl scratch M P Sc Before Fit W H)as(G & Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaP.Ybl k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbBa u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch(YP _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt & M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->Ybwu(k::keys)body ->
Ybwu keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch M P Sc Below Fit W E;destruct(YdH _ _ _ _ _ _ E)as(v & u & Ev & Body & ->).
destruct(Yxb s op args v Ev)as(w & ->).
assert(Wb:YbBa(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as <-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as <-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch M(Yav _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Definition YeQG:=Yfy "txs".
Definition YeVE:=before_mark YeQG YaFh.
Theorem Yj7c:Ybwu[]YeVE.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|
apply payload_protects_upper;lia|
apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|
apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|
apply payload_readonly;vm_compute;reflexivity].
Qed.
End Q76.

Module QacT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QaeF Qabo QVk Qid Qgk.
Definition Yc18(p:prog 64):=forall F(s t:state 64 F)pl ret,mapped s ->Ya s(strlit "pl")pl ->
w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=memory s pl.
Lemma payload_return_base:Yc18(panLang.Return(loc "pl")).
Proof. intros F s t pl ret M P Fit E;pose proof(Yuw _ _ _ _ E)as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret)in V;rewrite P in V;injection V as <-;apply YLD in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl:mapped s ->Ya s(strlit "pl")pl ->0<off<136 ->w2n pl+136<dimword 64 ->
evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->Ya t(strlit "pl")pl /\memory t pl=memory s pl.
Proof.
intros M P O Fit Put;split;[unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact P|].
apply(Ysh s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybc _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->Yc18 p ->
Yc18(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl ret M P Fit E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & End).
destruct(payload_upper_step off e s u pl M P Off Fit Put)as(Pu & W).
destruct(Tail F u t pl ret(YP _ _ _ _ Put M)Pu Fit End);split;congruence.
Qed.
Definition YaTa:=match find_binding(strlit "nwd")(Yh guestFn_decode_payload)with Some(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Example installed_payload_upper:Yc18 YaTa.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Definition YeQs:=match find_binding(strlit "txs")(Yh guestFn_decode_payload)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Lemma Yj6O:Yc18 YeQs.
Proof.
intros F s t pl ret M P Fit E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & Rest);destruct(YcM _ _ _ _ _ _ Rest)as(v & Put2 & Bind).
destruct(payload_upper_step 32 _ s u pl M P ltac:(lia)Fit Put)as(Pu & Wu);pose proof(YP _ _ _ _ Put M)as Mu.
destruct(payload_upper_step 40 _ u v pl Mu Pu ltac:(lia)Fit Put2)as(Pv & Wv);pose proof(YP _ _ _ _ Put2 Mu)as Mv.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YbZe st z val(n2w 44) (proj1 Mv)eq_refl ltac:(discriminate)Body)as MG end.
set(bound:=set_var(strlit "nwd")val(set_locals(locals v)z)).
change(evaluate(YaTa,bound)=(Some(panSem.Return ret),last))in Tail.
assert(Mb:mapped bound)by exact(YP _ _ _ _ Body Mv).
assert(Pb:Ya bound(strlit "pl")pl)by(apply Yav;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl ret Mb Pb Fit Tail)as(Eq & W).
split;[exact Eq|change(memory last pl=memory s pl);rewrite W;change(memory z pl=memory s pl);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End QacT.

Module Qa2J.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Definition YakA:=match find_binding(strlit "txs")(Yh guestFn_decode_payload)with Some p=>p|_=>panLang.Skip end.
Example payload_split_point:prefix_target YeQG[strlit "pl"]YaFh=Some YakA.
Proof. reflexivity. Qed.
Theorem Yj7a {F}(start s t:state 64 F)pl scratch hp ret:mapped start ->
reached QG.entry_call start YaFh s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->Yo s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yy ->
evaluate(YaFh,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=memory s pl.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgP _ _ _ _ payload_split_point _ _ _ _ _ Site E)as(b & last & Path & R & Slots & Run).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(Yj7c F s pre pl scratch Ms Pl Sc Below Small ltac:(intros k Bad;contradiction)Cut)as(G & W).
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yo b hp)by(unfold Yo;rewrite <-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(YAU _ _ _ _ _ _ _ _ _ _ R Run)as(vs & pc & ls & rt & val & z & last2 & Args & Look & Visit & Call & Rc & Body).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(YahT,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YcpQ start st z val hp M Mb Visit Hb ltac:(lia)Call pl ltac:(lia))as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:Ya bound(strlit "pl")pl)by(apply Yav;[discriminate|exact Pb]);destruct(Yj6O F bound last2 pl ret(path_mapped _ _ _ _ M Rc)P Small Body)as(Out & End)end.
destruct(YrI _ _ _ _ _ Path _ _ Run)as(final & Run2 & D);rewrite E in Run2;injection Run2 as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last3 & Args2 & Look2 & Call2 & Body2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Mb),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Body in Body2;injection Body2 as <-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;rewrite Dt;rewrite End;change(memory z pl=memory s pl);rewrite Keep;change(memory b pl=memory s pl);rewrite <-Mem;exact W].
Qed.
End Qa2J.

Module QanO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Theorem YkOw {F}(start s t:state 64 F)raw pl scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_payload)s ->
Ya s(strlit "p")raw ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->w2n pl<=w2n Yy ->
evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=panSem.Word raw.
Proof.
intros M Site P Hp Sc Below Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yh guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq Yasr tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaB Yasr tail s t ret eq_refl E)as(a & Gate & Rest).
pose proof(Ydf _(YsA 3)Yasr eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(YAU _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs & pc & ls & rt & val & z & end_ & Args & Look & Visit & Alloc & Bound & Stores).
injection Args as <-;pose proof(YP _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h & Ptr & Room & Lim & -> & Mem & G)end.
change(Yo a h)in Ptr;unfold Yo in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yaa pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaS.
assert(Raw:Ya b(strlit "p")raw)by(apply Yav;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaP.Ybl(strlit "p")Yasr eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(YcM _ _ _ _ _ _ Stores)as(u & Put & End).
pose proof(Ybc b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbE b u _(loc "p")pl raw Dest Raw Put)as(_ & Cell & _).
destruct(Ybi _ _ _ _ Put)as(L & G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136)))=globals s |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start YaFh u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
destruct(Yj7a start u end_ pl scratch(Yaa pl(n2w 136))ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)Below ltac:(unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim End)as(Rv & W).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(args2 & body2 & loc2 & sh2 & val2 & end2 & final & Args2 & Look2 & Call2 & Tail2 & ->).
injection Args2 as <-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yet in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as <- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as <-;split;[exact Rv|change(memory end_ pl=panSem.Word raw);rewrite W;exact Cell].
Qed.
End QanO.

Module Q8l.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QaBP QPi.
Lemma YbKE {F}(s t:state 64 F)g err:code s=Yi ->
evaluate(If g(discard "ssz_fail" [panLang.Const err])panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C G;rewrite evaluate_eqn in G;cbn[evaluate_body]in G.
destruct(eval s g)as[[[w]| | ]|]eqn:Test in G;try discriminate G.
destruct(decide(w=n2w 0))as[->|NZ];[exact Test|].
rewrite(bool_decide_eq_false_2 _ NZ)in G.
destruct(YbI _ _ _ _ _ G Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
assert(Fn:FLOOKUP Yi(strlit "ssz_fail")=Some([(strlit "code",One)],(Yh guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exfalso;eapply Yg9K;exact Body.
Qed.
Lemma YjQe {F}(s t:state 64 F)offs fixed ret:code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->
evaluate(Ybu9,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fv E.
set(g:=Cmp NotEqual(panLang.Load One(loc "offs"))(loc "fixed"):exp 64).
change(evaluate(Seq(If g(discard "ssz_fail"[panLang.Const(n2w 12)])panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB(If g(discard "ssz_fail"[panLang.Const(n2w 12)])panLang.Skip)_ _ _ _ eq_refl E)as(u & Gate & _).
pose proof(YbKE _ _ _ _ C Gate)as Test.
destruct(eval s(panLang.Load One(loc "offs")))as[[[w]| | ]|]eqn:Read.
2-4:change(match eval s(panLang.Load One(loc "offs"))with Some(Val(Word w))=>match eval s(loc "fixed")with Some(Val(Word y))=>Some(ValWord(if word_cmp NotEqual w y then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(ValWord(n2w 0:word 64)))in Test;rewrite Read in Test;discriminate Test.
- pose proof(YlFt s _ _ _ Read Test)as Eq;change(Ya s(strlit "fixed")w)in Eq;unfold Ya in Eq,Fv;rewrite Fv in Eq;injection Eq as <-.
exact(Ym5 s(loc "offs")offs fixed O Read).
Qed.
Import Qh2 Qav.
Definition YaTQ:=While(Cmp Less(loc "i")(loc "n"))Y3U.
Theorem YfCa {F}(s t:state 64 F)offs fixed n ret:code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "n")n ->n<>n2w 0 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fix N NZ E.
change(evaluate(Seq YaXo(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YaTQ Ybu9)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(YaXo,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & Init & Run & _).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@Yabt F(fun _=>False)YaTQ)by(apply YaSJ;intros a b w R;exact(Ywh Y3U eq_refl _ _ _ R)).
destruct(Ydl _ _ _ _ _ No Run)as(u & Loop & Tail).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)).
assert(Still:forall k,QaP.framed k YaTQ=true ->FLOOKUP(locals u)k=FLOOKUP(locals en)k)by(intros k Q;exact(QaP.Ybl _ _ Q _ _ _ Loop Logic.I)).
assert(Ou:Ya u(strlit "offs")offs)by(unfold Ya;rewrite Still by reflexivity;apply Yav;[discriminate|exact O]).
assert(Fu:Ya u(strlit "fixed")fixed)by(unfold Ya;rewrite Still by reflexivity;apply Yav;[discriminate|exact Fix]).
pose proof(YjQe _ _ _ _ _ Cu Ou Fu Tail)as Cell.
pose proof(Ydf _(YbP 3)YaTQ eq_refl en u _ C Loop)as Data.
rewrite(f_equal fst Data:memory u=memory s)in Cell;exact Cell.
Qed.
End Q8l.

Module QaRB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QaBP QPi.
Import Q8l.
Definition Ycxc:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "fixed");Cmp Lower(loc "len")(loc "o")]).
Lemma Yj6s {F}(s:state 64 F)o fixed len:Ya s(strlit "o")o ->Ya s(strlit "fixed")fixed ->
Ya s(strlit "len")len ->eval s Ycxc=Some(ValWord(n2w 0)) ->w2n fixed<=w2n o<=w2n len.
Proof.
intros O Fix L Test;cbn[Ycxc loc eval extra.OPT_MMAP]in Test;rewrite O,Fix,L in Test;cbn[ValWord word_cmp]in Test;rewrite !word_lo_w2n in Test.
destruct(N.ltb_spec(w2n o)(w2n fixed)),(N.ltb_spec(w2n len)(w2n o));try discriminate Test;lia.
Qed.
Definition YfoL:=match Y3U with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YhZ8 {F}(s t:state 64 F)offs i fixed len:code s=Yi ->Ya s(strlit "offs")offs ->
Ya s(strlit "i")i ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->
evaluate(Y3U,s)=(None,t) ->exists o,memory s(Ygh offs i 8)=panSem.Word o /\w2n fixed<=w2n o<=w2n len.
Proof.
intros C O I Fix L E.
change(evaluate(Dec(strlit "o")One(panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If Ycxc(discard "ssz_fail"[panLang.Const(n2w 10)])panLang.Skip)YfoL),s)=(None,t))in E.
destruct(YdH _ _ _ _ _ _ E)as(v & last & Read & Run & _).
destruct(Yhm _ _ _ Read)as(o & ->);pose proof(Yud _ _ _ _ _ 8 O I)as Addr.
destruct(Ya3 _ _ _ _ Run)as(u & Gate & _).
set(en:=set_var(strlit "o")(ValWord o)s)in Gate.
pose proof(YbKE en u Ycxc(n2w 10)C Gate)as Good.
assert(Fen:Ya en(strlit "fixed")fixed)by(apply Yav;[discriminate|exact Fix]).
assert(Len:Ya en(strlit "len")len)by(apply Yav;[discriminate|exact L]).
exists o;split;[exact(Ym5 _ _ _ _ Addr Read)|exact(Yj6s en o fixed len ltac:(apply YaS)Fen Len Good)].
Qed.
End QaRB.

Module QaRC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QaBP QPi.
Import Q8l.
Import QaRB Qh2 Qav.
Lemma Ygto {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->
j<=n ->n<1073741824 ->eval s(Cmp Less(loc "i")(loc "n"))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn[loc eval];rewrite I,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Definition Ygtp {F}(s:state 64 F) (offs fixed len:word 64)k:=exists o,memory s(Ygh offs(n2w k)8)=panSem.Word o /\w2n fixed<=w2n o<=w2n len.
Theorem YjQg {F} offs fixed len n k:forall j(s t:state 64 F),code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->
Ya s(strlit "i")(n2w j) ->j<=k<n ->n<1073741824 ->evaluate(YaTQ,s)=(None,t) ->Ygtp s offs fixed len k.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t C O Fix L N I Bounds Small Run.
unfold YaTQ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ygto s j n I N ltac:(lia)Small),(proj2(N.ltb_lt j n)ltac:(lia))in Run.
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y3U,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(Ywh Y3U eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j k)as[->|Later];[exact(YhZ8(dec_clock s)u offs(n2w k)fixed len C O I Fix L Row)|].
assert(Stay:forall key,QaP.framed key Y3U=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Q;exact(QaP.Ybl _ _ Q _ _ _ Row Logic.I)).
assert(Id:Ya u(strlit "i")(n2w(j+1)))by(pose proof(YhS(strlit "i")Y3U 1 eq_refl(dec_clock s)_ I)as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)).
assert(Transfer:forall key w,QaP.framed key Y3U=true ->Ya s key w ->Ya u key w)by(intros key w Frame;unfold Ya;rewrite(Stay key Frame);auto).
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Cu(Transfer(strlit "offs")_ eq_refl O) (Transfer(strlit "fixed")_ eq_refl Fix) (Transfer(strlit "len")_ eq_refl L) (Transfer(strlit "n")_ eq_refl N)Id ltac:(lia)Small Run)as(o & Read & Range).
pose proof(Ydf _(YbP 3)Y3U eq_refl(dec_clock s)u _ C Row)as D;exists o;split;[rewrite <-(f_equal fst D:memory u=memory s);exact Read|exact Range].
Qed.
End QaRC.

Module QaIF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QaBP QPi.
Import Q8l.
Import QaRB Qh2 Qav.
Import QaRC.
Theorem Yb1H {F}(s t:state 64 F)offs fixed len n k ret:code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->k<n ->n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->Ygtp s offs fixed len k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
change(evaluate(Seq YaXo(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YaTQ Ybu9)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(YaXo,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & Init & Run & _).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@Yabt F(fun _=>False)YaTQ)by(apply YaSJ;intros a b w R;exact(Ywh Y3U eq_refl _ _ _ R)).
destruct(Ydl _ _ _ _ _ No Run)as(u & Loop & Tail).
injection Init as <-.
assert(Pass:forall key w,key<>strlit "i" ->Ya s key w ->Ya(set_var(strlit "i")(ValWord(n2w 0))s)key w)by(intros key w Ne H;apply Yav;congruence).
exact(YjQg offs fixed len n k 0 en u C(Pass(strlit "offs")offs ltac:(discriminate)O) (Pass(strlit "fixed")fixed ltac:(discriminate)Fix) (Pass(strlit "len")len ltac:(discriminate)L) (Pass(strlit "n") (n2w n)ltac:(discriminate)N)ltac:(apply YaS)ltac:(lia)Small Loop).
Qed.
Theorem YiNo {F}(s t:state 64 F)offs fixed len n ret(base high:word 64):code s=Yi ->
Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->1<n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->w2n base+w2n len<=w2n high ->
exists lo hi,memory s offs=panSem.Word lo /\memory s(offs+n2w 8)%w=panSem.Word hi /\lo=fixed /\
w2n(base+lo)%w+w2n(hi-lo)%w<=w2n high.
Proof.
intros C O Fix L N Count E Fit.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
pose proof(YfCa s t offs fixed(n2w n)ret C O Fix N NZ E)as First.
destruct(Yb1H s t offs fixed len n 1 ret C O Fix L N ltac:(lia)ltac:(lia)E)as(hi & Read & Range).
exists fixed,hi;split;[exact First|];split;[exact Read|];split;[reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;lia);unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt high);lia);lia.
Qed.
End QaIF.

Module Qacd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QaBP QPi.
Import Q8l.
Import QaRB Qh2 Qav.
Import QaRC.
Import QaIF.
Theorem YcLd {F}(s t:state 64 F)args offs fixed len n(base high:word 64):code s=Yi ->
extra.OPT_MMAP(eval s)args=Some[ValWord offs;ValWord(n2w n);ValWord fixed;ValWord len] ->1<n<1073741824 ->
evaluate(discard "ssz_check_offsets" args,s)=(None,t) ->w2n base+w2n len<=w2n high ->
exists hi,memory t offs=panSem.Word fixed /\memory t(offs+n2w 8)%w=panSem.Word hi /\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high.
Proof.
intros C A Count Run Fit;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
rewrite A in Args;injection Args as <-;unfold lookup_code in Look;rewrite C,offsets_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in * end.
destruct(YiNo en z offs fixed len n val base high C eq_refl eq_refl eq_refl eq_refl Count Call Fit)as(lo & hi & First & Second & -> & Bound).
pose proof(Yg9O en z _ C Call)as Data;exists hi;change(memory z offs=panSem.Word fixed /\memory z(offs+n2w 8)%w=panSem.Word hi /\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high);rewrite(f_equal fst Data:memory z=memory en);tauto.
Qed.
End Qacd.

Module QahB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Definition YadM:list(exp 64):=[Op Add[loc "np";loc "o_pl"];Op Sub[loc "o_vh";loc "o_pl"]].
Definition Ygcc:=panLang.Store(increment(strlit "si")(n2w 0))(loc "pl").
Definition Yagf:=match find_binding(strlit "pl")(Yh guestFn_decode_stateless_input)with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YUI:=DecCall(strlit "pl")One(strlit "decode_payload")YadM(Seq Ygcc Yagf).
End QahB.

Module Qabp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Definition Ya7d:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_rq")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ye0a:=before_mark(Yfy "pl")Ya7d.
Definition YdOh off key:=panLang.Store(Yaw1 off)(Var Local key).
Definition YbDY:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"].
Lemma YkJj:Ye0a=Seq(YdOh 0(strlit "o_pl"))(Seq(YdOh 8(strlit "o_vh"))(Seq(YdOh 16(strlit "o_rq"))(Seq YbDY panLang.Skip))).
Proof. reflexivity. Qed.
Lemma YeUP {F}(s t:state 64 F)off key scratch w:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s key w ->evaluate(YdOh off key,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\memory t(scratch+n2w off)%w=panSem.Word w /\
(forall a,a<>(scratch+n2w off)%w ->memory t a=memory s a).
Proof.
intros Sc V Put;assert(A:eval s(Yaw1 off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold Yaw1;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Ybi _ _ _ _ Put)as(L & G);destruct(YbE s t _(Var Local key)_ _ A V Put)as(_ & Read & Other);tauto.
Qed.
Theorem YcLc {F}(s t:state 64 F)scratch lo hi rq n base(limit:word 64):
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")hi ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")n ->
w2n scratch+16<dimword 64 ->w2n base+w2n n<=w2n limit ->
evaluate(Ye0a,s)=(None,t) ->lo=n2w 44 /\w2n(base+lo)%w+w2n(hi-lo)%w<=w2n limit.
Proof.
intros C Sc Lo Hi Rq Len Room Fits E;rewrite YkJj in E.
destruct(Ya3 _ _ _ _ E)as(a & S0 & T0);destruct(Ya3 _ _ _ _ T0)as(b & S1 & T1);destruct(Ya3 _ _ _ _ T1)as(c & S2 & T2);destruct(Ya3 _ _ _ _ T2)as(d & Check & _).
destruct(YeUP _ _ _ _ _ _ Sc Lo S0)as(La & Ga & Wa & _);rewrite(proj1 WORD_ADD_0)in Wa.
destruct(YeUP a b 8(strlit "o_vh")scratch hi ltac:(rewrite Ga;exact Sc)ltac:(unfold Ya;rewrite La;exact Hi)S1)as(Lb & Gb & Wb & B).
destruct(YeUP b c 16(strlit "o_rq")scratch rq ltac:(rewrite Gb,Ga;exact Sc)ltac:(unfold Ya;rewrite Lb,La;exact Rq)S2)as(Lc & Gc & Wc & D).
assert(A8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(A16:w2n(scratch+n2w 16)%w=w2n scratch+16)by(apply Yq;lia).
assert(R0:memory c scratch=panSem.Word lo)by(rewrite D,B by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Wa).
assert(R8:memory c(scratch+n2w 8)%w=panSem.Word hi)by(rewrite D by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Wb).
assert(Cc:code c=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ S2),(evaluate_code_invariant _ _ _ _ S1),(evaluate_code_invariant _ _ _ _ S0);exact C).
assert(Args:extra.OPT_MMAP(eval c)[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"]=Some[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Gc,Gb,Ga,Sc,Lc,Lb,La,Len;reflexivity).
destruct(YcLd c d _ scratch(n2w 44)n 3 base limit Cc Args ltac:(lia)Check Fits)as(vh & X & Y & Bound).
pose proof(Ydf _(YbP 5)YbDY eq_refl c d _ Cc Check)as Data.
rewrite(f_equal fst Data:memory d=memory c),R0 in X;injection X as ->;rewrite(f_equal fst Data:memory d=memory c),R8 in Y;injection Y as <-;auto.
Qed.
End Qabp.

Module Qam7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Definition request_keys:=map strlit["si";"np";"o_pl";"o_vh"].
Lemma Yc1s:prefix_target(Yfy "pl")request_keys Ya7d=Some YUI.
Proof. reflexivity. Qed.
End Qam7.

Module Qace.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Definition Y1X:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_pl")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some p=>p|_=>panLang.Skip end.
End Qace.

Module Qacf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qace.
Definition YbxJ:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "np")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some p=>p|_=>panLang.Skip end.
Definition YbxK:=If(Cmp Lower(loc "nlen")(panLang.Const(n2w 44)))(discard "ssz_fail"[panLang.Const(n2w 81)])panLang.Skip.
End Qacf.

Module Qads.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Definition Yanu:=match find_binding(strlit "si")(Yh guestFn_decode_stateless_input)with Some q=>q|_=>panLang.Skip end.
End Qads.

Module Qaem.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Definition YaPQ:=YbD5 "ssz_check_offsets"(Yh guestFn_decode_stateless_input).
Definition YaXy:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"].
Definition Yb5e:=match YaPQ with Seq _ q=>q|_=>panLang.Skip end.
End Qaem.

Module QU3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Local Definition Yjff:=Yh guestFn_decode_stateless_input.
Fixpoint skip_input_prefix(j:nat)(p:prog 64):prog 64:=match j,p with S k,Seq _ q=>skip_input_prefix k q|_,_=>p end.
Definition YHI j:=skip_input_prefix j Yjff.
Definition Yadc j:=match YHI j with Seq x _=>x|_=>panLang.Skip end.
Lemma YUU {F}(s t:state 64 F)g e:code s=Yi ->evaluate(If g(discard "ssz_fail"[panLang.Const e])panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros C E;pose proof(YbKE s t g e C E)as G;split;[exact G|];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
End QU3.

Module Qai9.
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
Import Qi1 Qah Qpw QZ.
Lemma Yjfd {F}(s t:state 64 F)ret key:code s=Yi ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(Yao key(fun _=>false)(Ycta key)(copy_tail,s)C eq_refl _ _ E). Qed.
Theorem Yb1r input base(s t:state 64 HostMemory)ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
let next:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\Yyj input<=YaUb /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\
w2n base+Yyj input+8<=w2n next /\w2n next<=w2n Yy /\
FLOOKUP(globals t)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs").
Proof.
intros C Hp BaseFit Align Oracle Host Domain E;cbv zeta.
destruct(YgVW input base s t ret C Hp Align Oracle Host Domain E)as(Result & Size & _).
split;[exact Result|];split;[exact Size|].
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
destruct(YdK entry mid _ _ C Narg Run)as(p & At & Space & Ceiling & -> & _ & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in * end.
assert(Cm:code cont=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
assert(Obs:forall key,FLOOKUP(globals last)key=FLOOKUP(globals mid)key)by(intro key;exact(Yjfd cont last ret key Cm Tail)).
change(w2n(n2w(LENGTH input):word 64)<=134217712)in Size.
specialize(Space BaseFit);rewrite Yq in Space by(change(dimword 64)with 18446744073709551616;lia).
split;[change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yaa base(n2w(LENGTH input)+n2w 8)%w)));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity|].
split;[unfold Yyj;lia|];split;[exact Ceiling|].
change(FLOOKUP(globals last)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs"));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qai9.

Module QaQW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QZ Qat Qc7 QaC QY QaX QaM QVk QacT Qyj Q56 QcN Qak QaJ Qbd Qaf QaY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbMt key size(p:prog 64):=forall F(s t:state 64 F)ptr a ret,
mapped s ->Ya s key ptr ->w2n ptr+size<dimword 64 ->w2n a<w2n ptr ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma Ykhk key size e:YbMt key size(panLang.Return e).
Proof. intros F s t ptr a ret M P Fit Before E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma Ykg6 key size off e q:off<size ->YbMt key size q ->
YbMt key size(Seq(panLang.Store(increment key(n2w off))e)q).
Proof.
intros Off Tail F s t ptr a ret M P Fit Before E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & Run).
assert(Pu:Ya u key ptr)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact P).
rewrite(Tail F u t ptr a ret(YP _ _ _ _ Put M)Pu Fit Before Run).
apply(Ysh s u(increment key(n2w off))e _(w2n ptr)M(Ybc _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|exact Before].
Qed.
Lemma Ykg4 key size k sh e q:k<>key ->YbMt key size q ->YbMt key size(Dec k sh e q).
Proof.
intros Diff Tail F s t ptr a ret M P Fit Before E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & u & _ & Run & ->).
exact(Tail F(set_var k v s)u ptr a ret M(Yav _ _ _ _ _ Diff P)Fit Before Run).
Qed.
Lemma Ykg7 key size k e sz lim q:k<>key ->sz<>n2w 0 ->YbMt key size q ->
YbMt key size(DecCall k One(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim]q).
Proof.
intros Diff NZ Tail F s t ptr a ret M P Fit Before E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YbZe st z val sz(proj1 M)eq_refl NZ Call)as Clean end.
lazymatch type of Run with evaluate(_,?st)=_=>pose proof(Tail F st last ptr a ret(YP _ _ _ _ Call M) (Yav _ _ _ _ _ Diff P)Fit Before Run)as W end.
exact(eq_trans W(f_equal(fun obs=>fst obs a)Clean)).
Qed.
Definition Yc5G:=match find_binding(strlit "rq")(Yh guestFn_decode_requests)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YkIN:YbMt(strlit "rq")80 Yc5G.
Proof. repeat first[apply Ykg4;[discriminate|]|apply Ykg7;[discriminate|discriminate|]|apply Ykg6;[lia|]|apply Ykhk]. Qed.
End QaQW.

Module QaTA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import Qgk Qid.
Definition scratch_index:exp 64:=Op Add[Var Global(strlit "ssz_offs");Panop Mul[loc "i";panLang.Const(n2w 8)]].
Definition scratch_row args:=Seq(panLang.Store scratch_index(Op Or args))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma Yk32 {F} args(s t:state 64 F)scratch a j:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "i")(n2w j) ->w2n scratch+8*j<w2n a ->
evaluate(scratch_row args,s)=(None,t) ->
memory t a=memory s a /\globals t=globals s /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Sc I Before Run;destruct(Ya3 _ _ _ _ Run)as(u & Put & Assign).
assert(Addr:eval s scratch_index=Some(ValWord(scratch+n2w(j*8))%w)).
{ cbn[scratch_index loc eval extra.OPT_MMAP];rewrite Sc,I;change(Some(ValWord(scratch+(n2w j*n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w(j*8))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Yxb _ _ _ _ V)as(w & ->).
assert(Diff:a<>(scratch+n2w(j*8))%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia).
pose proof(YaeB s u _ _ _ _ Addr V Put a Diff)as Safe.
destruct(Ybi _ _ _ _ Put)as(L & G).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite L;exact I).
destruct(YcU _ _ _ _ Assign)as(v & V1 & ->);rewrite(Ybc _ _ _ _ Iu),word_add_n2w in V1;injection V1 as <-.
split;[exact Safe|];split;[exact G|apply YaS].
Qed.
Lemma Yk3S {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->
j<=n ->n<1073741824 ->eval s(Cmp Less(loc "i")(panLang.Const(n2w n)))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I Le Small;cbn[loc eval];rewrite I;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem YdVJ {F} args n scratch a:forall j(s t:state 64 F),
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "i")(n2w j) ->
j<=n ->n<1073741824 ->w2n scratch+8*n<=w2n a ->
evaluate(While(Cmp Less(loc "i")(panLang.Const(n2w n)))(scratch_row args),s)=(None,t) ->
memory t a=memory s a /\globals t=globals s.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t Sc I J Small Fit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Yk3S s j n I J Small)in Run.
destruct(N.ltb_spec j n)as[Next|Done]in Run;[|cbn in Run;injection Run as <-;auto].
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(scratch_row args,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ(scratch_row args)eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(Yk32 args(dec_clock s)u scratch a j Sc I ltac:(lia)Row)as(Mem & G & Iu).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t ltac:(rewrite G;exact Sc)Iu ltac:(lia)Small Fit Run)as(Mt & Gt).
split;[exact(eq_trans Mt Mem)|exact(eq_trans Gt G)].
Qed.
End QaTA.

Module Qa1H.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import Qgk Qid.
Import list.
Definition YcWF {F}(s:state 64 F)(ctx:list(mlstring*shape)):=forall k sh,ALOOKUP ctx k=Some sh ->
forall v,FLOOKUP(locals s)k=Some v ->shape_of v=sh.
Lemma YiHj {F}(s:state 64 F)ctx k v sh:YcWF s ctx ->shape_of v=sh ->
YcWF(set_var k v s)((k,sh)::ctx).
Proof.
intros Prev Shape key expected Look val Read;cbn[ALOOKUP]in Look;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(k=key))as[->|Apart].
- injection Read as <-;injection Look as <-;exact Shape.
- exact(Prev key expected Look val Read).
Qed.
Definition YdU4 ctx(e:exp 64):=forall F(s:state 64 F)v,YcWF s ctx ->eval s e=Some v ->exists w,v=Val w.
Lemma Yk0b ctx op args:YdU4 ctx(Op op args).
Proof. intros F s v _ V;destruct(Yxb _ _ _ _ V)as(w & ->);eexists;reflexivity. Qed.
Lemma Yk0h ctx k:ALOOKUP ctx k=Some One ->YdU4 ctx(Var Local k).
Proof. intros K F s v T V;pose proof(T k One K v V)as S;destruct v;[eauto|discriminate S|discriminate S]. Qed.
Lemma Yk0c ctx k j:j<2 ->ALOOKUP ctx k=Some(Comb[One;One]) ->YdU4 ctx(RField j(Var Local k)).
Proof.
intros J K F s v T V;cbn[eval]in V;destruct(FLOOKUP(locals s)k)as[x|]eqn:X in V;[|discriminate V].
pose proof(T k _ K x X)as Shape;destruct x as[w|vs|nm fs];try discriminate Shape.
destruct vs as[|v0[|v1 vs]];try discriminate Shape;destruct vs;try discriminate Shape;cbn[shape_of MAP]in Shape;injection Shape as S0 S1.
assert(J2:j=0 \/ j=1)by lia;destruct J2 as[->| ->];injection V as <-.
- destruct v0;[eauto|discriminate S0|discriminate S0].
- destruct v1;[eauto|discriminate S1|discriminate S1].
Qed.
End Qa1H.

Module Qa1I.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Definition YdqV name:=YK9 name || preserves_key(strlit "heap_ptr")3 name.
Lemma YfMY {F} floor:@YtB(YaG floor)F YdqV.
Proof.
intros f Test;apply Bool.orb_true_iff in Test as[Alloc|Frame];[exact(YazF floor f Alloc)|].
intros vs p ls sh Look s t v M(hp & H & Limits)E;exists hp;split;[|exact Limits].
rewrite(Ybw(strlit "heap_ptr")3 f Frame vs p ls sh Look(set_locals ls s)t _(proj1 M)E);exact H.
Qed.
Definition YfMZ:=map strlit["trap_with";"udivmod";"ssz_fail";"ssz_check_offsets";"ssz_fixed_list_count";"ssz_split_var_list";"decode_bytes_list";"decode_requests";"decode_payload"].
Definition YdqW:=fold_left Yp4 YfMZ YdqV.
Lemma decoder_heap_sound {F} floor:@YtB(YaG floor)F YdqW.
Proof. exact(YoB Yp4(@YtB(YaG floor)F)
(@YCI(YaG floor)(Ytr floor)F)YfMZ YdqV(YfMY floor)). Qed.
End Qa1I.

Module Qb8c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Definition YhSi:=match Yh guestFn_decode_bytes_list with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
End Qb8c.

Module QaSh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Import QaQW QaTA QU3 Q8l Qh2 Qav.
Definition YaZa:=Yh guestFn_decode_requests.
Definition YgTq:=match YaZa with Seq g _=>g|_=>panLang.Skip end.
Definition YiO:=match YaZa with Seq _ q=>q|_=>panLang.Skip end.
Definition request_loop:=match YiO with Dec _ _ _(Seq l _)=>l|_=>panLang.Skip end.
Definition YdR2:=match request_loop with While _(Seq(panLang.Store _(Op Or args))_)=>args|_=>[]end.
Definition Yb8Y:=match YiO with Dec _ _ _(Seq _(Seq c _))=>c|_=>panLang.Skip end.
Definition YbTL:=DecCall(strlit "rq")One(strlit "alloc")[panLang.Const(n2w 80)]Yc5G.
Lemma YkIm {F}(s t:state 64 F)ret a hp:mapped s ->Yo s hp ->w2n a<w2n hp ->w2n hp<=w2n Yy ->
evaluate(YbTL,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Hp Earlier Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 80)val(proj1 M)eq_refl Alloc)as(p & Ptr & Room & Cap & -> & Mem & G);pose proof(YP _ _ _ _ Alloc(M:mapped en))as Mz end.
change(Yo s p)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit);change(w2n hp+80<=w2n(Yaa hp(n2w 80)))in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(YkIN F en last hp a ret Mz ltac:(apply YaS)ltac:(pose proof(w2n_lt(Yaa hp(n2w 80)));lia)Earlier Tail)as W end.
change(memory last a=memory s a);rewrite W;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Theorem YgTj {F}(s t:state 64 F)scratch hp a ret:mapped s ->Yo s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n a ->w2n a<w2n hp ->w2n hp<=w2n Yy ->
evaluate(YaZa,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M H Sc Low Earlier Fit E;destruct(YaB YgTq YiO s t ret eq_refl E)as(b & Gate & Rest).
destruct(YUU s b _ _(proj1 M)Gate)as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & last & Init & Run & ->);injection Init as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
assert(No:@Yabt F(fun _=>False)request_loop)by(apply YaSJ;intros x y v Run0;exact(Ywh(scratch_row YdR2)eq_refl _ _ _ Run0)).
destruct(Ydl request_loop(Seq Yb8Y YbTL)en last ret No Run)as(u & Scan & Rest2).
destruct(YdVJ YdR2 5 scratch a 0 en u Sc ltac:(apply YaS)ltac:(lia)ltac:(lia)Low Scan)as(W & Gu).
pose proof(YP _ _ _ _ Scan(M:mapped en))as Mu.
destruct(YaB Yb8Y YbTL u last ret eq_refl Rest2)as(z & Check & Alloc).
pose proof(Ydf _(YbP 4)Yb8Y eq_refl u z _(proj1 Mu)Check)as Read.
assert(Hz:Yo z hp)by(unfold Yo;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
pose proof(YkIm z last ret a hp(YP _ _ _ _ Check Mu)Hz Earlier Fit Alloc)as Result.
change(memory last a=memory s a);rewrite Result,(f_equal fst Read:memory z=memory u);exact W.
Qed.
End QaSh.

Module QbkS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Import QaQW QaTA QU3 Q8l Qh2 Qav.
Import Qa1H Qa1I Qb8c QaSh.
Definition Ybs5 {F}(s:state 64 F) (si a scratch:word 64)ctx:=Ya s(strlit "si")si /\YcWF s ctx /\
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaG(w2n a+8)(globals s).
Definition Yawi first ctx(p:prog 64):=forall F(start s t:state 64 F)si a scratch ret,
mapped start ->reached QG.entry_call start p s ->Ybs5 s si a scratch ctx ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n a ->(w2n a<w2n si+first \/ w2n si+96<=w2n a) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YjfB first ctx e:Yawi first ctx(panLang.Return e).
Proof. intros F start s t si a scratch ret M R L Fit Low Sep E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma YgbD {F}(s:state 64 F)si a scratch ctx k v sh:k<>strlit "si" ->shape_of v=sh ->
Ybs5 s si a scratch ctx ->Ybs5(set_var k v s)si a scratch((k,sh)::ctx).
Proof. intros Ne Sh(Si & T & Sc & Floor);split;[apply Yav;assumption|];split;[exact(YiHj s ctx k v sh T Sh)|auto]. Qed.
Lemma Yjfx first ctx k sh e q:k<>strlit "si" ->Yawi first((k,sh)::ctx)q ->Yawi first ctx(Dec k sh e q).
Proof.
intros Ne Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(YES _ _ _ _ _ _ _ _ _ R E)as(v & last & V & Sh & At & Body).
destruct(returned_decl _ _ _ _ _ _ _ E)as(v2 & last2 & V2 & Body2 & ->).
rewrite V in V2;injection V2 as <-;rewrite Body in Body2;injection Body2 as <-.
exact(Rest F start(set_var k v s)last si a scratch ret M At(YgbD s si a scratch ctx k v sh Ne Sh L)Fit Low Sep Body).
Qed.
Lemma Yjfl {F}(s u:state 64 F)si a scratch ctx:locals u=locals s ->globals u=globals s ->
Ybs5 s si a scratch ctx ->Ybs5 u si a scratch ctx.
Proof. intros L G;unfold Ybs5,Ya,YcWF;rewrite L,G;auto. Qed.
Lemma YjfD first ctx off e q:first<=off<96 ->YdU4 ctx e ->Yawi first ctx q ->
Yawi first ctx(Seq(panLang.Store(increment(strlit "si")(n2w off))e)q).
Proof.
intros Off Scalar Rest F start s t si a scratch ret M R L Fit Low Sep E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & Body).
destruct(Ybi _ _ _ _ Put)as(Locs & Globs).
assert(At:reached QG.entry_call start q u)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Put)]).
rewrite(Rest F start u t si a scratch ret M At(Yjfl s u si a scratch ctx Locs Globs L)Fit Low Sep Body).
destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Scalar F s v(proj1(proj2 L))V)as(x & ->).
apply(YaeB s u _ _ _ x(Ybc _ _ _ _(proj1 L))V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End QbkS.

Module QEE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Import QaQW QaTA QU3 Q8l Qh2 Qav.
Import Qa1H Qa1I Qb8c QaSh.
Import QbkS.
Definition YdlL f args:=forall F(start s:state 64 F)vs pc ls rt(z:state 64 F)val a scratch,
mapped start ->mapped s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
reached QG.entry_call start pc(set_locals ls(dec_clock s)) ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->YaG(w2n a+8)(globals s) ->
w2n scratch+40<=w2n a ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z a=memory s a.
Lemma Yry {F} k sh f args q root(start s t:state 64 F)ret:
reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\t=YcP s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
Lemma Yjfw first ctx k sh f args q:k<>strlit "si" ->YdqW f=true ->
preserves_key(strlit "ssz_offs")6 f=true ->YdlL f args ->
Yawi first((k,sh)::ctx)q ->Yawi first ctx(DecCall k sh f args q).
Proof.
intros Diff KeepsHeap KeepsScratch Preserve Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & At & Body & ->).
pose proof(path_mapped _ _ _ _ M R)as Ms;destruct L as(Si & Types & Sc & Floor).
pose proof(Preserve F start s vs pc ls rt z val a scratch M Ms Args Look Visit Sc Floor Low Call)as W.
rewrite(proj1 Ms)in Look.
pose proof(decoder_heap_sound(w2n a+8)f KeepsHeap vs pc ls rt Look(dec_clock s)z val Ms Floor Call)as Fz.
pose proof(Ybw(strlit "ssz_offs")6 f KeepsScratch vs pc ls rt Look(set_locals ls(dec_clock s))z _(proj1 Ms)Call)as Sz.
assert(Base:Ybs5(set_locals(locals s)z)si a scratch ctx)by(exact(conj Si(conj Types(conj(eq_trans Sz Sc)Fz)))).
lazymatch type of Body with evaluate(_,?st)=_=>exact(eq_trans(Rest F start st last si a scratch ret M At(YgbD _ _ _ _ _ _ _ _ Diff Shape Base)Fit Low Sep Body)W)end.
Qed.
End QEE.

Module Qdiw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaC QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbzK {F}(s t:state 64 F)(arr:word 64):=forall a,w2n a<w2n arr ->memory t a=memory s a.
Lemma YgEA {F}(s t:state 64 F)k e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s k(n2w j) ->
8<=w2n arr<=w2n Yy ->0<j<1073741824 ->evaluate(panLang.Store(YaYp k)e,s)=(None,t) ->YbzK s t arr.
Proof.
intros M A I Range J Run;pose proof(YdNu s k arr j A I)as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8)by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(Ysh s t(YaYp k)e _(w2n arr)M Addr);[rewrite Yq by(change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Lemma YiYN {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(YajS,s)=(None,t) ->YbzK s t arr.
Proof.
intros M A I Fit J E;unfold YajS in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(N.eq_dec j 0)as[->|Pos].
- assert(Z:eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 0)))by(cbn[eval loc];rewrite I;reflexivity).
rewrite Z in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity.
- destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i")))as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[exact(YgEA s t _ _ arr j M A I Fit ltac:(lia)E)|rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity].
Qed.
Lemma YlTg {F}(s t:state 64 F)e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->
w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->YbzK s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(Ysh s t(indexed_address(strlit "arr")(strlit "i")16)e _(w2n arr)M(Yud _ _ _ _ _ _ A I));[unfold Ygh;rewrite word_mul_n2w,Yq by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Theorem Ylpy {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->
YbzK s t arr /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite YcB5 in Run.
destruct(YdH _ _ _ _ _ _ Run)as(o & last & Ov & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ya3 _ _ _ _ Body)as(u & Check & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & Maybe & R);destruct(Ya3 _ _ _ _ R)as(z & Put & Bumps).
assert(Me:mapped en)by exact M.
pose proof(Ydf _(YsA 3)Ybzl eq_refl en u _(proj1 Me)Check)as Data.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yav;[discriminate|exact A]);assert(Ie:Ya en(strlit "i")(n2w j))by(apply Yav;[discriminate|exact I]).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl _ Ybzl eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite(QaP.Ybl _ Ybzl eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:Ya v(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl _ YajS eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:Ya v(strlit "i")(n2w j))by(unfold Ya;rewrite(QaP.Ybl _ YajS eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(YP _ _ _ _ Check Me)as Mu;pose proof(YiYN u v arr j Mu Au Iu Fit J Maybe)as P.
pose proof(YlTg v z _ arr j(YP _ _ _ _ Maybe Mu)Av Iv(proj2 Fit)J Put)as W.
destruct(Ya3 _ _ _ _ Bumps)as(y & Prev & Next);destruct(YcU _ _ _ _ Prev)as(pv & Pv & ->);destruct(YcU _ _ _ _ Next)as(iv & Iv0 & ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data)as D;change(memory u=memory s)in D;rewrite D;reflexivity.
- pose proof(YhS(strlit "i")split_row 1 eq_refl s _ I)as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
Theorem Ylpx {F} arr n:forall j(s t:state 64 F),mapped s ->Ya s(strlit "arr")arr ->
Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->
j<=n ->n<1073741824 ->evaluate(While YSG split_row,s)=(None,t) ->YbzK s t arr.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ye9A s j n I C J N)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as <-;intros a _;reflexivity. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ split_row eq_refl _ _ _ Row)as Flow;destruct r;try discriminate;contradiction. }
destruct(Ylpy(dec_clock s)u arr j M A I Fit ltac:(lia)Row)as(W & Id).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl(strlit "arr")split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:Ya u(strlit "count")(n2w n))by(unfold Ya;rewrite(QaP.Ybl(strlit "count")split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
pose proof(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YP _ _ _ _ Row M)Au Id Cu Fit ltac:(lia)N Run)as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End Qdiw.

Module Qdix.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition first_offset_test:=match YbQA with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Lemma YiM7 {F}(s:state 64 F)first:Ya s(strlit "first")first ->
eval s first_offset_test=Some(ValWord(n2w 0)) ->0<w2n(word_lsr first 2).
Proof.
intros V G;rewrite w2n_lsr;change(0<w2n first/4).
destruct(N.lt_ge_cases(w2n first)4)as[Small|Enough];[|lia].
assert(Cases:first=n2w 0 \/ first=n2w 1 \/ first=n2w 2 \/ first=n2w 3).
{ rewrite <-(n2w_w2n first)at 1 2 3 4;assert(w2n first=0 \/w2n first=1 \/w2n first=2 \/w2n first=3)by lia;intuition congruence. }
change(eval s(Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Equal(loc "first")(panLang.Const(n2w 0));
Cmp NotEqual(Op And[loc "first";panLang.Const(n2w 3)])(panLang.Const(n2w 0));Cmp Lower(loc "len")(loc "first")]))=Some(ValWord(n2w 0)))in G.
cbn[eval loc extra.OPT_MMAP]in G;rewrite V in G;destruct Cases as[->|[->|[->| ->]]];
destruct(FLOOKUP(locals s)(strlit "len"))as[[[len]| | ]|]in G;cbn[ValWord word_cmp]in G;
try lazymatch type of G with context[(?a <+ ?b)%w]=>destruct(a <+ b)%w in G end;discriminate G.
Qed.
Theorem Ykb3 {F}(start last:state 64 F):code start=Yi ->
reached QG.entry_call start YaEn last ->
exists count,Ya last(strlit "count")count /\0<w2n count<1073741824.
Proof.
intros C At;destruct(Ye9 _ _ _ _ _ _ Ygcr C At)as(s & Site & q1 & u & [= <-] & D1 & q2 & v & [= <-] & Guard & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Lim & _ & ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V)as(first & -> & Small)end.
assert(Positive:0<w2n(word_lsr first 2)).
{ set(st:=set_var(strlit "first")(ValWord first)s).
apply(YiM7 st first(YaS _ _ _)).
assert(Cs:code st=Yi)by(exact(eq_trans(YlG _ _ _ _ Site)C)).
lazymatch goal with G:evaluate(_,set_var _(ValWord first)s)=(None,?u)|-_=>exact(proj1(YUU st u first_offset_test(n2w 21)Cs G))end. }
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>
assert(I:Ya st(strlit "first")first)by(unfold Ya;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(QaP.Ybl(strlit "first")guard eq_refl u st _ G Logic.I);apply YaS end);
cbn[eval]in V;rewrite I in V;injection V as <- end.
exists(word_lsr first 2);split.
- unfold Ya;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(QaP.Ybl(strlit "count")guard eq_refl _ _ _ E Logic.I);apply YaS end.
- split;[exact Positive|rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in Small;lia].
Qed.
End Qdix.

Module Qdiy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdiw Qdix Qbyy QaeF Qb8c QaX Qav Qat Qabo Qab Qae Qad QrR Qbu Qci Qe7 Qag QLM Qbe QVk.
Lemma Ylpr {F}(s t:state 64 F)ret arr n:mapped s ->
Ya s(strlit "arr")arr ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->0<n<1073741824 ->
evaluate(Ya9R,s)=(Some(panSem.Return ret),t) ->YbzK s t arr.
Proof.
intros M A C Fit N Run;rewrite YcBZ in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & u & [= <-] & U & ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(prev & v & P & V & ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st)in V end.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yav;[discriminate|apply Yav;[discriminate|exact A]]).
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yav;[discriminate|apply Yav;[discriminate|exact C]]).
assert(I:Ya en(strlit "i")(n2w 0))by(apply Yav;[discriminate|apply YaS]).
destruct(Qav.Ydl(While YSG split_row)_ _ _ _(fun st fin r E=>YfQ(While YSG split_row)eq_refl st fin(Some(panSem.Return r))E)V)as(z & Loop & Finish).
pose proof(Ylpx arr n 0 en z M Ae I Ce Fit(N.le_0_l _) (proj2 N)Loop)as Keep.
assert(Az:Ya z(strlit "arr")arr)by(unfold Ya;rewrite(QaP.Ybl(strlit "arr") (While YSG split_row)eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:Ya z(strlit "count")(n2w n))by(unfold Ya;rewrite(QaP.Ybl(strlit "count") (While YSG split_row)eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(YcM _ _ _ _ _ _ Finish)as(last & Put & End).
pose proof(YgEA z last _ _ arr n(YP _ _ _ _ Loop M)Az Cz Fit N Put)as W.
unfold Ycbs in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval last _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem Ylpw {F}(s t:state 64 F)ret arr n:mapped s ->Yo s arr ->8<=w2n arr<=w2n Yy ->
Ya s(strlit "count")(n2w n) ->0<n<1073741824 ->evaluate(YaEn,s)=(Some(panSem.Return ret),t) ->
YbzK s t arr.
Proof.
intros M H Fit Count N Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st u _ val(proj1 M)eq_refl Call)as(h & Hp & _ & _ & -> & Mem & _)end.
change(Yo s h)in Hp;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in Tail end.
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yav;[discriminate|exact Count]).
pose proof(Ylpr en last ret arr n(YP _ _ _ _ Call M) (YaS _ _ _)Ce Fit N Tail)as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
Theorem Yjhz {F}(start s t:state 64 F)ret arr:mapped start ->mapped s ->reached QG.entry_call start YahT s ->
Yo s arr ->8<=w2n arr<=w2n Yy ->evaluate(YahT,s)=(Some(panSem.Return ret),t) ->YbzK s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms)as Cs;change(evaluate(Seq YaEo YabC,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YaEo,s))as[r u]eqn:G in Run.
pose proof(Ydf _(YsA 3)YaEo eq_refl s u r(proj1 M)G)as MG.
destruct r as[r|]in G,MG,Run.
{ injection Run as _ <-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached QG.entry_call start YabC u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(YgP _ _ _ _ Yg9j _ _ _ _ _ Su Run)as(b & last & P & At & _ & Body).
destruct(YfW _ _ _ _ _ P)as(pre & Cut & Before).
pose proof(YP _ _ _ _ G M)as Mu.
pose proof(Ydf _(YsA 3) (before_mark YdYr YabC)eq_refl u pre _(proj1 Mu)Cut)as Clean.
assert(B:Yx b=Yx s)by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:Yo b arr)by(unfold Yo;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(Ykb3 start b Cs At)as(cnt & Count & Limit).
rewrite <-(n2w_w2n cnt)in Count.
assert(Mb:mapped b)by exact(path_mapped _ _ _ _ Ms At).
pose proof(Ylpw b last ret arr(w2n cnt)Mb Hb Fit Count Limit Body)as W.
destruct(YrI _ _ _ _ _ P _ _ Body)as(z & R & Out);rewrite Run in R;injection R as <-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
Theorem Yjhy {F}(start s t:state 64 F)ret arr:mapped start ->
reached QG.entry_call start(Yh guestFn_decode_bytes_list)s ->
Yo s arr ->8<=w2n arr<=w2n Yy ->
evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->YbzK s t arr.
Proof.
intros M R Hp Fit E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YAU _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Cont & Tail).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(YahT,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Yjhz start entry z val arr M Ms Visit Hp Fit Call)as Keep end.
lazymatch type of Tail with evaluate(_,?bound)=_=>pose proof(Ydf _(YbP 3)YhSi eq_refl bound last _(proj1(path_mapped _ _ _ _ M Cont))Tail)as Clean end.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last2 & Args2 & Look2 & Call2 & Tail2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Ms),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Tail in Tail2;injection Tail2 as <-.
intros a Earlier;change(memory last a=memory s a);rewrite(f_equal fst Clean:memory last=memory z);apply Keep,Earlier.
Qed.
End Qdiy.

Module QcfR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Import QaQW QaTA QU3 Q8l Qh2 Qav.
Import Qa1H Qa1I Qb8c QaSh.
Import QbkS.
Import QEE.
Import Qdiy.
Lemma YkJu args:YdlL(strlit "decode_requests")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc(hp & H & Earlier & Fit)Low E.
assert(Fn:FLOOKUP Yi(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(YaZa,One)))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exact(YgTj(set_locals ls(dec_clock s))z scratch hp a val Ms H Sc Low ltac:(lia)Fit E).
Qed.
Lemma YlPY args:YdlL(strlit "decode_bytes_list")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc(hp & H & Earlier & Fit)Low E.
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exact(Yjhy start(set_locals ls(dec_clock s))z val hp M R H ltac:(lia)E a ltac:(lia)).
Qed.
Lemma YiNL e sz lim:sz<>n2w 0 ->YdlL(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim].
Proof.
intros NZ F start s vs pc ls rt z val a scratch M Ms A Look R Sc Floor Low E.
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in A;destruct(eval s e)as[v|]eqn:V in A;[injection A as <-|discriminate A].
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of E with evaluate(_,?st)=_=>exact(f_equal(fun obs=>fst obs a)(YbZe st z val sz(proj1 Ms)eq_refl NZ E))end.
Qed.
End QcfR.

Module Qb1J.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Import QaQW QaTA QU3 Q8l.
Import Qa1H Qa1I Qb8c QaSh.
Import QbkS.
Import Qh2 Qav.
Lemma Yjfz first ctx p q:(forall k,QaP.framed k p=true) ->
arithmetic_read_only(arithmetic_reader 5)p=true ->QcE.falls_through p=true ->
Yawi first ctx q ->Yawi first ctx(Seq p q).
Proof.
intros Frame Safe Fall Rest F start s t si a scratch ret M R(Si & Types & Sc & Floor)Fit Low Sep E.
destruct(YaB p q s t ret Fall E)as(u & Read & Body).
pose proof(Ydf _(YbP 5)p Safe s u _(proj1(path_mapped _ _ _ _ M R))Read)as Data.
assert(At:reached QG.entry_call start q u)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Read)]).
assert(K:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaP.Ybl k p(Frame k)_ _ _ Read Logic.I)).
assert(L:Ybs5 u si a scratch ctx).
{ split;[unfold Ya;rewrite K;exact Si|];split;[intros k sh A v;rewrite K;exact(Types k sh A v)|];rewrite(f_equal snd Data:globals u=globals s);auto. }
rewrite(Rest F start u t si a scratch ret M At L Fit Low Sep Body);exact(f_equal(fun obs=>fst obs a)Data).
Qed.
Definition witness_scan args:=While(Cmp Less(loc "i")(panLang.Const(n2w 3)))(scratch_row args).
Lemma YjfC first ctx args q:ALOOKUP ctx(strlit "i")=None ->Yawi first ctx q ->
Yawi first ctx(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(witness_scan args)q)).
Proof.
intros Fresh Rest F start s t si a scratch ret M R(Si & Types & Sc & Floor)Fit Low Sep E.
destruct(YES _ _ _ _ _ _ _ _ _ R E)as(v & last & Init & _ & Rb & Run);injection Init as <-.
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
assert(No:@Yabt F(fun _=>False)(witness_scan args))by(apply YaSJ;intros x y w Bad;exact(Ywh(scratch_row args)eq_refl _ _ _ Bad)).
destruct(Ydl(witness_scan args)q b last ret No Run)as(u & Loop & Body).
assert(Ru:reached QG.entry_call start q u)by(eapply reached_child;[exact Rb|exact(seq_right_run _ _ _ _ Loop)]).
destruct(YdVJ args 3 scratch a 0 b u Sc ltac:(apply YaS)ltac:(lia)ltac:(lia)ltac:(lia)Loop)as(W & G).
assert(K:forall k,k<>strlit "i" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Ne;assert(Frame:QaP.framed k(witness_scan args)=true)by(change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity).
rewrite(QaP.Ybl k _ Frame _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(L:Ybs5 u si a scratch ctx).
{ split;[unfold Ya;rewrite K by discriminate;exact Si|];split.
- intros k sh A v;rewrite K by(intro Eq;subst k;congruence);exact(Types k sh A v).
- rewrite G;auto. }
pose proof(Rest F start u last si a scratch ret M Ru L Fit Low Sep Body)as End.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v2 & final & Init & Run2 & ->);injection Init as <-;unfold b in Run;rewrite Run in Run2;injection Run2 as <-;exact(eq_trans End W).
Qed.
End Qb1J.

Module QbkT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Import QaQW QaTA QU3 Q8l Qh2 Qav.
Import Qa1H Qa1I Qb8c QaSh.
Import QbkS.
Import QEE.
Import QcfR Qb1J QahB.
Ltac verify_input_tail := repeat first[
apply YjfD;[lia|first[apply Yk0b|apply Yk0h;reflexivity|apply Yk0c;[lia|reflexivity]]|]|
apply Yjfw;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity|first[apply YkJu|apply YlPY|apply YiNL;discriminate]|]|
apply YjfC;[reflexivity|]|
apply Yjfx;[discriminate|]|
apply Yjfz;[intro;reflexivity|vm_compute;reflexivity|reflexivity|]|
apply YjfB].
Theorem YcpG:Yawi 8[]Yagf.
Proof. verify_input_tail. Qed.
Definition YaOK:=match QcN.find_binding(strlit "rq")Yagf with
|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Theorem YlPv:Yawi 40[]YaOK.
Proof. verify_input_tail. Qed.
End QbkT.

Module QcBX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import Qa1I.
Theorem YfMQ {F}(s t:state 64 F)name sh body bytes hp ret:
arena_check YdqW body=true ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(DecCall name sh(strlit "alloc")[panLang.Const bytes]body,s)=(Some(panSem.Return ret),t) ->
YaG(w2n hp+w2n bytes)(globals t).
Proof.
intros Safe M Hp Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & u & Args & Look & Alloc & Run & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z bytes v(proj1 M)eq_refl Alloc)as(p & H & Room & Cap & -> & _ & G);pose proof(YP _ _ _ _ Alloc(M:mapped en))as Mz end.
change(Yo s p)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(Floor:YaG(w2n hp+w2n bytes)(globals z))by(exists(Yaa hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;auto]).
lazymatch type of Run with evaluate(_,?en)=_=>exact(Yp8 _(Ytr _)_(decoder_heap_sound _)body Safe en u _ Mz Floor Run Logic.I)end.
Qed.
Definition payload_fields_body:=match Yh guestFn_decode_payload with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YgB5 {F}(s t:state 64 F)pl ret:mapped s ->Yo s pl ->w2n pl<=w2n Yy ->
evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->YaG(w2n pl+136)(globals t).
Proof.
intros M H Fit E;destruct(YaB Yasr(DecCall(strlit "pl")One(strlit "alloc")[panLang.Const(n2w 136)]payload_fields_body)s t ret eq_refl E)as(a & Gate & Run).
pose proof(Ydf _(YbP 3)Yasr eq_refl s a _(proj1 M)Gate)as Clean.
exact(YfMQ a t _ _ payload_fields_body(n2w 136)pl ret eq_refl(YP _ _ _ _ Gate M)ltac:(unfold Yo;rewrite(f_equal snd Clean:globals a=globals s);exact H)Fit Run).
Qed.
End QcBX.

Module QbIU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import QahB QbkT QEE QbkS QcBX.
Lemma YeA8 {F}(start s t:state 64 F)si ret:reached QG.entry_call start Yagf s ->
Ya s(strlit "si")si ->evaluate(Yagf,s)=(Some(panSem.Return ret),t) ->ret=ValWord si.
Proof.
intros R Si E;assert(Site:prefix_target return_mark[strlit "si"]Yagf=Some(panLang.Return(loc "si")))by reflexivity.
destruct(checked_prefix _ _ _ _ Site _ _ _ _ _ R E)as(b & last & At & Slots & Run).
apply Yuw in Run;change(FLOOKUP(locals b)(strlit "si")=Some ret)in Run;rewrite(Slots _(or_introl eq_refl)),Si in Run;congruence.
Qed.
Theorem YkOb {F}(start s t:state 64 F)si pl scratch raw n ret:
mapped start ->reached QG.entry_call start YUI s ->
Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->
extra.OPT_MMAP(eval s)YadM=Some[ValWord raw;ValWord n] ->evaluate(YUI,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word raw /\
(forall bound:word 64,w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound).
Proof.
intros M Site Si Hp Sc Gap Order Fit A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_payload,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(P:Ya entry(strlit "p")raw)by reflexivity.
assert(L:Ya entry(strlit "len")n)by reflexivity.
destruct(YkOw start entry z raw pl scratch val M Visit P Hp Sc ltac:(lia)Fit Call)as(-> & Raw).
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(install:=b)in * end.
assert(SiB:Ya install(strlit "si")si)by(apply Yav;[discriminate|exact Si]).
assert(PlB:Ya install(strlit "pl")pl)by apply YaS.
pose proof(Ybc install(strlit "si")si(n2w 0)SiB)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbE install u _(loc "pl")si pl Dest PlB Put)as(_ & W & Rest).

assert(At:reached QG.entry_call start Yagf u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(Ybi _ _ _ _ Put)as(Locs & G).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite Locs;exact SiB).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbD(strlit "ssz_offs")_(Ybw(strlit "ssz_offs")6) (Yh guestFn_decode_payload)eq_refl entry z _(proj1 Ms)Call);exact Sc. }
destruct(YgB5 entry z pl(ValWord pl)Ms Hp Fit Call)as(hp & Hz & Room & Cap).
assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact Hz).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/ w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Low Earlier Where;apply(YcpG F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Low|destruct Where as[->|];[left;lia|right;assumption]|exact Tail].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
split;[exact(YeA8 start u last si ret At Siu Tail)|].
split;[change(memory last si=panSem.Word pl);rewrite(Keep si Gap ltac:(lia) (or_introl eq_refl));exact W|];split.
- change(memory last pl=panSem.Word raw);rewrite(Keep pl ltac:(lia)ltac:(lia) (or_intror Order)),Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Raw.
- intros bound Room0;exact(YimH entry z _ raw n bound(proj1 Ms)L Call Room0).
Qed.
End QbIU.

Module Qaen.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7 QbIU.
Definition Ybka {F}(t:state 64 F)ret si pl raw:=ret=ValWord si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word raw.
Lemma YcKY {F}(s t:state 64 F)ret si pl raw:memory t=memory s ->Ybka s ret si pl raw ->Ybka t ret si pl raw.
Proof. unfold Ybka;intros ->;auto. Qed.
Lemma YaAC {F} k sh e q root(start s t:state 64 F)ret:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v u,eval s e=Some v /\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intros At Run;destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & u & Ev & Sh & R & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v2 & u2 & Ev2 & Tail2 & ->);rewrite Ev in Ev2;injection Ev2 as <-;rewrite Tail in Tail2;injection Tail2 as <-;exists v,u;auto.
Qed.
Theorem YkOH {F}(start s t:state 64 F)scratch lo hi rq n base(limit si pl:word 64)ret:
mapped start ->reached QG.entry_call start Ya7d s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s pl ->
Ya s(strlit "si")si ->Ya s(strlit "np")base ->Ya s(strlit "o_pl")lo ->
Ya s(strlit "o_vh")hi ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")n ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n base+w2n n<=w2n limit ->
evaluate(Ya7d,s)=(Some(panSem.Return ret),t) ->
Ybka t ret si pl(base+n2w 44)%w /\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Lo Hi Rq Len Gap Order Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
destruct(YgP _ _ _ _ Yc1s _ _ _ _ _ Site E)as(b & last & Path & At & Slots & Run).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & Data).
destruct(YcLc s pre scratch lo hi rq n base limit C Sc Lo Hi Rq Len ltac:(pose proof(w2n_lt pl);lia)Room Cut)as(-> & Bound).
assert(Keys:forall k,List.In k request_keys ->forall w,Ya s k w ->Ya b k w)by(intros k InK w Word;unfold Ya;rewrite(Slots k InK);exact Word).
assert(Globals:forall key,call_global_check key(preserves_key key 5)Ye0a=true ->FLOOKUP(globals b)key=FLOOKUP(globals s)key).
{ intros key Check;rewrite <-(f_equal snd Data:globals pre=globals b);exact(YbD _ _(Ybw _ 5)_ Check s pre None C Cut). }
assert(Args:extra.OPT_MMAP(eval b)YadM=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]).
{ cbn[YadM extra.OPT_MMAP loc eval].
rewrite(Keys(strlit "np")ltac:(cbn;auto)_ Np),(Keys(strlit "o_pl")ltac:(cbn;auto)_ Lo),(Keys(strlit "o_vh")ltac:(cbn;auto)_ Hi).
change(Some[ValWord(base+(n2w 44+n2w 0))%w;ValWord(hi-n2w 44)%w]=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YkOb start b last si pl scratch(base+n2w 44)%w(hi-n2w 44)%w ret M At(Keys(strlit "si")ltac:(cbn;auto)_ Si)ltac:(unfold Yo;rewrite Globals by reflexivity;exact Hp)ltac:(rewrite Globals by reflexivity;exact Sc)Gap Order Fit Args Run)as(Out & Obj & Raw & Range).
destruct(YrI _ _ _ _ _ Path _ _ Run)as(z & Run2 & Data2);rewrite E in Run2;injection Run2 as <-.
split;[apply(YcKY last t _ _ _ _(f_equal fst Data2));exact(conj Out(conj Obj Raw))|exact(Range limit Bound)].
Qed.
End Qaen.

Module QaOW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qaen Qace Qacf.
Theorem YkOG {F}(start s t:state 64 F)scratch n base(limit si pl:word 64)ret:
mapped start ->reached QG.entry_call start Y1X s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s pl ->
Ya s(strlit "si")si ->Ya s(strlit "np")base ->Ya s(strlit "nlen")n ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n base+w2n n<=w2n limit ->
evaluate(Y1X,s)=(Some(panSem.Return ret),t) ->
Ybka t ret si pl(base+n2w 44)%w /\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Len Gap Order Fit Room E.
destruct(YaAC _ _ _ _ _ _ _ _ _ Site E)as(v0 & t0 & Eval0 & Site0 & E0 & Mem0).
destruct(Yxb _ _ _ _ Eval0)as(lo & ->).
destruct(YaAC _ _ _ _ _ _ _ _ _ Site0 E0)as(v1 & t1 & Eval1 & Site1 & E1 & Mem1).
destruct(Yxb _ _ _ _ Eval1)as(hi & ->).
destruct(YaAC _ _ _ _ _ _ _ _ _ Site1 E1)as(v2 & t2 & Eval2 & Site2 & E2 & Mem2).
destruct(Yxb _ _ _ _ Eval2)as(rq & ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Old:forall k w,k<>strlit "o_rq" ->k<>strlit "o_vh" ->k<>strlit "o_pl" ->Ya s k w ->Ya b k w).
{ intros k w X Y Z H;unfold b;apply Yav;[congruence|apply Yav;[congruence|apply Yav;congruence]]. }
assert(Lo:Ya b(strlit "o_pl")lo)by(unfold b;apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(Hi:Ya b(strlit "o_vh")hi)by(unfold b;apply Yav;[discriminate|apply YaS]).
destruct(YkOH start b t2 scratch lo hi rq n base limit si pl ret M Site2 Sc Hp
(Old(strlit "si")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Si)
(Old(strlit "np")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Np)
Lo Hi ltac:(apply YaS) (Old(strlit "nlen")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Len)
Gap Order Fit Room E2)as(Cells & Range);split;[eapply YcKY;[exact(eq_trans Mem0(eq_trans Mem1 Mem2))|exact Cells]|exact Range].
Qed.
Theorem YkOE {F}(start s t:state 64 F)p wit si ret:
reached QG.entry_call start YbxJ s ->code s=Yi ->Ya s(strlit "p")p ->
Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->
evaluate(YbxJ,s)=(Some(panSem.Return ret),t) ->
exists u last,reached QG.entry_call start Y1X u /\
evaluate(Y1X,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals u=globals s /\
Ya u(strlit "si")si /\Ya u(strlit "np")(p+n2w 16)%w /\Ya u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(YaAC _ _ _ _ _ _ _ _ _ Site E)as(v & last & A & R & Run & M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as <-.
destruct(YaAC _ _ _ _ _ _ _ _ _ R Run)as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in * end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yav;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yav;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in * end.
destruct(YaB YbxK Y1X bound last2 ret eq_refl Run2)as(u & Gate & Tail).
pose proof(Ydf _(YbP 3)YbxK eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaP.Ybl key YbxK eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply YaS|apply Yav;[discriminate|]|assumption].
Qed.
End QaOW.

Module QaOX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qaen QaOW Qads QEE.
Theorem YkNw {F}(start s t:state 64 F)scratch p wit si(limit:word 64)ret:
mapped start ->reached QG.entry_call start Yanu s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->
Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit ->
evaluate(Yanu,s)=(Some(panSem.Return ret),t) ->
Ybka t ret si(Yaa si(n2w 96)) (p+n2w 60)%w /\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc H P O W Low Fit Bound E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 96)val C eq_refl Alloc)as(h & Ptr & Room & Limit & -> & Mem & G)end.
change(Yo s h)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Room.
destruct(YcM _ _ _ _ _ _ Body)as(a & Put & Tail);destruct(Ybi _ _ _ _ Put)as(La & Ga).
assert(Ra:reached QG.entry_call start YbxJ a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yav;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(YkOE start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra))
(Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(Yaa si(n2w 96))))by(rewrite Gb,Ga;exact G).
destruct(YkOG start b done_ scratch(wit-n2w 16)%w(p+n2w 16)%w limit si(Yaa si(n2w 96))ret M Rb ltac:(rewrite Globals,FLOOKUP_UPDATE;exact Sc)ltac:(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity)Sb Np Len Low Room Limit Bound Run)as(Cells & Range).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cells;rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-WORD_ADD_ASSOC,word_add_n2w in Range.
split;[apply(YcKY done_ _ _ _ _ _ MemLast);exact Cells|exact Range].
Qed.
End QaOX.

Module Qdiz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem QaOX Qaen.
Theorem YkOm {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:
mapped start ->reached QG.entry_call start YaPQ s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->
Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->
w2n p+w2n n<=w2n limit ->evaluate(YaPQ,s)=(Some(panSem.Return ret),t) ->
Ybka t ret si(Yaa si(n2w 96)) (p+n2w 60)%w /\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaB YaXy Yb5e s t ret eq_refl E)as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(YcLd s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit & F0 & F1 & Bound).
pose proof(Ydf _(YbP 5)YaXy eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "p")YaXy eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Yb5e a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(YaAC _ _ _ _ _ _ _ _ _ Ra Run)as(v & last & Read & R1 & Run1 & M1).
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as <-.
destruct(YaAC _ _ _ _ _ _ _ _ _ R1 Run1)as(val & last2 & Read2 & R2 & Run2 & M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in * end.
destruct(Yhm _ _ _ Read2)as(w & ->).
assert(Addr:eval b(Yaw1 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ym5 b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yav;[discriminate|apply Yav;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yav;[discriminate|apply YaS]).
destruct(YkNw start en last2 scratch p wit si limit ret M R2 Sca ltac:(change(Yo a si);unfold Yo;rewrite G;exact Hp)Pe O ltac:(apply YaS)Low Fit Bound Run2)as(Cells & Range);split;[exact(YcKY last2 t _ _ _ _(eq_trans M1 M2)Cells)|exact Range].
Qed.
End Qdiz.

Module Qass.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import QU3 Qdiz Qaen.
Theorem YkOa {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:
mapped start ->reached QG.entry_call start(Yh guestFn_decode_stateless_input)s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->
Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->
w2n p+w2n n<=w2n limit ->evaluate((Yh guestFn_decode_stateless_input),s)=(Some(panSem.Return ret),t) ->
Ybka t ret si(Yaa si(n2w 96)) (p+n2w 62)%w /\w2n(p+n2w 94)%w+27<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Low Fit Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaB(Yadc 0) (YHI 1)s t ret eq_refl E0)as(s1 & H0 & E1).
assert(R1:reached QG.entry_call start(YHI 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaB(Yadc 1) (YHI 2)s1 t ret eq_refl E1)as(s2 & H1 & E2).
assert(R2:reached QG.entry_call start(YHI 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaB(Yadc 2) (YHI 3)s2 t ret eq_refl E2)as(s3 & H2 & E3).
assert(R3:reached QG.entry_call start(YHI 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaB(Yadc 3) (YHI 4)s3 t ret eq_refl E3)as(s4 & H3 & E4).
assert(R4:reached QG.entry_call start(YHI 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaB(Yadc 4) (YHI 5)s4 t ret eq_refl E4)as(s5 & H4 & E5).
assert(R5:reached QG.entry_call start(YHI 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaB(Yadc 5) (YHI 6)s5 t ret eq_refl E5)as(s6 & H5 & E6).
assert(R6:reached QG.entry_call start(YHI 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaB(Yadc 6) (YHI 7)s6 t ret eq_refl E6)as(s7 & H6 & E7).
assert(R7:reached QG.entry_call start(YHI 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YUU _ _ _ _ C H0)as(G & ->);destruct(YUU _ _ _ _ C H1)as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcU _ _ _ _ H2)as(v & V & ->);pose proof(Ybc s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in *.
assert(La:Ya a(strlit "len")n)by(apply Yav;[discriminate|exact Len]).
destruct(YcU _ _ _ _ H3)as(v & V & ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in *.
destruct(YUU b _ _ _ C H4)as(_ & ->).
destruct(Ybi _ _ _ _ H5)as(L6 & G6);destruct(Ybi _ _ _ _ H6)as(L7 & G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yav;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
destruct(YkOm start s7 t scratch(p+n2w 2)%w(n-n2w 2)%w si limit ret M R7 ltac:(rewrite G7,G6;exact Sc)ltac:(unfold Yo;rewrite G7,G6;exact Hp)Pb Lb Low Fit Bound E7)as(Cells & Range).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cells,Range;auto.
Qed.
End Qass.

Module QajB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Definition YXM:=match Yh guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
End QajB.

Module QakM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Lemma returning_tail_memory {F}(s t:state 64 F)f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Theorem YkN7 input(start s t:state 64 HostMemory)base scratch ret:
mapped start ->reached QG.entry_call start YXM s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(YXM,s)=(Some(panSem.Return ret),t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Ybka t ret si(Yaa si(n2w 96)) (base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Low Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yb1r input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> & Size & Hnew & Space & Limit & Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YkOa start entry end_ scratch base(n2w(LENGTH input)) (Yaa base(n2w(LENGTH input)+n2w 8)%w) (Yaa base(n2w(LENGTH input)+n2w 8)%w)ret M EndR(eq_trans Snew Sc)Hnew eq_refl eq_refl ltac:(lia)Limit ltac:(unfold Yyj in Space;lia)Run)as(Cells & Range)end.
split;[exact(YcKY end_ last _ _ _ _ Mem Cells)|exact Range].
Qed.
End QakM.

Module Qak2.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qaw QiZ QbP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ffi.
Import HostMemory.
Import SourceSemantics.
Import list.
Definition Ybhf host(st:ffi_state HostMemory):=ffi_state_oracle st=sourceOracle /\ffi_state_ffi_state st=host.
Lemma YjBZ host st config bytes next response:Ybhf host st ->
call_FFI st(SharedMem MappedRead)config bytes=FFI_return next response ->Ybhf host next.
Proof.
intros(Oracle & Data)Read;unfold call_FFI in Read;rewrite Oracle,Data in Read;cbn[sourceOracle sharedOracle]in Read.
change(negb(bool_decide(SharedMem MappedRead=ExtCall(strlit[]))))with true in Read;cbn iota in Read.
destruct(readHost _ _)in Read;[|discriminate Read];destruct(_=?_)in Read;[injection Read as <- <-;split;reflexivity|discriminate Read].
Qed.
Lemma YlaS host vk key addr nb(s t:state 64 HostMemory)r:Ybhf host(panSem.ffi s) ->
sh_mem_load vk key addr nb s=(r,t) ->Ybhf host(panSem.ffi t).
Proof.
intros H E;unfold sh_mem_load in E;destruct(nb=?0)in E;destruct(classical_dec _)in E;try solve[injection E as <- <-;exact H].
all:destruct(call_FFI _ _ _ _)eqn:Read in E;injection E as <- <-;first[exact H|eapply YjBZ;[exact H|exact Read]].
Qed.
Definition YdPj(initial:HostMemory)p := forall(s t:state 64 HostMemory)r,mapped s -> Ybhf initial(panSem.ffi s) ->
evaluate(p,s)=(r,t) -> successful r -> Ybhf initial(panSem.ffi t).
Definition Ykt8(initial:HostMemory)f := forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->
forall(s t:state 64 HostMemory)v,mapped s -> Ybhf initial(panSem.ffi s) -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> Ybhf initial(panSem.ffi t).
Definition read_env initial allow := forall f,allow f=true -> Ykt8 initial f.
Import finite_map.
Import string.

Definition YdAu(p:prog 64) := match p with
| ShMemLoad _ _ _ _|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint Ybjb(allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>Ybjb allow a && Ybjb allow b
| Dec _ _ _ b|While _ b=>Ybjb allow b
| DecCall _ _ f _ b=>allow f && Ybjb allow b
| panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f
| panLang.Call(Some(Some(k,key),None))f _=>allow f
| _=>YdAu p end.
Lemma YjaU initial p : YdAu p=true -> YdPj initial p.
Proof.
destruct p;cbn[YdAu];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
try solve[repeat match type of E with context[match eval _ _ with _=>_ end]=>destruct(eval _ _)as[[[addr]| | ]|]eqn:V in E;try solve[injection E as <- <-;exact A]end;destruct(lookup_kvar _ _ _)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact A];eapply YlaS;[exact A|exact E]];
repeat first[solve[injection E as <- <-;exact A]|

match type of E with context[match ?x with _=>_ end]=>destruct x end].
all: injection E as <- <-;destruct v;exact A.
Qed.

Lemma YlLQ initial g b : YdPj initial b -> YdPj initial(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(bool_decide _);[injection E as <- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as <- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok || exact I];try solve[injection E as <- <-;contradiction].
all: exact(IH(clock u)ltac:(lia)u eq_refl t r(YP _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.

Lemma YgMw initial allow : read_env initial allow -> forall p,Ybjb allow p=true -> YdPj initial p.
Proof.
intros Env p;induction p;cbn[Ybjb];try apply YjaU;try apply IHp;try(intros Check;apply YlLQ,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as <- <-;exact A];destruct(bool_decide _);[|injection E as <- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as <- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YP _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[YdAu]in Check;try discriminate Check.
all: destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
all: pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as <- <-;first[exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact A].
destruct(clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YP _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.

Import finite_map.
Import string.
Definition YdgM(allow:mlstring->bool)f :=
match FLOOKUP Yi f with
| Some(_,(p,_))=>if Ybjb allow p then fun name=>if decide(name=f)then true else allow name else allow
| None=>allow end.
Lemma YiHk initial allow f : read_env initial allow -> read_env initial(YdgM allow f).
Proof.
intros Env;unfold YdgM;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(Ybjb allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(YgMw initial allow Env body Check st t _ M A Run I)end.
Qed.
Definition YgEW:=map strlit["ssz_fail";"ssz_check_offsets";"host_input_byte";"host_input_le32";"precheck_host_ssz_header"].
Definition Yi7k:=fold_left YdgM YgEW(fun _=>false).
Lemma Yi7l host:read_env host Yi7k.
Proof. apply(YoB YdgM(read_env host) (YiHk host));intros f Bad;discriminate Bad. Qed.
End Qak2.

Module Qak3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qak2 Qai7 Qah.
Definition YdMO f:=existsb(fun k=>bool_decide(f=k))YgEW.
Lemma YdMP key:forallb(entry_ok key YdMO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YaOB {F}(s t:state 64 F)key:code s=Yi ->evaluate(Y6e,s)=(None,t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(Yao key YdMO(YdMP key)(Y6e,s)C eq_refl _ _ E). Qed.
Theorem Yb0V host(s t:state 64 HostMemory):mapped s ->Ybhf host(panSem.ffi s) ->
evaluate(Y6e,s)=(None,t) ->Ybhf host(panSem.ffi t).
Proof. intros M Matches E;exact(YgMw host _(Yi7l host)Y6e eq_refl s t None M Matches E Logic.I). Qed.
End Qak3.

Module Qal1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Theorem YiY2 input(start s t:state 64 HostMemory)base scratch ret:
mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Ybka t ret si(Yaa si(n2w 96)) (base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Gap Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaB Y6e YXM s t ret eq_refl E)as(a & Pre & Tail).
assert(Ra:reached QG.entry_call start YXM a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yb0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(YkN7 input start a t base scratch ret M Ra ltac:(unfold Yo;rewrite(YaOB s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(YaOB s a _(proj1 Ms)Pre);exact Sc)Gap Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
End Qal1.

Module Qaui.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Theorem YjBb input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached QG.entry_call start Ygc s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(Ygc,s)=(None,t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Ya t(strlit "si")si /\memory t si=panSem.Word(Yaa si(n2w 96)) /\
memory t(Yaa si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M Site Hp Sc Gap Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygc in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Ybsz L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(YiY2 input start en u base scratch rv M At Hp Sc Gap Fit Al O H Dom Run)as((Eq & Obj & Raw) & Bound);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
split;[apply YaS|exact(conj Obj(conj Raw Bound))].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(Y5r YaGx);[reflexivity|exact E].
Qed.
End Qaui.

Module QalB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import Qa1I.
Definition YdYI {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaG(w2n scratch+32)(globals s).
Definition Ybzo:=match Yh guestFn_ssz_init with Seq g _=>g|_=>panLang.Skip end.
Definition YbQF:=match Yh guestFn_ssz_init with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yg9H f:=bool_decide(f=strlit "alloc" \/ f=strlit "trap_with").
Lemma Yg9I:forallb(entry_ok(strlit "ssz_offs")Yg9H)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yjd3 {F}(s t:state 64 F)ret:mapped s ->YdYI s ->
evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->YdYI t.
Proof.
intros M(old & S & hp & H & Gap & Fit)E.
change(evaluate(Seq Ybzo(Seq(Yk2(strlit "ssz_len_chunk")32)(Seq(Yk2(strlit "ssz_offs")64)YbQF)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ybzo,s))as[r a]eqn:Guard in E.
pose proof(Ydf _(YbP 2)Ybzo eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YP _ _ _ _ Guard M)as Ma;destruct(YaB(Yk2(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b & First & E1).
destruct(YaB(Yk2(strlit "ssz_offs")64)_ b t ret eq_refl E1)as(c & Second & Tail).
destruct(Yr6 a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1 & Hi1 & _ & G1).
set(scratch:=Yaa hp(n2w 32))in *;pose proof(YP _ _ _ _ First Ma)as Mb.
destruct(Yr6 b c _ 64 scratch(proj1 Mb)ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity)Hi1 eq_refl Second)as(Room2 & Hi2 & _ & G2).
pose proof(YP _ _ _ _ Second Mb)as Mc.
assert(Floor:YaG(w2n scratch+32)(globals c))by(exists(Yaa scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(Yao _ _ Yg9I(YbQF,c) (proj1 Mc)eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(Yp8 _(Ytr _)YK9(YazF _)YbQF eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End QalB.

Module Qaku.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Fixpoint declared_literal key(prior:option(word 64))(ds:list(decl 64)):=match ds with
|[]=>prior
|panLang.Decl _ name e::tail=>declared_literal key(if decide(key=name)then match e with panLang.Const w=>Some w|_=>None end else prior)tail
|_::tail=>declared_literal key prior tail end.
Lemma Ygcj {F} key ds(s t:state 64 F)prior:
(forall w,prior=Some w ->FLOOKUP(globals s)key=Some(ValWord w)) ->
evaluate_decls s ds=Some t ->forall w,declared_literal key prior ds=Some w ->FLOOKUP(globals t)key=Some(ValWord w).
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E w Quote.
- injection E as <-;exact(Before w Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn[declared_literal]in Quote;
try solve[destruct(andb _ _)in E;[refine(IH _ _ _ E w Quote);exact Before|discriminate E]|exact(IH s prior Before E w Quote)].
destruct(eval _ _)as[v|]eqn:V in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
refine(IH _ _ _ E w Quote);cbn[set_globals globals];intros x Lit;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Same|Different].
+ subst.
lazymatch type of V with eval _ ?e=_=>destruct e;try discriminate Lit end;injection Lit as <-;destruct(decide(m=m));[exact(eq_sym V)|congruence].
+ destruct(decide _)as[Eq|Ne];[congruence|apply Before,Lit].
Qed.
Theorem Yb1c {F}(s t:state 64 F):
evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord(n2w 0)).
Proof. intro E;refine(Ygcj _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
End Qaku.

Module Qf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Definition Yl9(f:funname):=negb(bool_decide(f=strlit "main")).
Example permanent_sponge_checks:
forallb(YaE YlV Yl9)(functions guestAst)=true /\
excludes_site YlV Yl9 YC9=true /\
YjK[]YC9=true /\YhO YC9=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Y8z {F}(s a b c:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(Yf2,s)=(None,a) ->
evaluate(Ymg,a)=(None,b) ->evaluate(YmB,b)=(None,c) ->
YaG(w2n YF)(globals c).
Proof.
intros M Base Mem Sha Sponge.
pose proof(YP _ _ _ _ Mem M)as Ma;pose proof(YP _ _ _ _ Sha Ma)as Mb.
pose proof(YeIQ s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
pose proof(Yg6h a b _(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as Hb.
destruct(YbI _ _ _ _ _ Sponge Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "keccak_init")=Some([],(Yh guestFn_keccak_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YgeV(set_locals ls(dec_clock b))z _ val(proj1 Mb)Hb ltac:(vm_compute;discriminate)Call)as(_ & Ptr & _).
exists YF;split;[exact Ptr|split;[apply N.le_refl|vm_compute;discriminate]].
Qed.
Theorem YbAh {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
transaction_array_mark p=true ->reached QG.entry_call s p u ->YaG(w2n YF)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(Ym0 YC9 c(w2n YF)Cc _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qf1.

Module QahC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import QalB Qaku Qf1 Qdy QkY.
Definition YdYH:prog 64:=discard "ssz_init" [].
Definition Yab8:=match YC9 with Seq _ tail=>tail|_=>panLang.Skip end.
Definition YL9:=invokes_name(strlit "decode_host_input").
Definition YecM f:=existsb(fun k=>bool_decide(f=k))(map strlit["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition YhhG f:=bool_decide(f=strlit "ssz_init")||YecM f.
Definition Ycfg(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "ssz_init")).
Example workspace_path_checks:
forallb(YaE YL9 YhhG)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_offs")YecM)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_offs")Ycfg)(functions guestAst)=true /\
keeps_key(strlit "ssz_offs")Ycfg Yab8=true /\
forallb(YaE YL9 Qct.writer_family)(functions guestAst)=true /\
excludes_site YlV Yl9 Yab8=true /\
YjK[]Yab8=true /\YhO Yab8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ya0e {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site YL9 YhhG a=true ->
YL9 p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C X Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 workspace_path_checks)_ _ _ _ C X Tail);congruence|eauto].
Qed.
Theorem YckH {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->
YL9 p=true ->reached QG.entry_call s p u ->YdYI u.
Proof.
intros M Base Initial Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ya0e Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(Ya0e Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(Ya0e YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(Ya0e YdYH Yab8 c u p Cc eq_refl Mark T3)as(d & SSZ & T4).
destruct workspace_path_checks as(_ & Pre & Post & PostSafe & Ex & NoInit & Marks & Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(Yao _ _ Pre(YmB,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yao _ _ Pre(Ymg,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yao _ _ Pre(Yf2,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Y8z entry a b c M Base Mem Sha Sponge)as(hp & Hp & Lo & Hi).
assert(Old:YdYI c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbI _ _ _ _ _ SSZ Logic.I)as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YP _ _ _ _ Sponge(YP _ _ _ _ Sha(YP _ _ _ _ Mem M)))).
destruct(Yjd3(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yam _ _ Post Yab8 d p u Cz PostSafe T4));exact Sc|].
refine(Ym0 Yab8 d(w2n scratch+32)Cz _ YL9 Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yab8 d q y Cz NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End QahC.

Module QamF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import QahC Qcfr Qb7X Qf1 Qbi.
Definition Yinf:=forallb(YaE YL9 Yl9)(functions guestAst)=true.
Lemma YchU:Yinf.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded {F} p(s u:state 64 F):code s=Yi ->excludes_site YL9 Yl9 p=true ->
reached p s Ygc u ->False.
Proof. intros C X R;pose proof(YaT _ _ YchU _ _ _ _ C X R)as Bad;discriminate Bad. Qed.
Definition Ybqe(p:prog 64):=forall F(s u:state 64 F),mapped s ->reached p s Ygc u ->panSem.ffi u=panSem.ffi s.
Lemma YjPQ p q:excludes_site YL9 Yl9 p=true ->host_check YdY6 p=true ->
Ybqe q ->Ybqe(Seq p q).
Proof.
intros X Safe Tail F s u M R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst;[exfalso;eapply decoder_excluded;[exact(proj1 M)|exact X|exact More]|].
match goal with Run:evaluate(p,s)=(None,?a) |- _=>exact(eq_trans(Tail F a u(YP _ _ _ _ Run M)More)(Yco6 _ _(YdaC(panSem.ffi s))p Safe s a None M eq_refl Run Logic.I))end.
Qed.
Lemma YjPL k sh e q:Ybqe q ->Ybqe(Dec k sh e q).
Proof.
intros Tail F s u M R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of More with reached _ ?st _ _=>exact(Tail F st u M More)end.
Qed.
Lemma YjPK k sh args q:Ybqe q ->Ybqe(DecCall k sh(strlit "alloc")args q).
Proof.
intros Tail F s u M R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call s _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u(proj1 M) (Yeh _ _ YchU _ _ _ _ _ _(proj1 M)En eq_refl)More)end end.
- lazymatch goal with En:QJ.entry_call s _ _ ?pc _ _ |- _=>
destruct En as(vs & Args & Look & _);rewrite(proj1 M)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Yet Look)as Eq;subst pc end.
lazymatch goal with Run:evaluate(Yh guestFn_alloc,?st)=(Some(panSem.Return ?v),?z) |- _=>lazymatch type of More with reached _ ?bound _ _=>exact(eq_trans(Tail F bound u(YP _ _ _ _ Run M)More)(YdhH st z v(proj1 M)Run))end end.
Qed.
Lemma Yjfa:Ybqe Ygc.
Proof.
intros F s u M R;destruct(Ya5 _ _ _ _ R)as[(_ & <-)|(p & t & Edge & More)];[reflexivity|].
inversion Edge;subst.
- match goal with En:QJ.entry_call s _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u(proj1 M) (Yeh _ _ YchU _ _ _ _ _ _(proj1 M)En eq_refl)More)end end.
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site YL9 Yl9 YaGx=true)|exact More].
exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root Ygc s)Edge)).
Qed.
Lemma YjPV:Ybqe(Seq Ygc Yns).
Proof.
intros F s u M R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & t & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- exact(Yjfa F _ u M More).
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site YL9 Yl9 Yns=true)|exact More].
exact(YN _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root(Seq Ygc Yns)s)Edge)).
Qed.
Theorem Yb3n:Ybqe(Yh guestFn_main).
Proof. repeat first[exact YjPV|apply YjPQ;[reflexivity|vm_compute;reflexivity|]|apply YjPK|apply YjPL]. Qed.
End QamF.

Module QamQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import QahC.
Example decoder_init_exclusion:forallb(YaE YL9 Yjl)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_writer_exclusion:forallb(YaE YL9 QiB.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbQt {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YL9 p=true ->reached QG.entry_call s p u ->Yf4 u.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf2 YpC)x p u)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaT YL9 Yjl decoder_init_exclusion Yf2(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf2,?st)=(None,?a) |- _=>
pose proof(Yyi st a M Base Init)as(hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init)as(_ & _ & _ & _ & BaseA & _);
assert(InitRange:Yf4 a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));
assert(Rel:YWD YpC a 0)by
(apply(Yal0 YpC a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(YakR YpC a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(Yarf YpC a 0 C B Rel YL9 decoder_writer_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QamQ.

Module Qe8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import QFQ.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaE transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->
exists d c,reached root start Ygc d /\evaluate(Ygc,d)=(None,c) /\reached Yns c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->
crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->
crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygc Yns).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ array_excluded_callers Ygc _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qe8.

Module QaME.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen Qabp QaOX QaM Qgk Qav QaX QaC.
Lemma Y7A {F} k sh e q root(start s t:state 64 F)ret:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v u,eval s e=Some v /\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\Yx t=Yx u.
Proof.
intros R Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Ev & Body & ->).
destruct(YES _ _ _ _ _ _ _ _ _ R Run)as(v2 & u2 & Ev2 & Sh & At & Body2).
rewrite Ev in Ev2;injection Ev2 as <-;exists v,u;auto.
Qed.
Lemma YgB3 {F}(start s t:state 64 F)si np len ret:
reached QG.entry_call start Y1X s ->Ya s(strlit "si")si ->Ya s(strlit "np")np ->
Ya s(strlit "nlen")len ->evaluate(Y1X,s)=(Some(panSem.Return ret),t) ->
exists u last lo vh rq,reached QG.entry_call start Ya7d u /\evaluate(Ya7d,u)=(Some(panSem.Return ret),last) /\
Yx t=Yx last /\globals u=globals s /\Ya u(strlit "si")si /\Ya u(strlit "np")np /\Ya u(strlit "nlen")len /\
Ya u(strlit "o_pl")lo /\Ya u(strlit "o_vh")vh /\Ya u(strlit "o_rq")rq.
Proof.
intros Site Si Np Len E;destruct(Y7A _ _ _ _ _ _ _ _ _ Site E)as(v0 & t0 & V0 & R0 & E0 & D0);destruct(Yxb _ _ _ _ V0)as(lo & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R0 E0)as(v1 & t1 & V1 & R1 & E1 & D1);destruct(Yxb _ _ _ _ V1)as(vh & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & t2 & V2 & R2 & E2 & D2);destruct(Yxb _ _ _ _ V2)as(rq & ->).
lazymatch type of E2 with evaluate(_,?u)=_=>exists u,t2,lo,vh,rq end.
split;[exact R2|];split;[exact E2|];split;[exact(eq_trans D0(eq_trans D1 D2))|];split;[reflexivity|].
repeat split;repeat first[apply YaS|apply Yav;[discriminate|]|assumption].
Qed.
End QaME.

Module QaQj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Definition YayG:=Yh guestFn_decode_stateless_input.
Theorem YeNK {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:
mapped start ->reached QG.entry_call start YayG s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->
Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
evaluate(YayG,s)=(Some(panSem.Return ret),t) ->
exists u,reached QG.entry_call start YaPQ u /\evaluate(YaPQ,u)=(Some(panSem.Return ret),t) /\globals u=globals s /\
Ya u(strlit "p")(p+n2w 2)%w /\Ya u(strlit "len")(n-n2w 2)%w /\w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaB(Yadc 0) (YHI 1)s t ret eq_refl E0)as(s1 & H0 & E1).
assert(R1:reached QG.entry_call start(YHI 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaB(Yadc 1) (YHI 2)s1 t ret eq_refl E1)as(s2 & H1 & E2).
assert(R2:reached QG.entry_call start(YHI 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaB(Yadc 2) (YHI 3)s2 t ret eq_refl E2)as(s3 & H2 & E3).
assert(R3:reached QG.entry_call start(YHI 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaB(Yadc 3) (YHI 4)s3 t ret eq_refl E3)as(s4 & H3 & E4).
assert(R4:reached QG.entry_call start(YHI 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaB(Yadc 4) (YHI 5)s4 t ret eq_refl E4)as(s5 & H4 & E5).
assert(R5:reached QG.entry_call start(YHI 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaB(Yadc 5) (YHI 6)s5 t ret eq_refl E5)as(s6 & H5 & E6).
assert(R6:reached QG.entry_call start(YHI 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaB(Yadc 6) (YHI 7)s6 t ret eq_refl E6)as(s7 & H6 & E7).
assert(R7:reached QG.entry_call start(YHI 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YUU _ _ _ _ C H0)as(G & ->);destruct(YUU _ _ _ _ C H1)as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcU _ _ _ _ H2)as(v & V & ->);pose proof(Ybc s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in *.
assert(La:Ya a(strlit "len")n)by(apply Yav;[discriminate|exact Len]).
destruct(YcU _ _ _ _ H3)as(v & V & ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in *.
destruct(YUU b _ _ _ C H4)as(_ & ->).
destruct(Ybi _ _ _ _ H5)as(L6 & G6);destruct(Ybi _ _ _ _ H6)as(L7 & G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yav;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];auto.
Qed.
End QaQj.

Module QbFu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM QaQj Qkx.
Definition YcbH input(start final:state 64 HostMemory)base scratch:=
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists entry last ret,reached QG.entry_call start YayG entry /\
evaluate(YayG,entry)=(Some(panSem.Return ret),last) /\memory final=memory last /\
Ya entry(strlit "p")base /\Ya entry(strlit "len")(n2w(LENGTH input)) /\
FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yo entry si /\
YaBS entry base input 0(Yyj input) /\
w2n scratch+32<=w2n base /\w2n base+Yyj input+8<=w2n si /\w2n si<=w2n Yy /\Yyj input<=134217712.
Theorem YkQv input(start s t:state 64 HostMemory)base scratch ret:
mapped start ->reached QG.entry_call start YXM s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(YXM,s)=(Some(panSem.Return ret),t) ->
YcbH input start t base scratch.
Proof.
intros M R Hp Sc Low Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YgVX input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(Yb1r input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> & Size & Hnew & Space & Limit & Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End QbFu.

Module QbvN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Theorem Yeho {F} input(start s t:state 64 F)scratch p n(limit:word 64)ret:
mapped start ->reached QG.entry_call start YayG s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) -> w2n scratch+8<dimword 64 ->
Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
YaBS s p input 0(w2n n) ->
evaluate(YayG,s)=(Some(panSem.Return ret),t) ->
Y1Y input=18 /\ exists u,reached QG.entry_call start YaPQ u /\ evaluate(YaPQ,u)=(Some(panSem.Return ret),t) /\
globals u=globals s /\Ya u(strlit "p")(p+n2w 2)%w /\Ya u(strlit "len")(n-n2w 2)%w /\
w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit /\
(forall a,a<>scratch ->a<>(scratch+n2w 8)%w ->memory u a=memory s a).
Proof.
intros M R0 Sc Scratch P Len Room Bytes E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaB(Yadc 0) (YHI 1)s t ret eq_refl E0)as(s1 & H0 & E1).
assert(R1:reached QG.entry_call start(YHI 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaB(Yadc 1) (YHI 2)s1 t ret eq_refl E1)as(s2 & H1 & E2).
assert(R2:reached QG.entry_call start(YHI 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaB(Yadc 2) (YHI 3)s2 t ret eq_refl E2)as(s3 & H2 & E3).
assert(R3:reached QG.entry_call start(YHI 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaB(Yadc 3) (YHI 4)s3 t ret eq_refl E3)as(s4 & H3 & E4).
assert(R4:reached QG.entry_call start(YHI 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaB(Yadc 4) (YHI 5)s4 t ret eq_refl E4)as(s5 & H4 & E5).
assert(R5:reached QG.entry_call start(YHI 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaB(Yadc 5) (YHI 6)s5 t ret eq_refl E5)as(s6 & H5 & E6).
assert(R6:reached QG.entry_call start(YHI 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaB(Yadc 6) (YHI 7)s6 t ret eq_refl E6)as(s7 & H6 & E7).
assert(R7:reached QG.entry_call start(YHI 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YUU _ _ _ _ C H0)as(G & ->);destruct(YUU _ _ _ _ C H1)as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcU _ _ _ _ H2)as(v & V & ->);pose proof(Ybc s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in *.
assert(La:Ya a(strlit "len")n)by(apply Yav;[discriminate|exact Len]).
destruct(YcU _ _ _ _ H3)as(v & V & ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in *.
destruct(YUU b _ _ _ C H4)as(Size & ->).
destruct(Ybi _ _ _ _ H5)as(L6 & G6);destruct(Ybi _ _ _ _ H6)as(L7 & G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yav;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).

assert(Nb:Ya b(strlit "len")(n-n2w 2)%w)by apply YaS.
destruct(YMW _ _ _ Size)as(short & fixed & Ns & Fixed & Enough).
change(Ya b(strlit "len")short)in Ns;unfold Ya in Nb,Ns;rewrite Nb in Ns;injection Ns as <-;injection Fixed as <-.
change(w2n(n2w 16:word 64))with 16 in Enough;rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2 in Enough.
assert(Bp:Ya b(strlit "p")(p+n2w 2)%w)by(unfold b,a;apply Yav;[discriminate|apply YaS]).
assert(Read:eval b(YdIm(strlit "p"))=Some(ValWord(n2w(le32 input 2))))by
(apply(YfUR b _ _ input 2 Bp);exact(Yjft s p input 0(w2n n)2 4 Bytes ltac:(lia))).
destruct(YbE _ _ _ _ _ _(Sc:eval b(Var Global(strlit "ssz_offs"))=Some(ValWord scratch))Read H5)as(_ & First & Miss).
assert(A8:eval s6(Yaw1 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval s6(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));(change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity). }
destruct(Yuk _ _ _ _ H6)as(v & V);destruct(Yxb _ _ _ _ V)as(w & ->).
destruct(YbE _ _ _ _ _ _ A8 V H6)as(_ & _ & Other).
destruct(YaB YaXy Yb5e s7 t ret eq_refl E7)as(u & Check & _).
assert(Args:extra.OPT_MMAP(eval s7)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord(n-n2w 2)%w])by(cbn[extra.OPT_MMAP eval loc];rewrite G7,G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)),Lb;reflexivity).
pose proof(proj1(path_mapped _ _ _ _ M R7))as C7.
destruct(YcLd s7 u _ scratch(n2w 16) (n-n2w 2)%w 2(p+n2w 2)%w limit C7 Args ltac:(lia)Check Bound)as(_ & F0 & _).
pose proof(Ydf _(YbP 5)YaXy eq_refl s7 u _ C7 Check)as Data.
assert(Ne:scratch<>(scratch+n2w 8)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by exact Scratch;lia).
rewrite(f_equal fst Data:memory u=memory s7),Other,First in F0 by exact Ne.
injection F0 as Eq;rewrite N.mod_small in Eq by(pose proof(YdDg input 2);change(le32 input 2<18446744073709551616);lia).
split;[unfold Y1Y;change(16 mod dimword 64)with 16 in Eq;lia|].
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];split;[exact Pb|];split;[exact Lb|];split;[exact Bound|].
intros addr Off0 Off8;rewrite Other,Miss by assumption;reflexivity.
Qed.
Theorem Ylkp {F} input(start s t:state 64 F)scratch p n(limit:word 64)ret:
mapped start ->reached QG.entry_call start YayG s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) -> w2n scratch+8<dimword 64 ->
Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
YaBS s p input 0(w2n n) ->
evaluate(YayG,s)=(Some(panSem.Return ret),t) ->
Y1Y input=18.
Proof. intros M At Sc Space P Len Room Bytes Run;exact(proj1(Yeho input start s t scratch p n limit ret M At Sc Space P Len Room Bytes Run)). Qed.
End QbvN.

Module QNI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import QbFu QbvN QaQj Qkx.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E)as(_ & _ & Endian & _);exact Endian end.
Qed.
Lemma YfMq {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->be t=be s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
Theorem YiY3 input(start s t:state 64 HostMemory)base scratch ret:
mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
YcbH input start t base scratch.
Proof.
intros M R Hp Sc Gap Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaB Y6e YXM s t ret eq_refl E)as(a & Pre & Tail).
assert(Ra:reached QG.entry_call start YXM a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yb0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(YkQv input start a t base scratch ret M Ra ltac:(unfold Yo;rewrite(YaOB s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(YaOB s a _(proj1 Ms)Pre);exact Sc)Gap Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YjBc input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached QG.entry_call start Ygc s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(Ygc,s)=(None,t) ->
YcbH input start t base scratch.
Proof.
intros M Site Hp Sc Gap Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygc in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Ybsz L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(YiY3 input start en u base scratch rv M At Hp Sc Gap Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(Y5r YaGx);[reflexivity|exact E].
Qed.
Theorem Yb1F input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
exists base scratch,Yo s base /\ YcbH input(set_clock k s0)t base scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(YckH start s Ygc M Base(Yb1c _ _ D)eq_refl At)as(scratch & Sc & base & Hp & Low & Fit).
destruct(YbQt start s Ygc M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yb3n HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybq5 _ _ _ D))).
exists base,scratch;split;[exact Hp|].
exact(YjBc input start s t base scratch M At Hp Sc Low Fit(YfMq _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Ybi8 _ _ _ _ At)(YaU9 guestAst _ s0 D))Run).
Qed.
Theorem Yjhr input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
Y1Y input=18.
Proof.
intros D At Run;destruct(Yb1F input ctxt s0 k s t D At Run)
as(base & scratch & _ & en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
exact(Ylkp input _ en last scratch base(n2w(LENGTH input))si ret M Visit Sc
ltac:(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia)P Len ltac:(unfold Yyj in Room;lia)Bytes Ev).
Qed.
Corollary YjgY input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
Yyj input<=134217712.
Proof.
intros D At Run;destruct(Yb1F input ctxt s0 k s t D At Run)
as(base & scratch & _ & en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size);exact Size.
Qed.
End QNI.

Module QaPJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->
reached q s p u ->transaction_array_mark p=true ->
exists b,reached attempt_body b p u /\Ya b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yav;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->
forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->
code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->
reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->
exists b,reached attempt_body b p u /\Ya b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs & Args & Look & _)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->
excludes_site transaction_array_mark outside_array_callers handler=true ->
forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->
transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->
forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaT _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End QaPJ.

Module Qa45.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:
attempt_body=Dec(strlit "pl")One(YkL(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:
reached attempt_body s p u ->transaction_array_mark p=true ->
Ya s(strlit "si")si ->memory s si=panSem.Word pl ->
let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u /\Ya v(strlit "pl")pl /\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>
destruct(Yhm _ _ _ H)as(ptr & ->);
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w 0)Si)H)as X;
rewrite(proj1 WORD_ADD_0),M in X;injection X as <- end.
split;[|split;[apply YaS|apply Yav;[discriminate|exact Si]]].
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(a & t & Step & More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya5 _ _ _ _ More)as[(<- & _)|(q & z & Impossible & _)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as <- end;exact More.
Qed.
End Qa45.

Module QaOY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import Qa45 QnN.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers")
[YkL(strlit "si")72;YkL(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists n,Ya s(strlit "n")n /\w2n n<=256.
Proof.
intro E;destruct(YK6 _ _ _ _ _ _ _ E)as(Test & _).
destruct(YMW _ _ _ Test)as(x & n & X & N & Le).
cbn[eval]in X;injection X as <-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:
lookup_code Yi(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->
pc=headers_body /\ls=(FEMPTY |+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_ && _)%bool;[intros E;injection E as <- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:
code s=Yi ->Ya s(strlit "si")si ->
reached attempt_validation s p u ->transaction_array_mark p=true ->
exists arr n en mid ret,
Yj s si 72=panSem.Word arr /\Yj s si 80=panSem.Word n /\w2n n<=256 /\
code en=code s /\memaddrs en=memaddrs s /\memory en=memory s /\globals en=globals s /\Ya en(strlit "arr")arr /\Ya en(strlit "n")n /\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & _)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YkL(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YkL(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yhm _ _ _ A)as(arr & ->);destruct(Yhm _ _ _ B)as(n & ->);injection Args as <-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> & Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;
destruct(returning_header_count _ _ _ E)as(v & V & Le);
change(Some(ValWord n)=Some(ValWord v))in V;injection V as <- end.
split;[exact(Ym5 _ _ _ _(Ybc _ _ _ _ Si)A)|].
split;[exact(Ym5 _ _ _ _(Ybc _ _ _ _ Si)B)|].
repeat split;assumption || reflexivity.
Qed.
End QaOY.

Module Qzq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QnH Qc7 QaF QZ QaJ QT QU QQ.
Open Scope N_scope.

 
Fixpoint stores_at_offsets(key:mlstring) (limit:N) (p:prog 64) : bool :=
match p with
| Seq(Store addr _)tail =>
match YyK key addr with
| Some off => (off <=? limit) && stores_at_offsets key limit tail
| None => false end
| panLang.Return _ => true
| _ => false end.

Theorem YfbK {F} key limit p :
stores_at_offsets key limit p=true -> forall(s t:state 64 F)base r,
mapped s -> Ya s key base -> w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) -> forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
induction p;intros Q st t base r M K Room E a Low;try discriminate Q.
- destruct p1;try discriminate Q;cbn[stores_at_offsets]in Q.
destruct(YyK key e)as[off|]eqn:Addr;[|discriminate Q].
apply andb_true_iff in Q as(Le & Tail);apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store e e0,st))as[res u]eqn:Store.
assert(Frame:locals u=locals st /\ memory u a=memory st a).
{ rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
rewrite(YamU _ _ _ _ _ Addr K)in Store.
destruct(eval st e0);[|injection Store as <- <-;auto].
cbn[ValWord]in Store;rewrite(proj2 M)in Store;destruct(mem_stores _ _ _ _)as[m|]eqn:W;
[|injection Store as <- <-;auto].
injection Store as <- <-;split;[reflexivity|].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yq by lia;lia).
exact(stores_above _ _ _ _ _ B W a Low).
}
destruct Frame as(Loc & Mem);destruct res;[injection E as <- <-;exact Mem|].
rewrite(IHp2 Tail u t base r(YP _ _ _ _ Store M)ltac:(unfold Ya;rewrite Loc;exact K)Room E a Low);exact Mem.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Definition YkaJ p:=p=Yh guestFn_ec_set_infinity \/ p=Yh guestFn_ec_set_affine.
Corollary YeRP {F} p(s t:state 64 F)pt r:
YkaJ p -> mapped s -> Ya s(strlit "pt")pt ->w2n pt+96<=dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n pt ->memory t a=memory s a.
Proof.
intros Init M P Room;apply(YfbK(strlit "pt")64 p);try assumption;[destruct Init as[->| ->];reflexivity|lia].
Qed.
End Qzq.

Module QagT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qat Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Definition YeXR key size p:=forall F(s t:state 64 F)r(base a:word 64),
mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->w2n a<w2n base ->
evaluate(p,s)=(r,t) ->memory t a=memory s a /\globals t=globals s.
Lemma YgPf key size p:arithmetic_read_only(arithmetic_reader 8)p=true ->YeXR key size p.
Proof.
intros Q F s t r base a M H Fit Low E.
pose proof(Ydf _(YbP 8)p Q s t r(proj1 M)E)as D.
unfold Yx in D;injection D as Mem G;rewrite Mem;auto.
Qed.
Lemma record_store key size addr e off:YyK key addr=Some off ->off<size ->YeXR key size(panLang.Store addr e).
Proof.
intros A O F s t r base a M K Fit Low E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YamU _ _ _ _ _ A K)in E.
destruct(eval s e);[|injection E as <- <-;auto];cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)eqn:W;[|injection E as <- <-;auto].
injection E as <- <-;split;[|reflexivity];eapply stores_above;[|exact W|exact Low];rewrite Yq by lia;lia.
Qed.
End QagT.

Module Qbtg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qat Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qaw Qav Qcv.
Ltac header_field_program callee:=
first[apply YbZt;apply(Ydf _(YbP 5));vm_compute;reflexivity
|apply Yeuw;[first[exact callee|apply YeuN;apply(YbP 5);vm_compute;reflexivity]|header_field_program callee]
|apply Ydwu;header_field_program callee|apply Ydwi;header_field_program callee
|apply Ydwf;header_field_program callee|apply YeuW;header_field_program callee].
Lemma YexF {F}:@frame_call F(strlit "hdr_uint_field").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_uint_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_uint_field body];header_field_program(@YXO F).
Qed.
Lemma Yi1i {F}:@frame_call F(strlit "hdr_bytes_field").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_hdr_bytes_field) (One));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_bytes_field body];header_field_program(@YXO F).
Qed.
Lemma Yi1o {F}:@frame_call F(strlit "hdr_raw_field").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_raw_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_raw_field body];header_field_program(@YXO F).
Qed.
Lemma Yi1s {F}:@frame_call F(strlit "hdr_word_field").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_word_field) (One));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_word_field body];header_field_program(@YexF F).
Qed.
Lemma Yi1r {F}:@frame_call F(strlit "hdr_u256_field").
Proof.
apply(YajG _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_u256_field) (Comb[One;One;One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_u256_field body];header_field_program(@YexF F).
Qed.
End Qbtg.

Module QbvO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qat Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qaw Qav Qcv.
Import Qbtg QiZ QSS.
Definition YaTh key size p:=forall F(s t:state 64 F)r(base hp fp sp a:word 64),
mapped s ->Ya s key base ->YaL s hp fp sp ->YbK hp fp sp ->
w2n base+size<=w2n hp ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->successful r ->
YaL t hp fp sp /\memory t a=memory s a.
Lemma YeaX key size p:YeXR key size p ->YaTh key size p.
Proof.
intros Keep F s t r base hp fp sp a M K Ptr O Room Low E Ok.
destruct(Keep F s t r base a M K ltac:(pose proof(w2n_lt hp);lia)Low E)as(Mem & Gl).
split;[unfold YaL;rewrite Gl;exact Ptr|exact Mem].
Qed.
Lemma YeFb {F} f(vs:list(panSem.v 64))pc ls rt(s t:state 64 F)ret hp fp sp:
@frame_call F f ->lookup_code Yi f vs=Some(pc,(ls,rt)) ->mapped s ->YaL s hp fp sp ->
YbK hp fp sp ->evaluate(pc,s)=(Some(panSem.Return ret),t) ->
YaL t hp fp sp /\forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Cal L M P O E;assert(Pre:QsL.framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Cal vs pc ls rt L s s t hp fp sp ret Pre E)as(_ & _ & Pt & (_ & _ & Below) & _).
split;[exact Pt|];intros a Low;apply Below;destruct O as(_ & B & B' & _);lia.
Qed.
Lemma YhDp key size dst f args:(forall F,@frame_call F f) ->
YaTh key size(panLang.Call(Some(Some(Local,dst),None))f args).
Proof.
intros Cal F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:C;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(negb _)eqn:Sh;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _);injection E as <- <-;try contradiction.
lazymatch type of C with evaluate(_,?en)=_=>destruct(YeFb _ _ _ _ _ en z _ hp fp sp(Cal F)L M P O C)as(Pt & Below)end.
split;[exact Pt|apply Below;lia].
Qed.
Lemma YhDq key size dst sh f args q:dst<>key ->(forall F,@frame_call F f) ->YaTh key size q ->
YaTh key size(DecCall dst sh f args q).
Proof.
intros Ne Cal Rest F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as <- <-;contradiction];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:C;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(q,_))as[o last]eqn:Body;injection E as <- <-.
lazymatch type of C with evaluate(_,?en)=_=>destruct(YeFb _ _ _ _ _ en z _ hp fp sp(Cal F)L M P O C)as(Pz & Below);pose proof(YP _ en _ _ C M)as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Rest F b last o base hp fp sp a Mz(Yav _ _ _ _ _ Ne K)Pz O Room Low Body Ok)as(Pl & Mem)end.
split;[exact Pl|exact(eq_trans Mem(Below a ltac:(lia)))].
Qed.
Lemma YhDt key size x y:QaP.framed key x=true ->YaTh key size x ->YaTh key size y ->
YaTh key size(Seq x y).
Proof.
intros Frame X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(x,s))as[o z]eqn:A;destruct o;[injection E as <- <-;exact(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Ok)|].
destruct(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Logic.I)as(Pz & Mem).
assert(Kz:Ya z key base)by(unfold Ya;rewrite(QaP.Ybl _ _ Frame _ _ _ A Logic.I);exact K).
destruct(Y _ _ _ _ _ _ _ _ _(YP _ _ _ _ A M)Kz Pz O Room Low E Ok)as(Pt & End);split;[exact Pt|exact(eq_trans End Mem)].
Qed.
Lemma YhDs key size g x y:YaTh key size x ->YaTh key size y ->YaTh key size(If g x y).
Proof.
intros X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[eapply X|eapply Y];eassumption.
Qed.
End QbvO.

Module Qa89.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qat Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qaw Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Fixpoint arena_record_check key size(allow:mlstring->bool)(p:prog 64):=match p with
|panLang.Store a _=>match YyK key a with Some off=>off<?size|None=>false end
|Seq x y=>QaP.framed key x && arena_record_check key size allow x && arena_record_check key size allow y
|If _ x y=>arena_record_check key size allow x && arena_record_check key size allow y
|DecCall k _ f _ q=>bool_decide(k<>key) && allow f && arena_record_check key size allow q
|panLang.Call(Some(Some(Local,_),None))f _=>allow f
|_=>arithmetic_read_only(arithmetic_reader 8)p end.
Theorem YhDr key size allow:
(forall f,allow f=true ->forall F,@frame_call F f) ->forall p,arena_record_check key size allow p=true ->YaTh key size p.
Proof.
intros Env p;induction p;cbn[arena_record_check];intro Q;try solve[apply YeaX,YgPf;exact Q].
- destruct(YyK key e)as[off|]eqn:A;[|discriminate Q];apply YeaX;apply(record_store _ _ _ _ off A),N.ltb_lt,Q.
- apply andb_true_iff in Q as(Both & R);apply andb_true_iff in Both as(Frame & L);apply YhDt;auto.
- apply andb_true_iff in Q as(L & R);apply YhDs;auto.
- destruct o as[[[[kind dst]|][h|]]|];try destruct kind;try solve[apply YeaX,YgPf;exact Q].
apply YhDp,Env,Q.
- apply andb_true_iff in Q as(Both & Body);apply andb_true_iff in Both as(Ne & Read);apply bool_decide_spec in Ne;apply YhDq;auto.
Qed.
Definition YexN(f:mlstring):=bool_decide(f=strlit "hdr_uint_field" \/f=strlit "hdr_bytes_field" \/ f=strlit "hdr_raw_field" \/f=strlit "hdr_word_field" \/f=strlit "hdr_u256_field").
Lemma Yi1S f:YexN f=true ->forall F,@frame_call F f.
Proof.
unfold YexN;intro Q;apply bool_decide_spec in Q;destruct Q as[->|[->|[->|[->| ->]]]];intro F;
first[apply YexF|apply Yi1i|apply Yi1o|apply Yi1s|apply Yi1r].
Qed.
Definition YemP:=match find_binding(strlit "h")(Yh guestFn_decode_header)with Some q=>q|_=>panLang.Skip end.
Definition YemQ:=YaMt YemP.
Example actual_header_fields:
YemP=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]YemQ /\
arena_record_check(strlit "h")248 YexN YemQ=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YimL:YaTh(strlit "h")248 YemQ.
Proof. apply(YhDr _ _ _ Yi1S), (proj2 actual_header_fields). Qed.
End Qa89.

Module QbB0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QcE QaCw Qaw Qat.
Import Parameters.
Definition Ybsn p:=forall F(s t:state 64 F)hp fp sp ret,
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists hp',w2n hp<=w2n hp' /\YaL t hp' fp sp /\YbK hp' fp sp /\
forall a,w2n a<w2n hp ->memory t a=memory s a.
Lemma YimK:Ybsn YemP.
Proof.
intros F s t hp fp sp ret M P O E;rewrite(proj1 actual_header_fields)in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & A & L & Call & Body & ->).
injection A as <-;rewrite(proj1 M)in L.
destruct(YAB(n2w 248)pc ls rt(dec_clock s)z hp fp sp val(proj1 M)P O L Call)as(-> & Room & Ptr & Ord & Mem).
set(hp':=Yaa hp(n2w 248))in *;change(w2n hp+248<=w2n hp')in Room.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YP _ en _ _ Call M)as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>pose proof(fun a Low=>YimL F b last _ hp hp' fp sp a Mz(YaS _ _ _)Ptr Ord Room Low Body Logic.I)as Keep end.
assert(Pos:0<w2n hp)by(destruct O as(H & _);change(2701131776<=w2n hp)in H;lia).
exists hp';split;[lia|];split;[exact(proj1(Keep(n2w 0)ltac:(change(0<w2n hp);lia)))|];split;[exact Ord|].
intros a Low;exact(eq_trans(proj2(Keep a Low))(f_equal(fun m=>m a)Mem)).
Qed.
Lemma Yi12 k sh e q:Ybsn q ->Ybsn(Dec k sh e q).
Proof.
intros Q F s t hp fp sp r M P O E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & u & _ & Body & ->).
exact(Q F(set_var k v s)u hp fp sp r M P O Body).
Qed.
Lemma Yf6r g q:ordinary_or_raise g=true ->arithmetic_read_only(arithmetic_reader 5)g=true ->
Ybsn q ->Ybsn(Seq g q).
Proof.
intros Fall Read Q F s t hp fp sp r M P O E;destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh g Fall a b _ R)E)as(u & Guard & Body).
pose proof(Ydf _(YbP 5)_ Read _ _ _(proj1 M)Guard)as Eq.
unfold Yx in Eq;injection Eq as Mu Gu.
assert(Pu:YaL u hp fp sp)by(unfold YaL;rewrite Gu;exact P).
destruct(Q F u t hp fp sp r(YP _ _ _ _ Guard M)Pu O Body)as(h & L & Pt & Ot & Frame).
exists h;split;[exact L|];split;[exact Pt|];split;[exact Ot|];intros a B;rewrite Frame,Mu by assumption;reflexivity.
Qed.
End QbB0.

Module QdiA.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map(fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
YaSS(strlit "stp")keccak_lane_offsets(Yh guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes(ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F)ptr ret:
Ya s(strlit "stp")ptr ->evaluate(Yh guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,Yh8(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(Y1c frame(keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(YaId _ _ _ permutation_stores_checked s t _ ptr a P _(or_intror(ex_intro _ _ eq_refl))E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU.
Lemma YlQ8 {F} (s:state 64 F)n i:
Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n<dimword 64 ->
eval s(fst(fst YbHJ))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybc _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n((i+136)mod dimword 64)),(N.leb_spec((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.

Theorem YlQ7 {F} (s t:state 64 F)base n i:
code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(YXF,s)=(None,t) ->
exists end_,
Ya t(strlit "i")(n2w end_) /\end_<=n /\n-end_<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,Yh8(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(clock s)as remaining eqn:Rank;revert s t i Rank.
induction remaining as[remaining IH]using(well_founded_induction N.lt_wf_0).
intros s t i -> C Nw I B Le Fit E;unfold YXF in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(YlQ8 s n i Nw I Le Fit)in E;destruct(N.leb_spec((i+136)mod dimword 64)n)as[More|Done].
2:{ injection E as <-;exists i;pose proof(N.mod_le(i+136)(dimword 64)ltac:(discriminate));split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ywh hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YEy])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya3 _ _ _ _ Body)as(v & Call & Next).
pose proof(Yhv _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
destruct(YcU _ _ _ _ Next)as(w & V & ->);rewrite(Ybc _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock next<=clock s-1)in Fuel.
set(j:=(i+136)mod dimword 64)in *.
assert(J:Ya next(strlit "i")(n2w j))by(unfold j;rewrite <- (@w2n_n2w 64(i+136)),n2w_w2n;exact Inext).
destruct(IH(clock next)ltac:(lia)next t j eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)
ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)J
ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k & Id & Bound & Small & Later & Keep).
exists k.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YdYz(dec_clock s)v(local_arg "stp")YEy base C B Call frame D Own).
Qed.
End QdiA.

Module Qw3.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import alignment.
Import Qff Qat.
Import QaWA QN.
Import Qrn QdiA.
Lemma YlQT {F} (s t:state 64 F)st pad out n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Ybfq,s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & last & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(Ydl YXF Yb8N entry last ret(fun a b v R=>Ywh YXF eq_refl a b _ R)Body)as(u & Loop & Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YlQ7 entry u st n 0 C Ns Z S ltac:(lia)Fit Loop)as(blocks & Idx & Le & Small & Other & W).
pose proof(YbD(strlit "keccak_pad")_(@Ybw F _ 6)YXF eq_refl entry u None C Loop)as Gu.
refine(Yexx u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YdCI frame st Rs(proj1 P))Own).
Qed.
Theorem Yazs {F} (s t:state 64 F)st pad out n ret:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yt1,s)=(Some(panSem.Return ret),t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change Yt1 with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ybgp Ybfq))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value & last & V & Body & ->).
cbn[eval]in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in *.
destruct(YaB Ybgp _ entry last ret eq_refl Body)as(u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ydnn entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu & W).
pose proof(Yhv _ _ _ _ Clear)as Lu.
refine(YlQT u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YaHj entry u _ _ W frame(proj1 P)Own).
Qed.
End Qw3.

Module Q3z.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QqR QaL QZ QT QN QU.
Open Scope N_scope.
Import QG0 QaY Qa0 QaP Qak QaF QaJ Qgk Qf2 QaC QbN QaX Qdr QcE QaB QaM QQ.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaSg QD7 Qav Qh2 QtJ.
Import QaSU QnG Qbc QnH QcJ.
Import Qee QO4 QaDg QaES ProtectedGlobal Qa2 QA2 Qak QaJ QZ.
Import alignment.
Import Qff Qat.
Import QaWA QN.
Import Qrn QAm QDR Qdw Qfk Qam QtR QMr QaL Qae QhD Qdl.
Import Qw3.
Lemma YbmN {F} (s t:state 64 F)src len dst st pad out(n:word 64):
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,YxZ frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw As Ap Rs Rp Ro E frame P Own.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(Yazs entry mid st pad out(w2n n)rv C St Pad _ _(w2n_lt n)As Ap Rs Rp Ro R frame P Own)end.
all:rewrite ?n2w_w2n;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ybts {F} (s t:state 64 F)src len dst st pad out n a:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
apply(YbmN s t src len dst st pad out n C St Pad D L As Ap ltac:(lia)ltac:(lia)Fit E(Yij a(memory s a))).
- unfold YxZ,Yh8,YnM;cbn[Yij cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Q3z.

Module QbFv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ Qam.
Definition YewI f:=forall(vs:list(panSem.v 64))pc ls rt,lookup_code Yi f vs=Some(pc,(ls,rt)) ->Ybsn pc.
Lemma Yk3D f:(forall F,@frame_call F f) ->YewI f.
Proof.
intros Fr vs pc ls rt L F s t hp fp sp ret M P O E.
destruct(YeFb _ _ _ _ _ s t ret hp fp sp(Fr F)L M P O E)as(Pt & Mem).
exists hp;split;[lia|auto].
Qed.
Lemma YldI:YewI(strlit "rlp_list_to_slices").
Proof.
intros vs pc ls rt L F s t hp fp sp ret M P O E.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
rewrite <-(proj1 M)in L;pose proof(Yai s _ _ _ _ _ pc ls rt(proj1 M)Fn L)as BP;rewrite BP in E.
destruct(YazW _ _ _ _ _ _ M P O E)as(n & _ & _ & Room & Pt & Ot & (_ & _ & Low) & _).
eexists;split;[|split;[exact Pt|auto]];eapply N.le_trans;[|exact Room];lia.
Qed.
Lemma Yf6q k sh f args q:YewI f ->Ybsn q ->Ybsn(DecCall k sh f args q).
Proof.
intros Fn Q F s t hp fp sp ret M P O E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & A & L & Run & Body & ->).
rewrite(proj1 M)in L.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Fn vs pc ls rt L F en mid hp fp sp val M P O Run)as(h & Room & Ph & Oh & Below);
pose proof(YP _ en _ _ Run M)as Mm end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Q F b last h fp sp ret Mm Ph Oh Body)as(fin & Space & Pt & Ot & Saved)end.
exists fin;split;[lia|];split;[exact Pt|];split;[exact Ot|].
intros a Low;exact(eq_trans(Saved a ltac:(lia))(Below a Low)).
Qed.
Theorem YimM:Ybsn(Yh guestFn_decode_header).
Proof.
apply Yf6q;[apply Yk3D;intro;apply YaOc|].
apply Yf6r;[reflexivity|vm_compute;reflexivity|].
apply Yf6q;[exact YldI|].
do 3 apply Yi12.
apply Yf6r;[reflexivity|vm_compute;reflexivity|exact YimK].
Qed.
End QbFv.

Module QbbI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qat QaJ Qad Qag.
Definition YdyG(stride:N):exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w stride)];panLang.Const(n2w stride)].
Lemma Yi1L {F}(s:state 64 F)n stride:
Ya s(strlit "n")(n2w n) ->
eval s(YdyG stride)=Some(ValWord(n2w(n*stride+stride))).
Proof.
intro N;cbn[YdyG loc eval extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w stride)+(n2w stride+n2w 0))%w:word 64))=Some(ValWord(n2w(n*stride+stride)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YfpF {F}(s t:state 64 F)key q n stride hp ret:
code s=Yi ->Ya s(strlit "n")(n2w n) ->Yo s hp ->w2n hp<=w2n Yy ->
n*stride+stride<dimword 64 ->
evaluate(DecCall key One(strlit "alloc")[YdyG stride]q,s)=(Some(panSem.Return ret),t) ->
let next:=Yaa hp(n2w(n*stride+stride))in
exists(b last:state 64 F),evaluate(q,b)=(Some(panSem.Return ret),last) /\
code b=Yi /\memaddrs b=memaddrs s /\memory b=memory s /\globals b=globals s |+ (strlit "heap_ptr",ValWord next) /\
Ya b key hp /\(forall k w,k<>key ->Ya s k w ->Ya b k w) /\
w2n hp+(n*stride+stride)<=w2n next /\w2n next<=w2n Yy /\Yx t=Yx last.
Proof.
intros C N H Fit Size E next.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & Args & L & Call & Body & ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yi1L _ _ _ N)in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en mid _ val C eq_refl Call)as(h & Ptr & Room & Cap & -> & Mem & Gl)end.
change(Yo s h)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Size.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,last end.
split;[exact Body|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Call))|];split;[exact Mem|];split;[exact Gl|];split;[apply YaS|].
split;[intros k w Ne Hw;apply Yav;[congruence|exact Hw]|].
auto.
Qed.
Definition YaOn:=match headers_body with Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Theorem YhA6 {F}(s t:state 64 F) (n hp:word 64)ret:
code s=Yi ->Ya s(strlit "n")n ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
let count:=w2n n in let hashes:=Yaa hp(n2w(count*8+8))in let end_:=Yaa hashes(n2w(count*32+32))in
exists(b last:state 64 F),evaluate(YaOn,b)=(Some(panSem.Return ret),last) /\memory b=memory s /\
Ya b(strlit "hs")hp /\Ya b(strlit "hashes")hashes /\Ya b(strlit "n")n /\
Yo b end_ /\count<=256 /\w2n hp+count*8+8<=w2n hashes /\w2n hashes+count*32+32<=w2n end_ /\
w2n end_<=w2n Yy /\code b=Yi /\memaddrs b=memaddrs s /\
globals b=(globals s |+ (strlit "heap_ptr",ValWord hashes)) |+ (strlit "heap_ptr",ValWord end_) /\Yx t=Yx last.
Proof.
intros C N H Fit E count hashes end_.
destruct(returning_header_count _ _ _ E)as(v & V & Cap).
unfold Ya in V;rewrite N in V;injection V as <-.
destruct(YK6 _ _ _ _ _ _ _ E)as(_ & Body).
assert(Nc:Ya s(strlit "n")(n2w count))by(unfold count;rewrite n2w_w2n;exact N).
assert(Sz:count*8+8<dimword 64 /\count*32+32<dimword 64)by(unfold count;change(dimword 64)with 18446744073709551616;lia).
destruct(YfpF s t(strlit "hs")_ count 8 hp ret C Nc H Fit(proj1 Sz)Body)
as(a & z & Tail & Ca & Da & Ma & Ga & Ha & Ka & Ra & Ba & Mz).
assert(Ptr:Yo a hashes)by(unfold Yo;rewrite Ga,FLOOKUP_UPDATE;reflexivity).
destruct(YfpF a z(strlit "hashes")YaOn count 32 hashes ret Ca(Ka(strlit "n") (n2w count)ltac:(discriminate)Nc)Ptr Ba(proj2 Sz)Tail)
as(b & last & Run & Cb & Db & Mb & Gb & Hb & Kb & Rb & Bb & Ml).
exists b,last;split;[exact Run|];split;[exact(eq_trans Mb Ma)|];split;[apply Kb;[discriminate|exact Ha]|].
split;[exact Hb|];split;[apply Kb;[discriminate|apply Ka;[discriminate|exact N]]|].
split;[unfold Yo;rewrite Gb,FLOOKUP_UPDATE;reflexivity|].
fold hashes in Ra;fold end_ in Rb,Bb;fold hashes in Ga;fold end_ in Gb;repeat split;try lia;try assumption;congruence.
Qed.
End QbbI.

Module QbcX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Definition YaVr:=match YaOn with Dec _ _ _(Seq lp _)=>lp|_=>panLang.Skip end.
Definition Yand:=match YaVr with While _ b=>b|_=>panLang.Skip end.
Definition YcSG:=panLang.Load One(indexed_address(strlit "arr")(strlit "i")16).
Definition Yi2F:=Op Add[loc "arr";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Definition YcSE:=panLang.Load One Yi2F.
Definition Yf6A:=indexed_address(strlit "hs")(strlit "i")8.
Definition Ydr1:=indexed_address(strlit "hashes")(strlit "i")32.
Definition Yf6s:=discard "keccak256"[YcSG;YcSE;Ydr1].
Definition Yi1C:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)):prog 64.
Definition header_writes:=Seq(panLang.Store Yf6A(loc "h"))(Seq Yf6s Yi1C).
Example header_iteration_shape:Yand=DecCall(strlit "h")One(strlit "decode_header")[YcSG;YcSE]header_writes.
Proof. reflexivity. Qed.
Definition Ydr2:=map strlit["keccak_st";"keccak_pad"].
Definition Yfq1:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Example header_global_checks:
forallb(fun k=>call_global_check k(preserves_key k 12)Yand)Ydr2=true /\
forallb(fun k=>call_global_check k(preserves_key k 8)header_writes)Yfq1=true /\
forallb(fun k=>call_global_check k(preserves_key k 12)(Yh guestFn_decode_header))Ydr2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yehj {F} ks depth p(s t:state 64 F)r:forallb(fun k=>call_global_check k(preserves_key k depth)p)ks=true ->
code s=Yi ->evaluate(p,s)=(r,t) ->forall k,In k ks ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof. intros Q C E k InK;rewrite forallb_forall in Q;exact(YbD k _(@Ybw F k depth)p(Q _ InK)s t r C E). Qed.
Lemma Yf6B ptr i stride:w2n ptr+i*stride<dimword 64 ->
w2n(Ygh ptr(n2w i)stride)=w2n ptr+i*stride.
Proof. intro Fit;unfold Ygh;rewrite word_mul_n2w,Yq by lia;reflexivity. Qed.
Lemma Yi0v {F}(s t:state 64 F)st pad out a:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s Ydr1=Some(ValWord out) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->
w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(Yf6s,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D As Ap S P Sep Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & val & z & Args & _).
change(extra.OPT_MMAP(eval s)[YcSG;YcSE;Ydr1]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s YcSG);[|discriminate Args];destruct(eval s YcSE)as[w|]eqn:Len;[|discriminate Args].
destruct(Yhm _ _ _ Len)as(n & ->).
exact(Ybts s t YcSG YcSE Ydr1 st pad out n a C St Pad D Len As Ap S P Sep Room E).
Qed.
Theorem Yi2W {F}(s t:state 64 F)hs hashes i st pad a:
mapped s ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=dimword 64 ->
evaluate(header_writes,s)=(None,t) ->memory t a=memory s a /\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M Hs Hashes I St Pad As Ap S P Sep Hroom Droom E.
destruct(Ya3 _ _ _ _ E)as(v & Store & Rest);destruct(Ya3 _ _ _ _ Rest)as(z & Hash & Inc).
destruct(Ybi _ _ _ _ Store)as(Lv & Gv).
assert(Mem:memory v a=memory s a).
{ refine(Ysh s v Yf6A(loc "h") (Ygh hs(n2w i)8) (w2n hs)M(Yud _ _ _ _ _ _ Hs I)_ Store a ltac:(lia)).
rewrite Yf6B by(pose proof(w2n_lt hashes);lia);lia. }
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
assert(Hv:Ya v(strlit "hashes")hashes)by(unfold Ya;rewrite Lv;exact Hashes).
assert(Dpos:w2n(Ygh hashes(n2w i)32)=w2n hashes+i*32)by(apply Yf6B;lia).
pose proof(Yi0v v z st pad(Ygh hashes(n2w i)32)a
(eq_trans(evaluate_code_invariant _ _ _ _ Store)(proj1 M))ltac:(rewrite Gv;exact St)ltac:(rewrite Gv;exact Pad)
(Yud _ _ _ _ _ _ Hv Iv)As Ap S P ltac:(lia)ltac:(lia)Hash)as Kept.
assert(Iz:Ya z(strlit "i")(n2w i))by(unfold Ya;rewrite(Yhv _ _ _ _ Hash);exact Iv).
destruct(YcU _ _ _ _ Inc)as(w & V & ->);rewrite(Ybc _ _ _ _ Iz),word_add_n2w in V;injection V as <-.
split;[exact(eq_trans Kept Mem)|apply YaS].
Qed.
End QbcX.

Module QbMT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh QaC.
Theorem Yi2H {F}(s t:state 64 F)hs hashes hp fp sp i st pad a:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=w2n hp ->
evaluate(Yand,s)=(None,t) ->exists end_,w2n hp<=w2n end_ /\YaL t end_ fp sp /\YbK end_ fp sp /\
memory t a=memory s a /\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M P O Hs Hashes I St Pad As Ap S B Low Room Fit E;rewrite header_iteration_shape in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP Yi(strlit "decode_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_header,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YimM F en z hp fp sp val M P O Call)as(end_ & Grow & Pz & Oz & Kept);
pose proof(YP _ en _ _ Call M)as Mz;
pose proof(Yehj Ydr2 12 _ en z _(proj2(proj2 header_global_checks)) (proj1 M)Call)as Gl end.
lazymatch type of Body with evaluate(_,?b)=_=>set(bound:=b)in * end.
assert(K:forall key w,key<>strlit "h" ->Ya s key w ->Ya bound key w)
by(intros key w Ne H;unfold bound;apply Yav;[congruence|exact H]).
assert(Stb:FLOOKUP(globals bound)(strlit "keccak_st")=Some(ValWord st))by(change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st));rewrite(Gl(strlit "keccak_st")ltac:(cbn;auto));exact St).
assert(Padb:FLOOKUP(globals bound)(strlit "keccak_pad")=Some(ValWord pad))by(change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gl(strlit "keccak_pad")ltac:(cbn;auto));exact Pad).
destruct(Yi2W bound last hs hashes i st pad a Mz(K(strlit "hs")_ ltac:(discriminate)Hs)
(K(strlit "hashes")_ ltac:(discriminate)Hashes) (K(strlit "i")_ ltac:(discriminate)I)Stb Padb As Ap S B Low Room ltac:(pose proof(w2n_lt hp);lia)Body)as(Saved & It).
pose proof(Yehj Yfq1 8 header_writes bound last None(proj1(proj2 header_global_checks)) (proj1 Mz)Body)as Keys.
exists end_;split;[exact Grow|];split.
- change(YaL last end_ fp sp);unfold YaL in *;destruct Pz as(H & Fp & Sp);repeat split;rewrite Keys by(cbn;auto);assumption.
- split;[exact Oz|];split;[exact(eq_trans Saved(Kept a ltac:(lia)))|].
unfold Ya;rewrite YanL by discriminate;exact It.
Qed.
End QbMT.

Module Qbfz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Definition Ybfu:exp 64:=Cmp Less(loc "i")(loc "n").
Lemma YdvD:YaVr=While Ybfu Yand.
Proof. reflexivity. Qed.
Lemma Yi13 {F}(s:state 64 F)i n:i<=n ->n<=256 ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->
eval s Ybfu=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I N;cbn[Ybfu loc eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia || reflexivity.
Qed.
Theorem Yj58 {F}(s t:state 64 F)hs hashes hp fp sp i n st pad a:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->
i<=n ->n<=256 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->
evaluate(YaVr,s)=(None,t) ->exists end_,w2n hp<=w2n end_ /\YaL t end_ fp sp /\YbK end_ fp sp /\
memory t a=memory s a /\Ya t(strlit "i")(n2w n).
Proof.
remember(n-i)as left eqn:Rank;revert s hp i Rank;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros s hp i -> M P O H D I N Le Cap St Pad As Ap S B Sep Room Fit E;rewrite YdvD,evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Yi13 _ _ _ Le Cap I N)in E;destruct(N.ltb_spec i n)as[More|Done].
2:{ injection E as <-;replace n with i by lia;exists hp;split;[lia|auto]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yand,dec_clock s))as[[res|]z]eqn:Step.
{ pose proof(Ywh Yand eq_refl _ _ _ Step)as Flow;destruct res;contradiction || discriminate E. }
destruct(Yi2H(dec_clock s)z hs hashes hp fp sp i st pad a M P O H D I St Pad As Ap S B Sep ltac:(lia)ltac:(lia)Step)
as(end_ & Grow & Pz & Oz & Mem & Iz).
assert(K:forall key w,QaP.framed key Yand=true ->Ya s key w ->Ya z key w)
by(intros key w Check Init;unfold Ya;rewrite(QaP.Ybl key Yand Check _ _ _ Step Logic.I);exact Init).
pose proof(Yehj Ydr2 12 _(dec_clock s)z _(proj1 header_global_checks) (proj1 M)Step)as G.
destruct(IH(n-(i+1))ltac:(lia)z end_(i+1)eq_refl(YP _(dec_clock s)_ _ Step M)Pz Oz
(K(strlit "hs")hs eq_refl H) (K(strlit "hashes")hashes eq_refl D)Iz(K(strlit "n")_ eq_refl N)ltac:(lia)Cap
ltac:(rewrite G by(cbn;auto);exact St)ltac:(rewrite G by(cbn;auto);exact Pad)As Ap S B Sep Room ltac:(lia)E)as(fin & Bigger & Pf & Of & Saved & Ifin).
exists fin;split;[lia|];split;[exact Pf|];split;[exact Of|];split;[exact(eq_trans Saved Mem)|exact Ifin].
Qed.
End Qbfz.

Module Qbhw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Definition Ybfx:=match YaOn with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example header_passes:
YaOn=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YaVr Ybfx) /\
ordinary_or_raise YaVr=true /\arithmetic_read_only(arithmetic_reader 5)Ybfx=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yj57 {F}(s t:state 64 F)hs hashes hp fp sp n st pad a ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "n")(n2w n) ->n<=256 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->
evaluate(YaOn,s)=(Some(panSem.Return ret),t) ->exists end_,w2n hp<=w2n end_ /\YaL t end_ fp sp /\YbK end_ fp sp /\memory t a=memory s a.
Proof.
intros M P O H D N Cap St Pad As Ap S B Sep Span Fit E.
destruct header_passes as(Shape & Ordinary & Read);rewrite Shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(val & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Ydl YaVr Ybfx entry last ret(fun s t v R=>Ywh _ Ordinary s t _ R)Body)as(z & Scan & Link).
assert(K:forall key w,key<>strlit "i" ->Ya s key w ->Ya entry key w)by(intros key w Ne V;apply Yav;[congruence|exact V]).
destruct(Yj58 entry z hs hashes hp fp sp 0 n st pad a M P O
(K(strlit "hs")hs ltac:(discriminate)H) (K(strlit "hashes")hashes ltac:(discriminate)D) (YaS _ _ _)
(K(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap St Pad As Ap S B Sep Span Fit Scan)
as(end_ & Room & Pz & Oz & Mem & _).
pose proof(Ydf _(YbP 5)_ Read _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Scan)(proj1 M))Link)as Eq.
unfold Yx in Eq;injection Eq as Ml Gl.
exists end_;split;[exact Room|];split;[change(YaL last end_ fp sp);unfold YaL;rewrite Gl;exact Pz|].
split;[exact Oz|exact(eq_trans(f_equal(fun m=>m a)Ml)Mem)].
Qed.
End Qbhw.

Module QbbJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Import Qbhw QbRj Qcpf QaOr QnN Qfb QfX Qp0 Qu1 Qb6 Qb3 Qay QaH Qd3 QZ QU.
Definition YcSF:=match FLOOKUP(Ybx5 YbaN)(strlit "rlp_item_total")with
|Some ticks=>Ydd0((2+ticks)*18446744073709551616)|None=>FEMPTY end.
Lemma YexV {F}:@YK0 F YcSF.
Proof.
destruct(YeCe YbaN)as(i & Q);unfold YcSF;rewrite Q.
apply(Yhmu _(Ye2o i(Ye2r _(@Yfha F)_ _ Q)Ydx4)).
Qed.
Definition YbHQ:=match Ybfx with Seq _(Seq(While _ b)_)=>b|_=>panLang.Skip end.
Definition Yc2w p:=YdL(Ybye YcSF)p.
Definition YgBC:=Eval vm_compute in match Yc2w Yand with Some n=>n|_=>0 end.
Definition YgiI:=Eval vm_compute in match Yc2w YbHQ with Some n=>n|_=>0 end.
Example header_body_quotes:Yc2w Yand=Some YgBC /\Yc2w YbHQ=Some YgiI.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YgGw {F} p price:Yc2w p=Some price ->@Ycm F YI p price.
Proof. apply(Ye7 _(Yc7f _(@YexV F))). Qed.
Definition Ya4M p price n:=YI(While Ybfu p)+(YI(While Ybfu p)+price)*n.
Lemma YcMF {F} p price:
nested_stride(strlit "i")p=Some 1 ->nested_stride(strlit "n")p=Some 0 ->
@Ycm F YI p price ->forall(s t:state 64 F)i n r k,mapped s ->
Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->i<=257 ->n<=256 ->
evaluate(While Ybfu p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While Ybfu p)s=Some k ->
k<=Ya4M p price(n-i).
Proof.
intros Inc Const Price s t i n r k M I N Small Cap E Nt W.
refine(YnI YI Ybfu p(fun st j=>mapped st /\Ya st(strlit "n")(n2w n) /\
exists x,x<=257 /\Ya st(strlit "i")(n2w x) /\j=n-x)price _(n-i)s r t _ E Nt k W).
2:{ split;[exact M|];split;[exact N|exists i;auto]. }
intros st j w res u(Map & Count & x & Bnd & Ix & ->)G NZ Clock Body Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Body Ok H)|].
assert(Lt:x<n).
{ cbn[Ybfu loc eval]in G;rewrite Ix,Count in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G;unfold Zs in G.
rewrite !w2n_n2w,!N.mod_small in G by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in G;destruct(N.leb_spec 9223372036854775808 x);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N x)(Z.of_N n));[lia|injection G as <-;contradiction]. }
pose proof(YhS _ _ _ Inc(dec_clock st)_ Ix)as D.
pose proof(YhS _ _ _ Const(dec_clock st)_ Count)as Stay.
rewrite Body in D,Stay;destruct res as[rr|];[destruct rr|];try solve[lia|contradiction].
all:rewrite(proj1 WORD_ADD_0)in Stay;rewrite word_add_n2w in D;exists(n-(x+1));split;[lia|];split;[exact(YP _(dec_clock st)_ _ Body Map)|];split;[exact Stay|exists(x+1);split;[lia|auto]].
Qed.
Example header_step_counters:
nested_stride(strlit "i")Yand=Some 1 /\nested_stride(strlit "n")Yand=Some 0 /\
nested_stride(strlit "i")YbHQ=Some 1 /\nested_stride(strlit "n")YbHQ=Some 0.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbbJ.

Module QM9.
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
Import Ast.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Local Opaque Yi.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QJ.
Lemma Yze {F} p q(s:state 64 F)a b :
YbV s p a -> (forall u,evaluate(p,s)=(None,u) -> YbV u q b) ->
YbV s(Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(left _ _ _ L good J);injection W as <-;change(1+j<=1+(a+b));lia.
- destruct(YaQ YI q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J);pose proof(right _ eq_refl _ _ _ E good H).
injection W as <-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma YaIe {F} key e q(s:state 64 F)b :
(forall v,eval s e=Some v -> evaluate(Assign Local key e,s)=(None,set_var key v s) ->
YbV(set_var key v s)q b) ->
YbV s(Seq(Assign Local key e)q) (1+(YI(Assign Local key e)+b)).
Proof.
intros After;apply Yze.
- intros r t j _ _ W;rewrite Ybn in W;cbn[work_layer]in W;injection W as <-;rewrite N.add_0_r;reflexivity.
- intros u Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];injection E as <-;exact(After _ eq_refl Run).
Qed.

Lemma Y8H {F} root(start:state 64 F)key sh e p(s t:state 64 F)r k n :
reached root start(Dec key sh e p)s -> (forall v,eval s e=Some v -> reached root start p(set_var key v s) -> forall u o h,
evaluate(p,set_var key v s)=(o,u) -> o<>Some TimeOut -> source_work YI p(set_var key v s)=Some h -> h<=n) ->
evaluate(Dec key sh e p,s)=(r,t) -> r<>Some TimeOut -> source_work YI(Dec key sh e p)s=Some k ->
k<=(1+operand_steps e)+n.
Proof.
intros R step E ok W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)eqn:Sh|];try solve[injection W as <-;cbn[YI];lia].
destruct(YaQ YI p(set_var key v s))as[h H].
rewrite <-Ybn in W;change(Ylp(YI(Dec key sh e p)) (source_work YI p(set_var key v s))=Some k)in W;rewrite H in W;destruct(evaluate(p,set_locals(locals s |+ (key,v))s))as[res u]eqn:B.
injection E as <- _;pose proof(step v eq_refl(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V(proj1(bool_decide_spec _)Sh)))_ _ _ B ok H);injection W as <-;apply N.add_le_mono_l;assumption.
all: injection W as <-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
End QM9.

Module QbvP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Import Qbhw QbRj Qcpf QaOr QnN Qfb QfX Qp0 Qu1 Qb6 Qb3 Qay QaH Qd3 QZ QU.
Import QbbJ Qdx QAi QM9 Qrp QSI QaOY Qa45 Qat.
Definition Yb0n:=Assign Local(strlit "i")(panLang.Const(n2w 1)):prog 64.
Definition Yb0p:=panLang.Return(panLang.RStruct[loc "hs";loc "hashes"]):prog 64.
Definition Yi2d:=While Ybfu YbHQ.
Example header_links_exact:Ybfx=Seq Yb0n(Seq Yi2d Yb0p).
Proof. reflexivity. Qed.
Definition small_quote:=YdL(fun _=>None).
Lemma Ycbc {F} p price:small_quote p=Some price ->@Ycm F YI p price.
Proof. apply(Ye7(fun _=>None));intros f ps b sh n D H;discriminate H. Qed.
Definition YaK6 p:=match small_quote p with Some price=>price|_=>0 end.
Definition YexR:=1+(YaK6 Yb0n+(1+(Ya4M YbHQ YgiI 255+YaK6 Yb0p))).
Definition Yf6v:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Ya4M Yand YgBC 256+YexR)).
Lemma Yi2e {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->
Qdx.YbV s Ybfx YexR.
Proof.
intros M N Cap;rewrite header_links_exact;unfold YexR;apply Yze.
- exact(fun r t k=>@Ycbc F Yb0n(YaK6 Yb0n)eq_refl s r t k M).
- intros u Assigned;destruct(YcU _ _ _ _ Assigned)as(w & V & ->);injection V as <-.
eapply YGN;[exact M| |exact(@Ycbc F Yb0p(YaK6 Yb0p)eq_refl)].
intros r t k E Good W;destruct header_step_counters as(_ & _ & Inc & Stay).
eapply N.le_trans;[exact(YcMF _ _ Inc Stay(@YgGw F _ _(proj2 header_body_quotes))
(set_var(strlit "i")(ValWord(n2w 1))s)t 1 n r k M(YaS _ _ _) (Yav s(strlit "i")_(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap E Good W)|].
unfold Ya4M;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma Yi2n {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->
Qdx.YbV s YaOn Yf6v.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply Yqr;[|exact E|exact Nt|exact W];intros v V;injection V as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yav;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(Yze YaVr Ybfx en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite YdvD in Run,Work;destruct header_step_counters as(Inc & Stay & _).
eapply N.le_trans;[exact(YcMF _ _ Inc Stay(@YgGw F _ _(proj1 header_body_quotes))
en z 0 n out j M(YaS _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Ya4M;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(Yi2e z n(YP _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaP.Ybl(strlit "n")YaVr eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
End QbvP.

Module QbbK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Import Qbhw QbRj Qcpf QaOr QnN Qfb QfX Qp0 Qu1 Qb6 Qb3 Qay QaH Qd3 QZ QU.
Import QbbJ Qdx QAi QM9 Qrp QSI QaOY Qa45 Qat.
Import QbvP.
Definition Yarp:=match headers_body with Seq g _=>g|_=>panLang.Skip end.
Definition header_allocation k stride q:=DecCall k One(strlit "alloc")[YdyG stride]q.
Definition YdyK:=header_allocation(strlit "hashes")32 YaOn.
Definition YcoA:=header_allocation(strlit "hs")8 YdyK.
Definition Ycov:=Eval vm_compute in match Ybye YcSF(strlit "alloc")with Some x=>x|_=>0 end.
Example header_alloc_price:Ybye YcSF(strlit "alloc")=Some Ycov.
Proof. vm_compute;reflexivity. Qed.
Definition YbTJ k stride tail n:=YI(header_allocation k stride tail)+(Ycov+n).
Lemma Ycwk {F}(s:state 64 F)key stride q grade n:
key<>strlit "n" ->mapped s ->Ya s(strlit "n")(n2w n) ->
(forall u:state 64 F,mapped u ->Ya u(strlit "n")(n2w n) ->Qdx.YbV u q grade) ->
Qdx.YbV s(header_allocation key stride q)(YbTJ key stride q grade).
Proof.
intros Ne M N Q;apply(Ye1p _ _ _ _ _ _ _ s(fun _ _=>True));[exact M| |].
- intros ps b rt ls Decl;split;[|auto].
intros r t k;exact(Yc7f _(@YexV F)_ _ _ _ _ Decl header_alloc_price(set_locals ls(dec_clock s))r t k M).
- intros u v Mu _;apply Q;[exact Mu|apply Yav;[exact Ne|exact N]].
Qed.
Lemma YexK {F}(s u:state 64 F):evaluate(Yarp,s)=(None,u) ->
exists n,u=s /\Ya s(strlit "n")(n2w n) /\n<=256.
Proof.
change(Yarp)with(If(Cmp Lower(panLang.Const(n2w 256))(loc "n"))(Raise(strlit "BlockErr")(panLang.Const(n2w 1)))panLang.Skip).
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp Lower(panLang.Const(n2w 256))(loc "n")))as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP _ _);try discriminate;destruct(_ && _)%bool;discriminate.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= <-];apply Bool.negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
destruct(YMW _ _ _ G)as(x & y & X & Y & Size);injection X as <-.
exists(w2n y);rewrite n2w_w2n;auto.
Qed.
Definition Yfz4:=1+(YaK6 Yarp+
YbTJ(strlit "hs")8 YdyK(YbTJ(strlit "hashes")32 YaOn Yf6v)).
Theorem YhU8 {F}:@Ycm F YI headers_body Yfz4.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yarp YcoA)in E,W.
refine(Yze Yarp YcoA s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Ycbc F Yarp(YaK6 Yarp)eq_refl s r t k M).
- intros u G;destruct(YexK _ _ G)as(n & -> & N & Cap).
apply(Ycwk _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Ycwk _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(Yi2n b n Mb Nb Cap).
Qed.
End QbbK.

Module QaTB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Definition YFf:=match YaqK with DecCall _ _ _ _(Dec _ _ _(Seq(While g b)_))=>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip)end.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Definition row_work:=4621034542786344334083133964418385287093167.
Lemma YfL9 {F}:@Ycm F YI(snd YFf)row_work.
Proof. apply(Ye7 YaFu YaMl);vm_compute;reflexivity. Qed.
End QaTB.

Module Qa1J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Lemma Yez2 {F} guard body base key scale stride byte b :
(forall(s t:state 64 F)r,evaluate(body,s)=(r,t) ->(r=None \/ r=Some panSem.Continue) -> exists v,eval s(Yba0 byte(indexed_address base key scale))=Some v) ->
nested_stride base body=Some 0 -> nested_stride key body=Some stride ->
0<stride*scale<=32 -> @Ycm F YI body b ->
let cost:=YI(While guard body)in @Ycm F YI(While guard body) (cost+(cost+b)*Yj2(stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set(rank:=fun st:state 64 F=>1+YZx base key scale stride st).
assert(bound:h<=cost+(cost+b)*rank s).
{ eapply(YnI YI guard body(fun st k=>mapped st /\ k=rank st)b);
[|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u[Map ->]G nz clk B nt.
split;[intros j;exact(price(dec_clock st)res u j Map B nt)|].
destruct res as[res|];[destruct res|];try solve[unfold rank;lia].
all: destruct(read _ _ _ B ltac:(auto))as[val V];
destruct(Y5V _ _(dec_clock st)_(proj2 Map)V)as(w & A & inside);
destruct(YajT _ _ _ _ _ A)as(p & i & P & I & Eq);injection Eq as ->.
- pose proof(YhS _ _ _ step(dec_clock st)i I)as delta;rewrite B in delta;exact(False_ind _ delta).
- pose proof(YhS _ _ _ base_fixed(dec_clock st)p P)as p';rewrite B,(proj1 WORD_ADD_0)in p'.
pose proof(YhS _ _ _ step(dec_clock st)i I)as i';rewrite B in i'.
exists(rank u);split;[|split;[exact(YP _ _ _ _ B Map)|reflexivity]].
unfold rank,YZx;rewrite(Yud _ _ _ _ _ scale p' i'),Yans.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn[ValWord];apply N.add_lt_mono_l,Y9M;assumption.
}
unfold rank,YZx in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold Yj2;destruct(eval s _)as[[[w]|fs|nm fs]|];try lia.
unfold Ywx;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Lemma Yemw {F}(s t:state 64 F)r:evaluate(snd YFf,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->
exists v,eval s(Yba0 false(indexed_address(strlit "slice_arr")(strlit "i")16))=Some v.
Proof.
intros E Active;change(snd YFf)with(match snd YFf with Seq a b=>Seq a b|p=>p end)in E.
lazymatch type of E with _=>set(a:=match snd YFf with Seq a _=>a|_=>panLang.Skip end);set(b:=match snd YFf with Seq _ b=>b|_=>panLang.Skip end);change(evaluate(Seq a b,s)=(r,t))in E end.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn a)in E;unfold a in E;cbn[snd YFf YaqK Yh guestFn_nodedb_build body evaluate_body extra.OPT_MMAP]in E.
destruct(eval s(Yba0 false(indexed_address(strlit "slice_arr")(strlit "i")16)))as[v|]eqn:V;[eauto|].
change(eval s(panLang.Load One(indexed_address(strlit "slice_arr")(strlit "i")16))=None)in V.
change(eval s(panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]))=None)in V;rewrite V in E;destruct Active as[->| ->];discriminate.
Qed.
Lemma YfL8 {F}:let g:=fst YFf in let b:=snd YFf in
@Ycm F YI(While g b) (YI(While g b)+(YI(While g b)+row_work)*Yj2 16).
Proof.
apply(Yez2 _ _(strlit "slice_arr")(strlit "i")16 1 false row_work);
[apply Yemw|reflexivity|reflexivity|split;reflexivity || discriminate|apply YfL9].
Qed.
End Qa1J.

Module Qa46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfX QaJx.
Import QeI Qb3 QQ Qay.
Lemma YilA {F}:@Ysi F YUo 64.
Proof.
intros s r t M E Nt;destruct(FLOOKUP(locals s)(strlit "cap"))as[[[cap]| | ]|]eqn:C.
1:exact(YfwO Ybdz(strlit "cap")64 s cap r t C ltac:(apply LSL_LIMIT;reflexivity)E Nt).
all: change(evaluate(While Ybdz(YbqO(strlit "cap")),s)=(r,t))in E;
rewrite(evaluate_eqn(While _ _))in E;cbn[evaluate_body]in E;
cbn[Ybdz YUo Yh guestFn_nodedb_build body eval]in E;rewrite C in E;injection E as <- <-;lia.
Qed.
Definition Ycly:=YlO YUo 64.
Lemma YdqC {F}:@Ycm F YI YUo Ycly.
Proof. exact(YbAa YUo 64 eq_refl YilA). Qed.
End Qa46.

Module Qa3P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import Qiz QaTB Qa1J Qa46 Qb3 QQ.
Definition YfL4(g:exp 64)(b:prog 64):=
match g with Cmp _(Var Local k)_ =>Some(if bool_decide(k=strlit "cap")then Ycly
else(YI(While g b)+row_work)*Yj2 16)|_=>None end.
Definition Ycky f:=if bool_decide(f=strlit "htab_new")then Some 163065 else None.
Definition YiKA:=normal_quote_using YfL4 Ycky(Yh guestFn_nodedb_build).
Definition YfX1:=Eval vm_compute in match YiKA with Some n=>n|None=>0 end.
Lemma YdqB {F}:@Ydk F Ycky.
Proof.
intros f ps p sh n D;unfold Ycky;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;subst f|discriminate].
intros[= <-];apply(YaMl _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
Theorem YiKB {F}:@Ycm F YI(Yh guestFn_nodedb_build)YfX1.
Proof.
apply(@YAk F YfL4 Ycky YdqB);
[|vm_compute;reflexivity].
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra[= <-]s r t k M E Nt W;pose proof(@YdqC F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra[= <-];exact YfL8.
Qed.
End Qa3P.

Module QMd.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QBx Qaxk QbbK QaOY.
Import QaoU Qa3P.
Definition YboL f:=if bool_decide(f=strlit "validate_headers")then Some Yfz4 else if bool_decide(f=strlit "nodedb_build")then Some YfX1 else YaFu f.
Lemma Yegd {F}:@Ydk F YboL.
Proof.
intros f args p sh n D;unfold YboL;destruct(bool_decide(f=strlit "validate_headers"))eqn:B.
2:{ destruct(bool_decide(f=strlit "nodedb_build"))eqn:Db;[|exact(YaMl _ _ _ _ _ D)].
apply bool_decide_spec in Db;subst f;intros[= <-].
rewrite(proj2(proj2 database_declarations))in D;injection D as _ <- _;apply YiKB. }
apply bool_decide_spec in B;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;apply YhU8.
Qed.
Definition YcKL si ph eb f:=
if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Yfhy else YboL f.
Definition Yfz1 si ph eb:=YdL(YcKL si ph eb) (Yh guestFn_run_attempt).
Definition YdlW f:=
if bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init")
then Some(0,[f])else option_map Y4v(if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Yfhy else YboL f).
Definition YboK:=Eval vm_compute in match fine_open_quote YdlW(Yh guestFn_run_attempt)with
|Some(n,_)=>n|None=>0 end.
Example capped_structure:fine_open_quote YdlW(Yh guestFn_run_attempt)=Some(YboK,map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Lemma YhU4 si ph eb f:YU1(Ybim si ph eb) (YdlW f) (YcKL si ph eb f).
Proof.
unfold YdlW,YcKL;destruct(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yaew;
intros t[= <-];unfold open_value,Ybim;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem YhU3 si ph eb:Yfz1 si ph eb=Some(YboK+si+ph+eb).
Proof.
pose proof(YcQi _ _ _(YhU4 si ph eb)_ _ capped_structure)as Eq;unfold Yfz1.
rewrite Eq;change(Some(YboK+(si+(ph+(eb+0))))=Some(YboK+si+ph+eb));f_equal;lia.
Qed.
Local Opaque guestAst Yi YboK YboL.
Theorem YhVd {F} root(start:state 64 F)si ph eb:
Ycj root start(Yh guestFn_state_init)si ->
Ycj root start(Yh guestFn_payload_header)ph ->
Ycj root start(Yh guestFn_execute_block)eb ->
Ycj root start(Yh guestFn_run_attempt) (YboK+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YSo root start _(YcKL si ph eb)_ _ _(YVN _) (YhU3 si ph eb)).
intros f ps p sh n D;unfold YcKL;destruct attempt_decls as(S & P & E & V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _ <- _;exact Si. }
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B3.
{ apply bool_decide_spec in B3;subst f;intros[= <-];rewrite V in D;injection D as _ <- _;apply Yfu;exact(YlIM _ versioned_scan_checked). }
intros Price;apply Yfu;exact(Yegd _ _ _ _ _ D Price).
Qed.
End QMd.

Module Qa0P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen Qabp QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Theorem YkIF {F}(start s t:state 64 F)p wit si ret:
reached QG.entry_call start YbxJ s ->code s=Yi ->Ya s(strlit "p")p ->
Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->
evaluate(YbxJ,s)=(Some(panSem.Return ret),t) ->
exists u last,reached QG.entry_call start Y1X u /\
evaluate(Y1X,u)=(Some(panSem.Return ret),last) /\Yx t=Yx last /\globals u=globals s /\
Ya u(strlit "si")si /\Ya u(strlit "np")(p+n2w 16)%w /\Ya u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Y7A _ _ _ _ _ _ _ _ _ Site E)as(v & last & A & R & Run & M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as <-.
destruct(Y7A _ _ _ _ _ _ _ _ _ R Run)as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in * end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yav;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yav;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in * end.
destruct(YaB YbxK Y1X bound last2 ret eq_refl Run2)as(u & Gate & Tail).
pose proof(Ydf _(YbP 3)YbxK eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaP.Ybl key YbxK eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply YaS|apply Yav;[discriminate|]|assumption].
Qed.
Theorem YfpT {F}(start s t:state 64 F)scratch p wit si ret:
mapped start ->reached QG.entry_call start Yanu s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->
Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->evaluate(Yanu,s)=(Some(panSem.Return ret),t) ->
exists b last,reached QG.entry_call start Y1X b /\evaluate(Y1X,b)=(Some(panSem.Return ret),last) /\
Yx t=Yx last /\globals b=globals s |+ (strlit "heap_ptr",ValWord(Yaa si(n2w 96))) /\
w2n si+96<=w2n(Yaa si(n2w 96)) /\w2n(Yaa si(n2w 96))<=w2n Yy /\Ya b(strlit "si")si /\
Ya b(strlit "np")(p+n2w 16)%w /\Ya b(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 96)val C eq_refl Alloc)as(h & Ptr & Room & Limit & -> & Mem & G)end.
change(Yo s h)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Room.
destruct(YcM _ _ _ _ _ _ Body)as(a & Put & Tail);destruct(Ybi _ _ _ _ Put)as(La & Ga).
assert(Ra:reached QG.entry_call start YbxJ a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yav;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(YkIF start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra))
(Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(Yaa si(n2w 96))))by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];auto.
Qed.
End Qa0P.

Module QbFw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import Qa0P QaF.
Theorem Ygwy {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:
mapped start ->reached QG.entry_call start YaPQ s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->
w2n p+w2n n<=w2n limit ->evaluate(YaPQ,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached QG.entry_call start Yanu u /\evaluate(Yanu,u)=(Some(panSem.Return ret),last) /\
Yx t=Yx last /\globals u=globals s /\Ya u(strlit "p")p /\Ya u(strlit "o_npr")(n2w 16) /\
Ya u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit /\memory u=memory s.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaB YaXy Yb5e s t ret eq_refl E)as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(YcLd s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit & F0 & F1 & Bound).
pose proof(Ydf _(YbP 5)YaXy eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaP.Ybl(strlit "p")YaXy eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Yb5e a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Y7A _ _ _ _ _ _ _ _ _ Ra Run)as(v & last & Read & R1 & Run1 & M1).
destruct(Yhm _ _ _ Read)as(w & ->);pose proof(Ym5 a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as <-.
destruct(Y7A _ _ _ _ _ _ _ _ _ R1 Run1)as(val & last2 & Read2 & R2 & Run2 & M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in * end.
destruct(Yhm _ _ _ Read2)as(w & ->).
assert(Addr:eval b(Yaw1 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ym5 b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yav;[discriminate|apply Yav;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yav;[discriminate|apply YaS]).
exists en,last2,wit;split;[exact R2|];split;[exact Run2|];split;[exact(eq_trans M1 M2)|];split;[exact G|].
split;[exact Pe|];split;[exact O|];split;[apply YaS|split;[exact Bound|exact(f_equal fst Data)]].
Qed.

Import QnN QU3 Qak QaF.
Theorem Yh8Q {F}(start s t:state 64 F)p wit si ret:
reached QG.entry_call start YbxJ s ->code s=Yi ->Ya s(strlit "p")p ->
Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->
evaluate(YbxJ,s)=(Some(panSem.Return ret),t) ->
exists u last,reached QG.entry_call start Y1X u /\
evaluate(Y1X,u)=(Some(panSem.Return ret),last) /\Yx t=Yx last /\globals u=globals s /\
Ya u(strlit "si")si /\Ya u(strlit "np")(p+n2w 16)%w /\Ya u(strlit "nlen")(wit-n2w 16)%w /\memory u=memory s /\44<=w2n(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Y7A _ _ _ _ _ _ _ _ _ Site E)as(v & last & A & R & Run & M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as <-.
destruct(Y7A _ _ _ _ _ _ _ _ _ R Run)as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in * end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yav;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yav;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in * end.
destruct(YaB YbxK Y1X bound last2 ret eq_refl Run2)as(u & Gate & Tail).
pose proof(Ydf _(YbP 3)YbxK eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaP.Ybl key YbxK eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
assert(EnLen:Ya bound(strlit "nlen")(wit-n2w 16)%w)by apply YaS.
destruct(YUU bound u _ _ C Gate)as(Test & Same).
destruct(YMW _ _ _ Test)as(x & y & X & Y & Enough).
change(Ya bound(strlit "nlen")x)in X;unfold Ya in X,EnLen;rewrite EnLen in X;injection X as <-;injection Y as <-.
split;[|split;[|split;[|split;[exact(f_equal fst D)|exact Enough]]]];apply K;unfold bound,en;repeat first[apply YaS|apply Yav;[discriminate|]|assumption].
Qed.
Theorem YfpU {F}(start s t:state 64 F)scratch p wit si ret:
mapped start ->reached QG.entry_call start Yanu s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->
Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->evaluate(Yanu,s)=(Some(panSem.Return ret),t) ->
exists b last,reached QG.entry_call start Y1X b /\evaluate(Y1X,b)=(Some(panSem.Return ret),last) /\
Yx t=Yx last /\globals b=globals s |+ (strlit "heap_ptr",ValWord(Yaa si(n2w 96))) /\
w2n si+96<=w2n(Yaa si(n2w 96)) /\w2n(Yaa si(n2w 96))<=w2n Yy /\Ya b(strlit "si")si /\
Ya b(strlit "np")(p+n2w 16)%w /\Ya b(strlit "nlen")(wit-n2w 16)%w /\44<=w2n(wit-n2w 16)%w /\
(forall addr,w2n addr<w2n si ->memory b addr=memory s addr).
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdK en z(n2w 96)val C eq_refl Alloc)as(h & Ptr & Room & Limit & -> & Mem & G)end.
change(Yo s h)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Room.
destruct(YcM _ _ _ _ _ _ Body)as(a & Put & Tail);destruct(Ybi _ _ _ _ Put)as(La & Ga).
assert(Ra:reached QG.entry_call start YbxJ a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yav;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(Yh8Q start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra))
(Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len & Same & Min).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(Yaa si(n2w 96))))by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];split;[exact Room|];split;[exact Limit|];split;[exact Sb|];split;[exact Np|];split;[exact Len|];split;[exact Min|].
lazymatch type of Put with evaluate(_,?bound)=_=>pose proof(Ybc bound(strlit "si")si(n2w 88)ltac:(apply YaS))as Dest;destruct(Yuk _ _ _ _ Put)as(v & Read);destruct(Yxb _ _ _ _ Read)as(word & ->);destruct(YbE bound a _ _ _ _ Dest Read Put)as(_ & _ & Other)end.
intros addr Small;rewrite Same,Other by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia);exact(f_equal(fun m=>m addr)Mem).
Qed.
End QbFw.

Module QbV6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import Qci Qam7 QahB QVk.
Theorem YfCq {F} input(start s t:state 64 F)scratch np len(limit:word 64)ret:
mapped start ->reached QG.entry_call start Y1X s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Ya s(strlit "np")np ->Ya s(strlit "nlen")len ->
w2n scratch+16<dimword 64 ->w2n np+w2n len<=w2n limit ->
YaBS s np input(Y1Y input)4 ->
evaluate(Y1X,s)=(Some(panSem.Return ret),t) ->
YPD input=Y1Y input+44.
Proof.
intros M Site Sc Np Len Gap Room Bytes E.
destruct(Y7A _ _ _ _ _ _ _ _ _ Site E)as(v0 & t0 & V0 & R0 & E0 & _).
pose proof(YfUR s(strlit "np")np input(Y1Y input)Np Bytes)as First.
change(eval s(YdIm(strlit "np"))=Some v0)in V0;rewrite First in V0;injection V0 as <-.
destruct(Y7A _ _ _ _ _ _ _ _ _ R0 E0)as(v1 & t1 & V1 & R1 & E1 & _);destruct(Yxb _ _ _ _ V1)as(hi & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & t2 & V2 & R2 & E2 & _);destruct(Yxb _ _ _ _ V2)as(rq & ->).
lazymatch type of E2 with evaluate(_,?en)=_=>set(b:=en)in * end.
destruct(YgP _ _ _ _ Yc1s _ _ _ _ _ R2 E2)as(after & last & Path & At & Slots & Run).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & Data).
pose proof(proj1(path_mapped _ _ _ _ M R2))as C.
destruct(YcLc b pre scratch(n2w(le32 input(Y1Y input)))hi rq len np limit C Sc
ltac:(unfold b;apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
ltac:(unfold b;apply Yav;[discriminate|apply YaS])ltac:(apply YaS)
ltac:(unfold b;repeat(apply Yav;[discriminate|]);exact Len)Gap Room Cut)as(Eq & _).
apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(pose proof(YdDg input(Y1Y input));change(le32 input(Y1Y input)<18446744073709551616);lia).
change(w2n(n2w 44:word 64))with 44 in Eq;rewrite Yj7m,Eq;reflexivity.
Qed.
End QbV6.

Module QbbL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yb6a low(p:prog 64):=forall F(s t:state 64 F)pl wd ret,
Ya s(strlit "pl")pl ->Ya s(strlit "nwd")wd ->w2n pl+136<dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\globals t=globals s /\
forall a,w2n a<w2n pl+low \/ w2n pl+136<=w2n a ->memory t a=memory s a.
Lemma YdLA low:Yb6a low(panLang.Return(loc "pl")).
Proof. intros F s t pl wd ret P W Fit E;rewrite evaluate_eqn in E;cbn[loc evaluate_body eval]in E;rewrite P in E;
destruct(_<=?_)in E;[injection E as <- <-;auto|discriminate]. Qed.
Definition YeQD(e:exp 64):=forall F(s:state 64 F)wd v,Ya s(strlit "nwd")wd ->eval s e=Some v ->exists w,v=Val w.
Lemma YdLx op args:YeQD(Op op args).
Proof. intros F s wd v W V;destruct(Yxb _ _ _ _ V)as(w & ->);eexists;reflexivity. Qed.
Lemma YgB6:YeQD(loc "nwd").
Proof. intros F s wd v W V;change(FLOOKUP(locals s)(strlit "nwd")=Some v)in V;rewrite W in V;injection V as <-;eexists;reflexivity. Qed.
Lemma YdLB low off e q:low<=off<136 ->YeQD e ->Yb6a low q ->
Yb6a low(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)q).
Proof.
intros Range Scalar Tail F s t pl wd ret P W Fit E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & Run).
destruct(Ybi _ _ _ _ Put)as(Loc & Gl);destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Scalar F s wd v W V)as(x & ->).
destruct(Tail F u t pl wd ret ltac:(unfold Ya;rewrite Loc;exact P)ltac:(unfold Ya;rewrite Loc;exact W)Fit Run)as(Out & G & Keep).
split;[exact Out|];split;[congruence|];intros a Apart;rewrite Keep by exact Apart.
apply(YaeB s u _ _ _ x(Ybc _ _ _ _ P)V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Definition Yj67:=match YaTa with Seq _(Seq _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Theorem Yjg9:Yb6a 80 Yj67.
Proof. repeat first[apply YdLB;[lia|apply YdLx|]|apply YdLA]. Qed.
Theorem YjhI:Yb6a 48 YaTa.
Proof. repeat first[apply YdLB;[lia|first[apply YdLx|apply YgB6]|]|apply YdLA]. Qed.
End QbbL.

Module Qapx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Theorem YaOO input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
exists base,Yo s base /\
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Ya t(strlit "si")si /\memory t si=panSem.Word(Yaa si(n2w 96)) /\
memory t(Yaa si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(YckH start s Ygc M Base(Yb1c _ _ D)eq_refl At)as(scratch & Sc & base & Hp & Low & Fit).
destruct(YbQt start s Ygc M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yb3n HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybq5 _ _ _ D))).
exists base;split;[exact Hp|].
exact(YjBb input start s t base scratch M At Hp Sc Low Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Ybi8 _ _ _ _ At)(YaU9 guestAst _ s0 D))Run).
Qed.
End Qapx.

Module QaqH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import QahB QbkT QEE QbkS.
Import Qads Qa1I QcBX.
Definition Ycl6(floor:word 64->N)(p:prog 64):=forall F(s t:state 64 F)hp ret,
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
YaG(floor hp)(globals t).
Lemma Yhlo mark p target floor:prefix_target mark[]p=Some target ->
call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")5)(before_mark mark p)=true ->
Ycl6 floor target ->Ycl6 floor p.
Proof.
intros Found Clean Quot F s t hp ret M H Fit E;destruct(YgP _ _ _ _ Found _ _ _ _ _(reached_root p s)E)as(b & last & Path & At & _ & Run).
destruct(YfW _ _ _ _ _ Path)as(u & Cut & Data).
assert(Hb:Yo b hp)by(unfold Yo;rewrite <-(f_equal snd Data:globals u=globals b),(YbD _ _(Ybw _ 5)_ Clean s u _(proj1 M)Cut);exact H).
pose proof(Quot F b last hp ret(path_mapped _ _ _ _ M At)Hb Fit Run)as Floor.
destruct(YrI _ _ _ _ _ Path _ _ Run)as(v & Run2 & Out);rewrite E in Run2;injection Run2 as <-;rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
Definition YgOW:=match Yanu with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YhJ3:Ycl6(fun hp=>w2n hp+136)YUI.
Proof.
intros F s t hp ret M H Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_payload,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YgB5 en z hp val M H Fit Call)as Floor;pose proof(YP _ _ _ _ Call(M:mapped en))as Mz end.
lazymatch type of Tail with evaluate(_,?en)=_=>exact(Yp8 _(Ytr _)_(decoder_heap_sound _) (Seq Ygcc Yagf)eq_refl en last _ Mz Floor Tail Logic.I)end.
Qed.
Lemma YkzN:Ycl6(fun hp=>w2n hp+136)YgOW.
Proof. eapply(Yhlo(Yfy "pl")YgOW YUI);[reflexivity|vm_compute;reflexivity|exact YhJ3]. Qed.
Definition YcpH(hp:word 64):=w2n(Yaa hp(n2w 96))+136.
Lemma Yje4:Ycl6 YcpH Yanu.
Proof.
intros F s t hp ret M H Fit E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w 96)val(proj1 M)eq_refl Call)as(p & Ptr & _ & Cap & -> & _ & G);pose proof(YP _ _ _ _ Call(M:mapped en))as Mz end.
change(Yo s p)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Hz:Yo z(Yaa hp(n2w 96)))by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(_,?en)=_=>exact(YkzN F en last(Yaa hp(n2w 96))ret Mz Hz Cap Tail)end.
Qed.
Theorem Ylkm:Ycl6 YcpH(Yh guestFn_decode_stateless_input).
Proof. apply(Yhlo(Yfy "si")_ Yanu);[reflexivity|vm_compute;reflexivity|exact Yje4]. Qed.
End QaqH.

Module Qark.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QaqH Qa1I Qyj.
Lemma YkRH {F}(s t:state 64 F)f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\globals t=globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Import Qaon.
Definition YbFl(si:word 64):=N.max(w2n si+96) (YcpH si).
Theorem Yi7a input(start s t:state 64 HostMemory)base ret:
mapped start ->reached QG.entry_call start YXM s ->Yo s base ->
w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(YXM,s)=(Some(panSem.Return ret),t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
YaG(YbFl si)(globals t).
Proof.
intros M R Hp Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yb1r input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> & Size & Hnew & Space & Limit & Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(YkRH _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
change(YaG(YbFl(Yaa base(n2w(LENGTH input)+n2w 8)%w)) (globals last));rewrite Mem.
lazymatch type of Run with evaluate(_,?entry)=_=>pose proof(Ylkm HostMemory entry end_ _ ret(path_mapped _ _ _ _ M EndR)Hnew Limit Run)as Floor end.
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *.
destruct Floor as(hp & Ptr & Lo & Hi);exists hp;split;[exact Ptr|];split;[|exact Hi].
unfold YbFl;apply N.max_lub;[|exact Lo].
pose proof(Yb9M si 96 ltac:(change(w2n si<=2952790016)in Limit;change(dimword 64)with 18446744073709551616;lia))as Room.
unfold YcpH in Lo;lia.
Qed.
End Qark.

Module Qaq4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qark QaqH Qa1I Qyj.
Theorem Yi7e input(start s t:state 64 HostMemory)base ret:
mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yo s base ->
w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
YaG(YbFl(Yaa base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M R Hp Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaB Y6e YXM s t ret eq_refl E)as(a & Pre & Tail).
assert(Ra:reached QG.entry_call start YXM a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yb0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(Yi7a input start a t base ret M Ra ltac:(unfold Yo;rewrite(YaOB s a _(proj1 Ms)Pre);exact Hp)Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YjBg input(start s t:state 64 HostMemory)base:
mapped start ->reached QG.entry_call start Ygc s ->Yo s base ->
w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(Ygc,s)=(None,t) ->
YaG(YbFl(Yaa base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M Site Hp Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygc in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Ybsz L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(Yi7e input start en u base rv M At Hp Fit Al O H Dom Run)as Floor end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
exact Floor.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(Y5r YaGx);[reflexivity|exact E].
Qed.
Theorem YaOP input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
exists base,Yo s base /\
YaG(YbFl(Yaa base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(YckH start s Ygc M Base(Yb1c _ _ D)eq_refl At)as(scratch & Sc & base & Hp & Low & Fit).
destruct(YbQt start s Ygc M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yb3n HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybq5 _ _ _ D))).
exists base;split;[exact Hp|].
exact(YjBg input start s t base M At Hp Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Ybi8 _ _ _ _ At)(YaU9 guestAst _ s0 D))Run).
Qed.
End Qaq4.

Module QawF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import Qa1I.
Import QalB Qaku.
Definition Ycq7 {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\YaG(w2n scratch+32)(globals s).
Lemma Yjsb:forallb(entry_ok(strlit "ssz_len_chunk")Yg9H)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygaa {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->
FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)).
Proof. intro E;refine(Ygcj _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
Theorem YgaT {F}(s t:state 64 F)ret:mapped s ->Ycq7 s ->
evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->Ycq7 t.
Proof.
intros M(old & S & hp & H & Gap & Fit)E.
change(evaluate(Seq Ybzo(Seq(Yk2(strlit "ssz_len_chunk")32)(Seq(Yk2(strlit "ssz_offs")64)YbQF)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ybzo,s))as[r a]eqn:Guard in E.
pose proof(Ydf _(YbP 2)Ybzo eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YP _ _ _ _ Guard M)as Ma;destruct(YaB(Yk2(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b & First & E1).
destruct(Yr6 a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1 & Hi1 & _ & G1).
pose proof(YP _ _ _ _ First Ma)as Mb.
set(tail:=Seq(Yk2(strlit "ssz_offs")64)YbQF)in E1.
assert(Floor:YaG(w2n hp+32)(globals b))by(exists(Yaa hp(n2w 32));split;[rewrite G1,!FLOOKUP_UPDATE;reflexivity|lia]).
exists hp;split.
- rewrite(Yao _ _ Yjsb(tail,b) (proj1 Mb)eq_refl _ _ E1);change(FLOOKUP(globals b)(strlit "ssz_len_chunk")=Some(ValWord hp));rewrite G1,FLOOKUP_UPDATE;reflexivity.
- exact(Yp8 _(Ytr _)YK9(YazF _)tail eq_refl b t _ Mb Floor E1 Logic.I).
Qed.
End QawF.

Module Qav2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import QalB Qaku Qf1 Qdy QkY.
Import QahC QawF.
Example length_path_checks:
forallb(entry_ok(strlit "ssz_len_chunk")YecM)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_len_chunk")Ycfg)(functions guestAst)=true /\
keeps_key(strlit "ssz_len_chunk")Ycfg Yab8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yinr {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->
YL9 p=true ->reached QG.entry_call s p u ->Ycq7 u.
Proof.
intros M Base Initial Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ya0e Yf2 _ entry u p C eq_refl Mark Tail)as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(Ya0e Ymg _ a u p Ca eq_refl Mark T1)as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(Ya0e YmB _ b u p Cb eq_refl Mark T2)as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(Ya0e YdYH Yab8 c u p Cc eq_refl Mark T3)as(d & SSZ & T4).
destruct workspace_path_checks as(_ & _ & _ & _ & Ex & NoInit & Marks & Pure);destruct length_path_checks as(Pre & Post & PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(Yao _ _ Pre(YmB,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yao _ _ Pre(Ymg,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yao _ _ Pre(Yf2,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Y8z entry a b c M Base Mem Sha Sponge)as(hp & Hp & Lo & Hi).
assert(Old:Ycq7 c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbI _ _ _ _ _ SSZ Logic.I)as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YP _ _ _ _ Sponge(YP _ _ _ _ Sha(YP _ _ _ _ Mem M)))).
destruct(YgaT(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yam _ _ Post Yab8 d p u Cz PostSafe T4));exact Sc|].
refine(Ym0 Yab8 d(w2n scratch+32)Cz _ YL9 Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)Yab8 d q y Cz NoInit Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qav2.

Module QaDG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Definition YcuR(len:exp 64):prog 64:=
Seq(discard "memzero"[loc "out";panLang.Const(n2w 32)])
(Seq(discard "memcpy"[loc "out";loc "p";len])(panLang.Return(panLang.Const(n2w 0)))).
Lemma Ygzi {F}(s t:state 64 F)len n dst ret:
code s=Yi ->Ya s(strlit "out")dst ->n<=32 ->w2n dst+32<=dimword 64 ->
(forall u:state 64 F,locals u=locals s ->eval u len=Some(ValWord(n2w n))) ->
evaluate(YcuR len,s)=(Some(panSem.Return ret),t) ->YdA s t(w2n dst)32.
Proof.
intros C Out Small Fit Len E;unfold YcuR in E.
destruct(YaB(discard "memzero"[loc "out";panLang.Const(n2w 32)])_ _ _ _ eq_refl E)as(u & Clear & Tail).
destruct(YaB(discard "memcpy"[loc "out";loc "p";len])_ _ _ _ eq_refl Tail)as(z & Copy & Ret).
rewrite(YoG _ _ _ Ret).
destruct(YNX s u(loc "out") (panLang.Const(n2w 32))dst 32 C Out eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(L & _ & W).
assert(O:Ya u(strlit "out")dst)by(unfold Ya;rewrite L;exact Out).
pose proof(Qee.copy_call_range u z(loc "out") (loc "p")len dst n(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)O(Len u L)
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as W2.
intros a Sep;change(memory z a=memory s a);rewrite(W2 a)by lia;exact(W a Sep).
Qed.
Theorem Yi7s {F}(s t:state 64 F)dst ret:
code s=Yi ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(Yh guestFn_htr_u64_at,s)=(Some(panSem.Return ret),t) ->YdA s t(w2n dst)32.
Proof. intros C O Fit E;exact(Ygzi s t(panLang.Const(n2w 8))8 dst ret C O ltac:(lia)Fit(fun _ _=>eq_refl)E). Qed.
End QaDG.

Module QbkU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Fixpoint byte_output_check key width(p:prog 64):bool:=match p with
|Dec k _ _ b=>bool_decide(k<>key) && byte_output_check key width b
|Assign Local k _=>bool_decide(k<>key)
|Seq a b=>byte_output_check key width a && byte_output_check key width b
|StoreByte a _=>match YyK key a with Some off=>off <? width|None=>false end
|panLang.Return _=>true|_=>false end.
Lemma Yee2 {F} key width p:byte_output_check key width p=true ->
forall(s t:state 64 F)out r a,Ya s key out ->w2n out+width<=dimword 64 ->
(w2n a+8<=w2n out \/w2n out+width<=w2n a) ->evaluate(p,s)=(r,t) ->
memory t a=memory s a /\(r=None ->Ya t key out).
Proof.
induction p;cbn[byte_output_check];intro Ch;try discriminate Ch;intros st t out r a K Room Sep E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- apply andb_true_iff in Ch as(D & Ch);apply bool_decide_spec in D.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;auto];destruct(bool_decide _)eqn:Sh;[|injection E as <- <-;auto].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as <- <-.
assert(B:Ya(set_var m val st)key out)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
destruct(IHp Ch _ _ out o a B Room Sep Run)as(M & W).
split;[exact M|intro Normal;specialize(W Normal);change(FLOOKUP(res_var(locals u)(m,FLOOKUP(locals st)m))key=Some(ValWord out));rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence || exact W].
- destruct v;try discriminate Ch;apply bool_decide_spec in Ch.
destruct(eval st e)as[val|];[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;split;try reflexivity;try solve[auto];intro Done.
unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K.
- destruct(YyK key e)as[off|]eqn:A;[|discriminate Ch];apply N.ltb_lt in Ch.
rewrite(YamU _ _ _ _ _ A K)in E;destruct(eval st e0)as[[[w]| | ]|];try solve[injection E as <- <-;auto].
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory st(byte_align _));destruct(classical_dec _);injection E as <- <-;split;try solve[auto];try reflexivity.
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[|reflexivity].
exfalso;subst a;unfold byte_align in Sep;rewrite w2n_align,Yq in Sep by lia;change((w2n out+off)/8*8+8<=w2n out \/ w2n out+width<=(w2n out+off)/8*8)in Sep;lia.
- apply andb_true_iff in Ch as(A & B);destruct(evaluate(p1,st))as[o u]eqn:P.
destruct(IHp1 A _ _ _ o a K Room Sep P)as(M & W);destruct o;[injection E as <- <-;auto|].
destruct(IHp2 B _ _ _ r a(W eq_refl)Room Sep E)as(N & H);split;[congruence|exact H].
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;split;try reflexivity;congruence.
Qed.
Example sha_pair_output_check:byte_output_check(strlit "out")32(Yh guestFn_sha256_pair)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlaF {F}(s t:state 64 F)out r:
Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_sha256_pair,s)=(r,t) ->YdA s t(w2n out)32.
Proof. intros O Room E a Sep;exact(proj1(Yee2 _ _ _ sha_pair_output_check s t out r a O Room Sep E)). Qed.
End QbkU.

Module QaEU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Definition chunk_guard:=Cmp NotLower(panLang.Const(n2w 32))(loc "n").
Definition Yglp:=match Yh guestFn_htr_bytes_vector with Seq _ q=>q|_=>panLang.Skip end.
Lemma YlbX {F}(s t:state 64 F)n out ret:
code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->
n<=32 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->YdA s t(w2n out)32.
Proof.
intros C O Nw Small Room E.
change(evaluate(Seq(If chunk_guard(YcuR(loc "n"))panLang.Skip)Yglp,s)=(Some(panSem.Return ret),t))in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 1))).
{ cbn[chunk_guard eval loc];rewrite Nw;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 32:word 64))with 32;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
assert(B:(32 <? n)=false)by(apply N.ltb_ge;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;
cbn[evaluate_body]in E;rewrite Test in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(evaluate(YcuR(loc "n"),s))as[[r|]u]eqn:P;[injection E as -> <-|exfalso;exact(Y5r(YcuR(loc "n"))eq_refl s u P)].
refine(Ygzi s u(loc "n")n out ret C O Small Room _ P).
intros x L;change(Ya x(strlit "n")(n2w n));unfold Ya;rewrite L;exact Nw.
Qed.
Lemma Yc9s {F}(s t:state 64 F)lhs rhs dst out:
code s=Yi ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "sha256_pair"[lhs;rhs;dst],s)=(None,t) ->YdA s t(w2n out)32.
Proof.
intros C O Room E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s lhs), (eval s rhs);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "sha256_pair")=Some([(strlit "input_a",One);(strlit "input_b",One);(strlit "out",One)],(Yh guestFn_sha256_pair,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>refine(YlaF st z out _ _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaEU.

Module QaPK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import asm.
Import QaDG QbkU.
Definition YdU5 f dst value:prog 64:=panLang.Call(Some(None,None))f[dst;value].
Definition Yfkz(key:mlstring)(width:N)(p:prog 64):=forall F(s t:state 64 F)dst ret,
code s=Yi ->Ya s key dst ->w2n dst+width<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->YdA s t(w2n dst)width.
Lemma Ycai f key param width body:
FLOOKUP Yi f=Some([(key,One);(param,One)],(body,One)) ->key<>param ->Yfkz key width body ->
forall F(s t:state 64 F)dst value base,code s=Yi ->eval s dst=Some(ValWord base) ->
w2n base+width<=dimword 64 ->evaluate(YdU5 f dst value,s)=(None,t) ->
locals t=locals s /\YdA s t(w2n base)width.
Proof.
intros Fn Dist Writer F s t dst value base C D Room E.
destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|];lazymatch type of Run with evaluate(_,?en)=_=>refine(Writer F en z base ret C _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn[List.rev List.app ALOOKUP];destruct(decide _);[congruence|];destruct(decide _);congruence.
Qed.
Lemma Ye9O:Yfkz(strlit "p")4(Yh guestFn_st_le32).
Proof.
intros F s t base ret C D Room E a Sep;apply(proj1(Yee2(strlit "p")4(Yh guestFn_st_le32)
ltac:(vm_compute;reflexivity)s t base _ a D Room Sep E)).
Qed.
Definition YdEk dst value:=YdU5(strlit "st_le32")dst value.
Example little_word_decl:FLOOKUP Yi(strlit "st_le32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le32,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdYJ:Yfkz(strlit "p")8(Yh guestFn_st_le64).
Proof.
intros F s t base ret C D Room E.
lazymatch type of E with evaluate(_,s)=_=>change(evaluate(Seq(YdEk(loc "p")(loc "v"))
(Seq(YdEk(increment(strlit "p")(n2w 4))(panLang.Shift ast.Lsr(loc "v")(panLang.Const(n2w 32))))
(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t))in E end.
destruct(YaB(YdEk _ _)_ _ _ _ eq_refl E)as(u & Lo & Tail).
destruct(YaB(YdEk _ _)_ _ _ _ eq_refl Tail)as(z & Hi & Ret).
pose proof(Ycai _ _ _ _ _ little_word_decl ltac:(discriminate)Ye9O)as W.
destruct(W F s u(loc "p")_ base C D ltac:(lia)Lo)as(L & Low).
assert(P:Ya u(strlit "p")base)by(unfold Ya;rewrite L;exact D).
assert(Plus:w2n(base+n2w 4)%w=w2n base+4)by(apply Yq;lia).
destruct(W F u z(increment(strlit "p")(n2w 4))_(base+n2w 4)%w(eq_trans(evaluate_code_invariant _ _ _ _ Lo)C) (Ybc _ _ _ _ P)
ltac:(rewrite Plus;lia)Hi)as(_ & High).
rewrite(YoG _ _ _ Ret);intros a Sep;change(memory z a=memory s a);rewrite(High a)by(rewrite Plus;lia);apply Low;lia.
Qed.
End QaPK.

Module QaGP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.
Import QnH Qee.
Import alignment.
Import QaDG QbkU.
Import QaEU QaPK.
Definition Yb2x:exp 64:=Var Global(strlit "ssz_len_chunk").
Definition YfD8:=YEx Yb2x(panLang.Const(n2w 32)).
Definition store_length:=YdU5(strlit "st_le64")Yb2x(loc "len").
Definition Yf5N:=discard "sha256_pair"[loc "root";Yb2x;loc "out"].
Theorem YgpN {F}(s t:state 64 F)scratch out ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
Ya s(strlit "out")out ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(Yh guestFn_mix_in_length,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;change(evaluate(Seq YfD8(Seq store_length(Seq Yf5N(panLang.Return(panLang.Const(n2w 0))))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB YfD8 _ _ _ _ eq_refl E)as(u & Clear & Tail).
destruct(YaB store_length _ _ _ _ eq_refl Tail)as(v & Store & Last).
destruct(YaB Yf5N _ _ _ _ eq_refl Last)as(z & Hash & Ret).
destruct(YNX s u Yb2x(panLang.Const(n2w 32))scratch 32 C Sc eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(Lu & Gu & Wu).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)as Cu.
assert(Fn:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)))by(vm_compute;reflexivity).
assert(Su:eval u Yb2x=Some(ValWord scratch))by(change(FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch));rewrite Gu;exact Sc).
destruct(Ycai _ _ _ _ _ Fn ltac:(discriminate)YdYJ F u v Yb2x(loc "len")scratch Cu Su ltac:(lia)Store)as(Lv & Wv).
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite Lv,Lu;exact O).
pose proof(Yc9s v z(loc "root")Yb2x(loc "out")out(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cu)Ov Room Hash)as Wz.
rewrite(YoG _ _ _ Ret);intros a S D;change(memory z a=memory s a);rewrite(Wz a D),(Wv a)by lia;exact(Wu a S).
Qed.
End QaGP.

Module QbRJ.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import QaAZ Qdz QUo.
Section MergeCursors.
Variables(i j:mlstring).
Definition YaNm {F} (s:state 64 F)a b:=Ya s i a /\ Ya s j b.
Definition Ya1R {F} p:=forall(s t:state 64 F)a b,YaNm s a b ->evaluate(p,s)=(None,t) ->
YaNm t(a+n2w 1)%w b \/ YaNm t a(b+n2w 1)%w.
Lemma YfZm {F} p x y(s t:state 64 F)a b:
framed_stride i p=Some x ->framed_stride j p=Some y ->YaNm s a b ->evaluate(p,s)=(None,t) ->
YaNm t(a+n2w x)%w(b+n2w y)%w.
Proof.
intros X Y(A & B)E;pose proof(YajL i p x X s a A)as I;
pose proof(YajL j p y Y s b B)as J;rewrite E in I,J;split;assumption.
Qed.
Lemma YhyM {F} p:(framed_stride i p=Some 1 /\ framed_stride j p=Some 0) \/
(framed_stride i p=Some 0 /\ framed_stride j p=Some 1) ->@Ya1R F p.
Proof.
intros[(X & Y)|(X & Y)]s t a b Slots E;
pose proof(YfZm p _ _ s t a b X Y Slots E)as D;rewrite(proj1 WORD_ADD_0)in D;auto.
Qed.
Lemma YhyF {F} g p q:@Ya1R F p ->@Ya1R F q ->@Ya1R F(If g p q).
Proof.
intros P Q s t a b Slots E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YhyN {F} p q:@Ya1R F p ->framed_stride i q=Some 0 ->framed_stride j q=Some 0 ->
@Ya1R F(Seq p q).
Proof.
intros P X Y s t a b Slots E;destruct(Ya3 _ _ _ _ E)as(u & Head & Tail).
destruct(P _ _ _ _ Slots Head)as[Step|Step];
pose proof(YfZm q 0 0 u t _ _ X Y Step Tail)as D;rewrite !(proj1 WORD_ADD_0)in D;auto.
Qed.
Lemma Yg8t {F} (s t:state 64 F)k v a b:k<>i ->k<>j ->YaNm s a b ->
YaNm(set_var k v(set_locals(locals s)t))a b.
Proof.
intros I J(A & B);unfold YaNm,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Lemma Yg8u {F} (s t:state 64 F)k a b:k<>i ->k<>j ->YaNm t a b ->YaNm(YcP s t k)a b.
Proof. intros I J(A & B);split;apply YcI;assumption. Qed.
Lemma YhyL {F} k sh e p:k<>i ->k<>j ->@Ya1R F p ->@Ya1R F(Dec k sh e p).
Proof.
intros I J P s t a b Slots E;destruct(YdH _ _ _ _ _ _ E)as(v & u & V & Tail & ->).
assert(Inside:YaNm(set_var k v s)a b)by exact(Yg8t s s k v a b I J Slots).
destruct(P _ _ _ _ Inside Tail);[left|right];apply Yg8u;assumption.
Qed.
Lemma YhyD {F} k sh fn args p:k<>i ->k<>j ->@Ya1R F p ->@Ya1R F(DecCall k sh fn args p).
Proof.
intros I J P s t a b Slots E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & _ & _ & _ & Tail & ->).
destruct(P _ _ _ _(Yg8t s z k val a b I J Slots)Tail);[left|right];apply Yg8u;assumption.
Qed.
End MergeCursors.
Theorem YjER {F}:@Ya1R(strlit "i")(strlit "j")F(snd YZO).
Proof.
do 2(apply YhyL;[discriminate|discriminate|]).
apply YhyD;[discriminate|discriminate|].
apply YhyN;[|reflexivity|reflexivity].
apply YhyF;apply YhyM;[left|right];split;reflexivity.
Qed.
End QbRJ.

Module QaRD.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import QaAZ QJ Qb3 QQ QaH Qay Qdz QUo QayZ Qib QpT Qb6 Qaa.




Definition row_cost parts price cap:=YI(Yz5 parts)+(YI(Yz5 parts)+price)*cap.












Definition Ya0i:=YdL Yv9.
















Lemma YgLi {F} root(start:state 64 F):Ykr root start Yv9.
Proof. intros f ps p sh n D P;apply Yfu;exact(Ycf0 _ _ _ _ _ D P). Qed.
End QaRD.

Module Qa9a.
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
Import QU QZn Qex QT QN QaP QzC Qkn QaC QaY Qc2.
Open Scope N_scope.
Import Qdz QUo.
Import QbRJ Qib QaRD Qb3 QJ QQ Qay QaH QLl Qa5.
Import QaAZ.
Lemma YdX8 {F} (s:state 64 F)k1 k2(x y v:word 64):
Ya s k1 x ->Ya s k2 y ->w2n x<INT_MIN 64 ->w2n y<INT_MIN 64 ->
eval s(Cmp Less(Var Local k1)(Var Local k2))=Some(ValWord v) ->v<>n2w 0 ->w2n x<w2n y.
Proof.
intros X Y S T E Nz;cbn[eval]in E;rewrite X,Y in E;cbn[ValWord word_cmp]in E.
rewrite word_lt_Zs in E;unfold Zs in E;destruct(N.leb_spec(INT_MIN 64)(w2n x));[lia|];
destruct(N.leb_spec(INT_MIN 64)(w2n y));[lia|];destruct(Z.ltb_spec(Z.of_N(w2n x))(Z.of_N(w2n y)));[lia|].
injection E as <-;contradiction.
Qed.
End Qa9a.
