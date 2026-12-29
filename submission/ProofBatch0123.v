From Candidate Require Import ProofBatch0064 ProofBatch0090 ProofBatch0092 ProofBatch0091 ProofBatch0082 ProofBatch0100 ProofBatch0053 ProofBatch0003 ProofBatch0067 ProofBatch0014 ProofBatch0018 ProofBatch0007 ProofBatch0058 ProofBatch0001 ProofBatch0062 ProofBatch0065 ProofBatch0089 ProofBatch0044 ProofBatch0000 ProofBatch0021 ProofBatch0035 ProofBatch0039 ProofBatch0004 ProofBatch0081 ProofBatch0116 ProofBatch0122 ProofBatch0119 ProofBatch0013 ProofBatch0057 ProofBatch0086 ProofBatch0054 ProofBatch0002 ProofBatch0083 ProofBatch0063 ProofBatch0045 ProofBatch0024 ProofBatch0036 ProofBatch0006 ProofBatch0012 ProofBatch0055 ProofBatch0023 ProofBatch0043 ProofBatch0040 ProofBatch0047 ProofBatch0010 ProofBatch0011 ProofBatch0085 ProofBatch0056 ProofBatch0080 ProofBatch0093 ProofBatch0120 ProofBatch0121 ProofBatch0034 ProofBatch0084 ProofBatch0117 ProofBatch0118 ProofBatch0096 ProofBatch0095 ProofBatch0097 ProofBatch0077 ProofBatch0025 ProofBatch0022 ProofBatch0066 ProofBatch0069 ProofBatch0046 ProofBatch0103 ProofBatch0108 ProofBatch0059 ProofBatch0072 ProofBatch0009 ProofBatch0070 ProofBatch0073 ProofBatch0098 ProofBatch0028 ProofBatch0051 ProofBatch0078 ProofBatch0099 ProofBatch0088 ProofBatch0032 ProofBatch0038 ProofBatch0075 ProofBatch0026 ProofBatch0107 ProofBatch0110 ProofBatch0037 ProofBatch0076 ProofBatch0101 ProofBatch0087 ProofBatch0008 ProofBatch0074 ProofBatch0019 ProofBatch0005 ProofBatch0041 ProofBatch0052 ProofBatch0029 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0049 ProofBatch0030 ProofBatch0061 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0071 ProofBatch0102 ProofBatch0060.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Arith.Wf_nat.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QuP.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC BBCall QbRM QfA BBCopy QtI Qqk QkN Qef Qb5 Qdg QvQ QjC QbRG Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QbM Qaj QgL QeA Qkb QbB Qcn Qa4 QQ QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Q7Y Qxl QAu QG Qat Qwo Qnh Qu7 QlU QCV QtU Qav.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Local Abbreviation S104:=(state 64 HostMemory.HostMemory).




Definition dispatch_ready(byte:N)(pre:S104->word 64->word 64->Prop)(start:S104)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
w2n op=byte ->forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->pre a ev rec.




Definition YiAq(a:S104)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
YdR a bs pl rows n bo arr tx log builder msg fence first/\YcB bs tx msg fence first a ev.
End QuP.

Module QOl.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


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
Import Qeo Qbg QhY QjA Qar QT QU Qap QaU Qkb Qsu QSW QdX Qyx Qyr QQ QWE QQZ Qfv Qab Qii Qqn QJ Qac Qag Qkw QN Qam QMM QY QZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Definition Ynx {F}(o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=
(YH ev/\w2n rec+104<=w2n ev) /\qbb o ev rec x/\
YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yet x bs pl rows n bo arr tx log builder msg fence first.

Lemma YiAr {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r base off:
YLE ev(base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t base off=Yj s base off) \/
exists u last,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u base off=Yj s base off/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yj z base off=Yj s base off).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact Safe. }
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YVm body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(YgV o z t ev rec Ft Iz)|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(YgV o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YiAs {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t ev 112=Yj s ev 112) \/
exists u last,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ev 112=Yj s ev 112/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiAr body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

Lemma YiAt {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r base off:
YLE ev(base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u base off=Yj s base off/\
Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Ym7 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdFc(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
assert(Slot:Yj z base off=Yj s base off).
{ apply Mem;left;pose proof(proj2 Safe);lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
assert(Iz:qbb o ev rec z).
{ apply(YfzK s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(Yffv s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(YgV o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YiAu {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yaf r ->
exists u last,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ev 112=Yj s ev 112/\
Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiAt body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

Lemma YiAv {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N&Ix&LF&LH);split;[exact N|split;[exact(Ypa o x y ev rec E Ix)|split]].
- exact(YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma YRU {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
Yl y=Yl x ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply YiAv;[unfold Yy;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.

Lemma YiAw {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r base off:
YLE ev(base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t base off=Yj s base off) \/
exists u last w,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u base off=Yj s base off/\
locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Safe Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(YiAv o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:Yj z base off=Yj s base off).
{ refine(reader_invocation body start(fun u=>Yj u base off=Yj s base off)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(proj1(proj2(YRU o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaeb _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:YxA s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YRl _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YRU o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.

Lemma YiAx {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t ev 112=Yj s ev 112) \/
exists u last w,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ev 112=Yj s ev 112/\
locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Site B.
refine(YiAw body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_&Top&_);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

 
End QOl.

Module Q6P.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QmG QaB Qar QY QT QU QDr Qfb QcA Qap Qkb Qsu Qsz QQ QgD Qbn QeI Qgr Qac Qbz Qbo QaI QSK QN Qas QaQ Qc0 QhR QuD Qad Qa5 Qcp QWc Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem YiAy {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r hp addr ret:
w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau r=20 ->
w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->YbW s bs tx ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\YbW t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
pose proof(YfzY s t o ev rec r hp addr ret Fr N(YcD s ev rec(proj1(proj1 Ix)))M Ev S168 Row Hp Lim Addr Ix Run)as Q.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:YJF tab(array_order(table_arrays_at r))(YcZ(table_arrays_at r))addr hp(Yau r))by(right;rewrite Bytes;exact(conj Hi Fit)).
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YdGC en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
RMen(or_introl eq_refl)S152(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)
as(stop&target&_&_&_&_&_&RMfin&_).
pose proof(Ydej en fin bs pl rows n bo arr tx log builder msg fence first(Yx r)addr(n2w 1)rv RMen
(YdM s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Q)|split].
- exact(Ycl fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(YdM fin t _ _ FrT Ifn).
Qed.

 
Theorem YiAz {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r hp addr c ret:
w2n rec+104<=w2n ev ->YH ev ->qbb o ev rec s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau r=20 ->
w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->YbW s bs tx ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\YbW t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
enough(G:qbb o ev rec u/\Yam u bs pl rows n bo arr tx log builder msg fence first/\YbW u bs tx).
{ destruct G as(G1&G2&G3);split;[exact(YgV o u t ev rec EndFrame G1)|split];
[exact(Ycl u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(YdM u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiAy en fin o ev rec bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr
(YgV o s en ev rec eq_refl Ix)
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152
(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(YdM s en _ _ eq_refl Idx)WCall)as(I1&I2&I3).
split;[exact(YgV o fin u ev rec Inner I1)|split];
[exact(Ycl fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(YdM fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(conj Ix(conj RM Idx)).
Qed.
End Q6P.

Module Q3y.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Import Qeo QjA Qpm Qar Qe2 QY QT QU Qnk QcA QZ Qap QcH Qaj Qn5 QgL QaU Qbq QOl Q6P Qkb Qsu QpW Qsz QdX QQ QbT QeF Qab Qai QJ QeI Qgr Qbo Qaa QaI Qmc QN QkE Qas QG Qcp Qae Qac QIQ QWR QgF Qjl Qfb.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Lemma YiB0 {F}(s t o:state 64 F)ev rec stmt fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaW r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap(Bw&Buf)Step Flow.
exact(conj(YMp s t o ev rec stmt fuel r Check M Fr Gap Bw Step Flow)
(proj2(Ysl stmt s t ev rec fuel r Check M Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
Qed.

Lemma YiB1 {F}(o s t:state 64 F)ev rec:
Yl t=Yl s ->qbb o ev rec s/\Yj s ev 112=Yj o ev 112 ->
qbb o ev rec t/\Yj t ev 112=Yj o ev 112.
Proof.
intros Frame(Q&Eq);split;[exact(YgV o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma YiB2 {F}(s t o:state 64 F)ev rec stmt fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaW r ->Yj s ev 112=Yj o ev 112 ->
qbb o ev rec t/\Yj t ev 112=Yj o ev 112.
Proof.
intros Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiB0 s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(Y6k s ev rec Fr Gap(proj1(proj1 Q)))as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y1v stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.

Lemma YiB3 {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c:
mapped s ->Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(Yxz,s)=(None,t) ->
qbb o ev rec t/\Yam t bs pl rows n bo arr tx log builder msg fence first/\
YbW t bs tx/\locals t=locals s/\Yj t ev 112=Yj s ev 112.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YiAz en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr
(YgV o s en ev rec eq_refl Ix)
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(YdM s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
assert(Slot:Yj t ev 112=Yj s ev 112).
{ unfold Yj;rewrite(f_equal memory Ft:memory t=memory z).
refine(YgG4 en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body _ _).
change(w2n Yz)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(YgV o z t ev rec Ft I1)|split;[exact(Ycl z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(YdM z t _ _ Ft I3)|exact(conj Loc Slot)]]].
Qed.

Theorem YiB4 input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq Yj1(panLang.Seq Yxz(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
reached QG.entry_call start fb h ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
qbb h ev rec t/\Yj t ev 112=Yj h ev 112.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiAs _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiB1 h l1 t ev rec F1)].
destruct(YiAu _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiB1 h l2 l1 ev rec F2).
destruct(YiAx _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiB1 h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Ch:Yef(effect_function YcH 2)Yj1=true/\
keeps_local(strlit "addr")Yj1=true/\keeps_local(strlit "c")Yj1=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiB2 u3 l3 h ev rec Yj1 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiB2 u3 u4 h ev rec Yj1 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YqG Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Yj1 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(Yj1,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
destruct(YiB3 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiB1 h last l3 ev rec Ft).
pose proof(YgV h u5 en ev rec eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfzZ input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Kept:Yj z ev 112=Yj en ev 112).
{ refine(Y2W input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen _ _ U P Body ltac:(lia));
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YiB2 u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(YgV h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End Q3y.

Module QSX.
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
Import Qid QjA Qb3 QaJ Qap QaF QbM Qaj Q3y QOl Qkb QdX QQ QbT Qbm Qfv Qab Qkz Qai QJ Qaa QN Q1p QGL QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition YRf(a:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first aa ak,
YgT a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak/\
Yet a bs pl rows n bo arr tx log builder msg fence first.

Lemma YiB5(a:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
YlU bs pl rows n bo arr tx log builder msg fence first a ->
Yay a ev rec ->YoK a ->YRf a ev rec.
Proof.
intros(e&r&aa&ak&_&_&_&L)St Core.
pose proof L as((E&R&_) &T&_).
pose proof St as((A&B&_) &_).
unfold YF in E,A;rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak.
exact(conj L(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)).
Qed.

Theorem YiB6 input ctxt s0 k lower(a u:S)ev rec op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->(op=49 \/op=63) ->
eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
YRf a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YAT)by(destruct Which as[->| ->];cbn;tauto).
refine(Yhyl a u ev rec op Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
destruct Which as[->| ->].
- exact(proj1(YiB4 input ctxt s0 k _ YCl h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia))).
- exact(proj1(YiB4 input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QSX.

Module QcNU.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Import Qeo QjA Qar Qe2 QT QU Qnk Qan QZ QcH Qaj Qn5 QgL QaU Qbq Q3y QOl Qkb Qsu Q7t QdX QQ QbT Qa8 QeF Qab Qai QJ QeI Qgr Qaa QN QkE QG Qae QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Theorem YiB7 input ctxt s0 k fb chg T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
Yef(effect_function YcH 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
Yaj bs tx ->
reached QG.entry_call start fb h ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
qbb h ev rec t/\Yj t ev 112=Yj h ev 112.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiAs _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiB1 h l1 t ev rec F1)].
destruct(YiAu _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiB1 h l2 l1 ev rec F2).
destruct(YiAx _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiB1 h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiB2 u3 l3 h ev rec chg 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiB2 u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
destruct(YiB3 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiB1 h last l3 ev rec Ft).
pose proof(YgV h u5 en ev rec eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(Yi3F input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(YdM u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz&Kept).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiB2 u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(YgV h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End QcNU.

Module QcNV.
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
Import Qb3 QVE QaJ Qap QbM Qaj QwN QbEK QSX QOl Qkb QcNU QQ QbT Qbm Qab Qai QJ Qaa QN Q1p QGL QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem YiB8 input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 59)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
YRf a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 59 YAT)by(cbn;tauto).
refine(Yhyl a u ev rec 59 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj1(YiB7 input ctxt s0 k _ YBo size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia))). }
destruct Final as((Stack&Obs) &Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End QcNV.

Module QpI.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qid QbRQ QeC Qjj QfA BBCopy QkN Qb5 Qdg QvQ QjC QaJ Qc4 QaX Qbe Qb4 Qak QaM QcO QcDy Q0n QeA QSX Qr2 QbB Qcn Qa4 QaL Qjo QjS Qkz Qai QaE QjJ Qer Qew QdK QJ QeI QwL Qis Qcy QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh Qu7 QuP QlU QCV QtU QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Definition YiB9(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
YoK(dec_clock x).

Lemma YiBA start lower:YiB9 start lower ->Yi7x start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror(or_intror Eop))).
Qed.

Lemma YiBB start lower byte:YmD start lower ->YiB9 start lower ->
(byte=49 \/byte=63) ->dispatch_ready byte YRf start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiB5 a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yw8(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl)
(YdM(dec_clock x)a _ _ eq_refl I)))).
Qed.
End QpI.

Module Qil.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qid QbRQ QeC Qjj QfA BBCopy QkN Qb5 Qdg QvQ QjC QaJ Qc4 QaX Qbe Qb4 Qak QaM QcO QcDy Q0n QeA QSX QcNV Qr2 QbB Qcn Qa4 QaL Qjo QjS Qkz Qai QaE QjJ Qer Qew QdK QJ QeI QwL Qis Qcy QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh Qu7 QuP QpI QlU QCV QtU QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Definition YS0(extra:list N)(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(List.In(w2n op)extra \/w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
YoK(dec_clock x).

Lemma YiBC extra start lower:YS0 extra start lower ->YiB9 start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch(or_intror Eop)).
Qed.

Lemma YiBD extra start lower byte:YmD start lower ->YS0 extra start lower ->
List.In byte extra ->dispatch_ready byte YRf start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(YiB5 a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex _).
destruct Core as(bs&tx&B&T&L&I).
exists bs,tx;exact(conj B(conj T(conj(Yw8(dec_clock x)a _ _ L eq_refl eq_refl eq_refl eq_refl)
(YdM(dec_clock x)a _ _ eq_refl I)))).
Qed.
End Qil.

Module QcNW.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qjl Qid Qeo QjA QbXc QIF QbXb QMM QbHK QbXf Qar Qe2 QY QT QU Qnk Qfb Qb3 Qan QcA QaJ QZ Qap QaF QcH QbM Qaj Qn5 QgL QaU QgF Qbq Q3y QOl Qkb Qsu Qsz QdX QQ QbT QeF Qab Qkz Qai QJ QeI Qgr Qac QS8 QUG Qbo Qaa QaI QN QkE Qas QGL QG QaQ Qbt Qae QbHP Q7t QVE Qr2 QwP Qaz QwN Qa8 Qba0.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Lemma YiBE {F}(o s t:state 64 F)ev rec msg:
Yl t=Yl s ->qbb o ev rec s/\Yj s msg 32=Yj o msg 32 ->
qbb o ev rec t/\Yj t msg 32=Yj o msg 32.
Proof.
intros Frame(Q&Eq);split;[exact(YgV o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma YiBF {F}(s t o:state 64 F)ev rec stmt fuel r msg:
w2n(msg+n2w 32)%w+8<=scratchStart ->
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaW r ->Yj s msg 32=Yj o msg 32 ->
qbb o ev rec t/\Yj t msg 32=Yj o msg 32.
Proof.
intros Low Check M Fr Gap Q Run Flow Ptr.
split;[exact(YiB0 s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(YT9 s ev rec _ Fr Gap(proj1(proj1 Q))Low)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(Y1v stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.

Lemma YiBG {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:
mapped s ->Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->
YfO t tx(YE bs) /\Yfu s t tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr C E Post.
destruct N as(Fr&_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
split.
{ apply(Yi3 z t _ _ Ft).
refine(YfgV en z ev bs pl rows n bo arr tx log builder msg fence first _ a(ev+n2w 240)%w c rv Fr
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2 LF)))
(Yi3 s en _ _ eq_refl(proj1(proj2(proj1 LH))))M Act S168 S152 eq_refl eq_refl Body). }
destruct(YgRu s t en z _ _ eq_refl Ft
(YgRw en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(Ygy s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybl _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yj s msg 152=Word(Yx item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgRf s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.

Theorem YiBH input ctxt s0 k fb T chg(ext:bool)h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
Yaj bs tx ->
reached QG.entry_call start fb h ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
w2n YG<=w2n bs ->
qbb h ev rec t/\Yj t msg 32=Yj h msg 32.
Proof.
intros D start Shape Ct(Cc&Ka&Kc)Order Root Bh U P Run Good Low Sponge.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw h msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj(proj1(proj1(proj2(proj2(proj2 Bh)))))Sponge). }
assert(Safe:YLE ev(msg+n2w 32)%w).
{ pose proof(proj1(proj1 Bh))as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
split;[intro Same;rewrite Same,Yq in Below by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YiAr _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r msg 32 Safe Ms S0 Bh Run Good)
as[Done|(u1&l1&S1&M1&B1&H1&R1&F1)];[exact Done|apply(YiBE h l1 t ev rec msg F1)].
destruct(YiAt _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&H2&A2&_&R2&F2);apply(YiBE h l2 l1 ev rec msg F2).
destruct(YiAw _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S2 B2 R2 Good)
as[Done|(u3&l3&c&S3&M3&B3&H3&Loc3&R3&F3)];[|apply(YiBE h l3 l2 ev rec msg F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YiBF u3 l3 h ev rec chg 2 _ msg Below Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(YiBF u3 u4 h ev rec chg 2 None msg Below Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&Slot4).
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
destruct(YiB3 u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
destruct(YiBG u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as(Cache&Slot5&_).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YwD ext)=Some([(strlit "addr",One)],(YAW ext,YPX ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(YwD ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhN(YwD ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YiBE h last l3 ev rec msg Ft).
pose proof(YgV h u5 en ev rec eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd5 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct ext.
{ assert(RmEn:=Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5).
pose proof(Qaa.Yn _ _ _ _ _ _ Root In)as Visit.
pose proof(YdM u5 en _ _ eq_refl Idx5)as Reads.
pose proof(Yi3G input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
Visit U P ltac:(lia)Sponge Fr Gap Ien RmEn Reads Order Kaddr Key Body)as Iz.
pose proof(proj1(YgWS input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
Visit U P ltac:(lia)Sponge RmEn(Yi3 u5 en _ _ eq_refl Cache)Reads Order Kaddr
ltac:(rewrite Off;change(w2n Yz)with scratchStart;lia)
ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia)Body))as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YiBF u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(YgV h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))). }
pose proof(YfzZ input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(YgRn input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr
(Ycl u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5))as Records.
pose proof(proj1(proj2 Records))as Kept.
exact(YiBF u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(YgV h z u6 ev rec eq_refl Iz)Tail Lf(eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.

Theorem YiBI input ctxt s0 k lower(a u:S)ev rec op
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->(op=49 \/op=63 \/op=59) ->
eval a Yaq=Some(ValWord(n2w op)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
YlU bs pl rows n bo arr tx log builder msg fence first a ->
YoK a ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YF in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YAT)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(YT9 a ev rec _ Fr Gap St Below)as(_&Hand&_).
pose proof(YcD a ev rec St)as Floor0.
refine(YVg YA a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t msg 32=Yj h msg 32).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof Rm as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Ch:Yef(effect_function YcH 2)Yj1=true/\
keeps_local(strlit "addr")Yj1=true/\keeps_local(strlit "c")Yj1=true)by(vm_compute;repeat split;reflexivity).
destruct Which as[->|[->| ->]].
- exact(YiBH input ctxt s0 k _ YCl Yj1 false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape(proj1 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- exact(YiBH input ctxt s0 k _ hash_tail Yj1 false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape(proj2 account_tails_checked)Ch Order Site Bh U P Body Good ltac:(lia)Sponge).
- destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiBH input ctxt s0 k _ size_tail YBo true h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodesize_shape Ct(conj Cc(conj Ka Kc))Order Site Bh U P Body Good ltac:(lia)Sponge). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
refine(YWZ t ev rec _ _ Below Stack _).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
exact Slot.
Qed.
End QcNW.

Module QcNX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QZq Q8s Qo2 Qe2 QT Qng Qap QbM QbNG QaU Qbq Q3y Qkb Qsu QQ Qab Qao QJ Qbw Qag QN QkE Qam QY QZ QcNW QMM Qac Qeo QeF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

 
Definition YiBJ(ev msg ptr:word 64)off:=
(ptr=ev/\off=112) \/ (ptr=msg/\off=32/\w2n(msg+n2w 32)%w+8<=scratchStart).

Lemma YiBK ev msg ptr off:
YH ev ->YiBJ ev msg ptr off ->YLE ev(ptr+n2w off)%w.
Proof.
intros(Floor&Top&_)Which;change scratchEnd with 2965299200 in Top.
assert(E:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct Which as[(-> & ->)|(-> & -> &Low)].
- split;[intro Same;apply(f_equal(@w2n 64))in Same;rewrite !E in Same by lia|rewrite E by lia];lia.
- split;[intro Same;rewrite Same,E in Low by lia|];lia.
Qed.
Lemma YiBL {F}(o s t:state 64 F)ev rec ptr off:
Yl t=Yl s ->qbb o ev rec s/\Yj s ptr off=Yj o ptr off ->
qbb o ev rec t/\Yj t ptr off=Yj o ptr off.
Proof.
intros Frame(Q&Eq);split;[exact(YgV o s t ev rec Frame Q)|].
unfold Yj;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma YiBM {F}(s t o:state 64 F)ev rec stmt fuel r msg ptr off:
YiBJ ev msg ptr off ->
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaW r ->Yj s ptr off=Yj o ptr off ->
qbb o ev rec t/\Yj t ptr off=Yj o ptr off.
Proof.
intros[(-> & ->)|(-> & -> &Low)].
- exact(YiB2 s t o ev rec stmt fuel r).
- exact(YiBF s t o ev rec stmt fuel r msg Low).
Qed.
End QcNX.

Module QcNY.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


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
Import Qeo Qbg QjA QbHQ Qar QU QaU QOl Qkb Qsu QSW Qyx QQ QQZ Qfv Qab Qqn QJ Qac Qag QN Q3y QMM QY Qap QZ QcNX.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YiBN {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh q r ptr ofs:
YiBJ ev msg ptr ofs ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t ptr ofs=Yj s ptr ofs) \/
exists u last w,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ptr ofs=Yj s ptr ofs/\locals u=locals s|+ (key,w) /\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yh0 body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:Yj z ptr ofs=Yj s ptr ofs).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y1q s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(YiBK ev msg ptr ofs Fr Watch). }
assert(Se:YcH(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YVm body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(YgV o z t ev rec Ft Iz)|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YxA s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YrE(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YXy s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(YZz s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YRl _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(YgV o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma YiBO {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b key sh f es q r ptr ofs:
YiBJ ev msg ptr ofs ->
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yaf r ->
(qbb o ev rec t/\Yj t ptr ofs=Yj s ptr ofs) \/
exists u last w,reached body start q u/\mapped u/\Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ptr ofs=Yj s ptr ofs/\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.

destruct(Yh0 body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=fun y:state 64 F=>Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b y/\Yj y ptr ofs=Yj s ptr ofs).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx(B&P);split;[exact(YiAv o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|unfold Yj;rewrite(f_equal(@fst _ _)Ex:memory y=memory x);exact P]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Bs eq_refl)Entry Body Fl0)as(Qz&Slot).
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
- right;exists(set_var key v(set_locals(locals s)z)),last,v.
exact(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(YRU o z(set_var key v(set_locals(locals s)z))ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail Ft)))))).
- left;split;[exact(YgV o z t ev rec Ft(proj1(proj2 Qz)))|unfold Yj;rewrite(f_equal memory Ft:memory t=memory z);exact Slot].
Qed.

Theorem YiBP {F}(h t:state 64 F)q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ptr ofs:
YiBJ ev msg ptr ofs ->
mapped h ->Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->Yaf r ->
(qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Watch Ms Bh Run Good.
pose proof(YiBK ev msg ptr ofs(proj1(proj1 Bh))Watch)as Safe.
set(Post:=fun t:state 64 F=> (qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/
exists u last c,reached(copy_bindings q)h q u/\mapped u/\Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\
Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\
evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[Done|(u&last&c&A&M&I&Ptr&D&C&E&Eq)].
- left;exact(YiBL h x y ev rec ptr ofs Frame Done).
- right;exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YiBN _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S0 Bh Run Good)
as[Done|(u1&l1&v1&S1&M1&B1&P1&L1&R1&F1)];[left;exact Done|].
apply(Back _ _ F1).
destruct(YiAt _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2&P2&A2&_&R2&F2).
apply(Back _ _ F2).
rewrite P1 in P2.
destruct(YiBN _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S2 B2 R2 Good)
as[Done|(u3&l3&v3&S3&M3&B3&P3&L3&R3&F3)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P2))|].
apply(Back _ _ F3).
rewrite P2 in P3.
destruct(YiBN _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S3 B3 R3 Good)
as[Done|(u4&l4&v4&S4&M4&B4&P4&L4&R4&F4)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P3))|].
apply(Back _ _ F4).
rewrite P3 in P4.
destruct(YiBN _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S4 B4 R4 Good)
as[Done|(u5&l5&v5&S5&M5&B5&P5&L5&R5&F5)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P4))|].
apply(Back _ _ F5).
rewrite P4 in P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YiBO _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r ptr ofs Watch Ar6 Ms S5 B5 R5 Good)
as[Done|(u6&l6&v6&S6&M6&B6&P6&L6&R6&F6)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P5))|].
apply(Back _ _ F6).
rewrite P5 in P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YiBO _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r ptr ofs Watch Ar7 Ms S6 B6 R6 Good)
as[Done|(u7&l7&v7&S7&M7&B7&P7&L7&R7&F7)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P6))|].
apply(Back _ _ F7).
rewrite P6 in P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YiBO _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r ptr ofs Watch Ar8 Ms S7 B7 R7 Good)
as[Done|(u8&l8&v8&S8&M8&B8&P8&L8&R8&F8)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P7))|].
apply(Back _ _ F8).
rewrite P7 in P8.
destruct(YiAw _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S8 B8 R8 Good)
as[Done|(u9&l9&v9&S9&M9&B9&P9&L9&R9&F9)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P8))|].
apply(Back _ _ F9).
rewrite P8 in P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YiBO _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r ptr ofs Watch Ar10 Ms S9 B9 R9 Good)
as[Done|(u10&l10&v10&S10&M10&B10&P10&L10&R10&F10)];[left;exact(conj(proj1 Done)(eq_trans(proj2 Done)P9))|].
apply(Back _ _ F10).
rewrite P9 in P10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact B10|split;[exact P10|]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End QcNY.

Module QcNZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbHK Qar QY QT Qpa QU QcA QZ QbM QOl Q6P Qsu QdX Qyr QQ QeI Qgr Qag Qbo Qmc QN QkE Qas Qcp Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Lemma YiBQ {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:
Y8 s ->mapped s ->Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->
locals t=locals s/\Y8 t/\(forall i,i<280 ->Yj t ev i=Yj s ev i) /\(Yad s ev ->Yad t ev) /\exists aa ak,Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N&Ix&LF&LH).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Setup:YfR s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(YeV s ev rec(proj1(proj1 Ix)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp&top&_&_&_&_&_&_&_&T&Fp&_&Le&_).
rewrite T in Top;injection Top as<-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YiAz en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr
(YgV o s en ev rec eq_refl Ix)
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(YhG s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(YdM s en _ _ eq_refl Idx)Body)as(I1&I2&I3).
split;[exact Loc|].
pose proof(YgV o z t ev rec Ft I1)as Jt.
pose proof(YnL s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(YfgI en z ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w c rv Fr M Se
(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl)Hi Fit eq_refl eq_refl Body)as(Sz&High&Buf&Hz).
split;[exact(proj1(YnL z t ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yy _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)Sz))|].
split.
{ intros i Small;unfold Yj;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;lia. }
split;[intros b0;exact(proj2 Jt)|].
destruct Sz as(_&_&St&_&aa&ak&Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(Yil z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft(conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz
(f_equal(@Yy _)Ft)(f_equal(@memaddrs 64 _)Ft)(f_equal(@be 64 _)Ft)).
Qed.
End QcNZ.

Module QcNa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QZq QbHK Qar Qe2 QY QU Qau QcH Qaj Qn5 QaU Qbq Q3y QOl Qkb QcNY QcNZ Qsu QdX QQ QbT QeF Qab Qai QJ Qac Qbo Qaa QN QG Qav QcNX QcNW.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Theorem YiBR input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ptr ofs:
YiBJ ev msg ptr ofs ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
(qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Y8 u/\
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u/\
Yj u ptr ofs=Yj h ptr ofs/\Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros Watch D start Root Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YiBP h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch Ms Bh Run0 Good)
as[Done|(u3&l3&c&S3&M3&B3&Ptr3&A3&C3&R3&F3)];[left;exact Done|].
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;exact(YiBL h l3 t ev rec ptr ofs F3(YiBM u3 l3 h ev rec Ye8 2 _ msg ptr ofs Watch Cc M3 Fr Gap I3 E Lf Ptr3)). }
destruct(YiBM u3 u4 h ev rec Ye8 2 None msg ptr ofs Watch Cc M3 Fr Gap I3 E Logic.I Ptr3)as(I4&Ptr4).
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YiBQ u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Keep:Yj u5 ptr ofs=Yj u4 ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)].
- exact(High5 112 ltac:(lia)).
- exact(proj1(proj2(YiBG u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5))). }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(eq_trans Keep Ptr4)(conj A5(conj R5 F3))))))).
Qed.
End QcNa.

Module QcNb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY Qh2 QZ QbM Qx6 QOl QpW QdH Qlc QQ Qi7 QJ QN QdB QG Qav QcNX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Lemma YiBS {F}(start x t o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ptr ofs:
YiBJ ev msg ptr ofs ->
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "extend_memory")args Yc9 ls rt ->
evaluate(Yc9,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
Ynx o ev rec bs pl rows n bo arr tx log builder msg fence first a b t/\
Yad t ev/\Y8 t/\Yj t ptr ofs=Yj x ptr ofs.
Proof.
intros Watch site Cs Root M(N& (Xx&Bf0) & (_&Links) &Handles)Bf Ba Enter Body.
destruct N as(Fe&Gap);pose proof(conj Fe Gap)as N.
destruct(YFm start x t o site ev rec args Yc9 ls rt _ Cs Root(conj eq_refl eq_refl)M Fe Gap
(conj Xx(conj Bf Ba))Enter Body Logic.I)as(Xt&Bt&At).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YlS ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
2:{ split;[exact Bt|split;[exact At|]].
destruct Watch as[(-> & ->)|(-> & -> &Below)];[|exact(Low _ Below)].
unfold Yj;apply Hz;
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(conj Xt Bt)|]].
- split;[split;[exact(proj1 Sz)|]|exact(YRY x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(YyL x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold Yj;apply Hz;
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcNb.

Module QcNc.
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
Import Qjl QwP QjA Qar QT QU QbHM QbHN Qan Qaj QgL Qkb Qsu Qr2 QQ QbT Qa8 Qbm Qab Qai QJ QeI Qgr Qaa Qaj5 QaI QN QkE QG Qaz Qam Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Import alignment.

Theorem YiBT input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
w2n rec+104<=w2n ev ->qbb o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Gap Ix RM C Idx Order Addr High Fit Run addr Above.

assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YgV o ex en ev rec eq_refl Ix)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target)by(left;exact(conj High Fit)).
destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y2W input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(YfgR input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yddm en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yz)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QcNc.

Module QcNd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QZq QbSD Qar QY QT QU Qnk Qh2 Qan QZ Qaj QaU QOl Qkb QcNa QcNb Qsu QcNc Q7t QQ QbT Qa8 Qab Qai QJ Qac Qag Qbo Qaa QN QG Qd8 Qam Qav Qae QcNX Qba0.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Theorem YiBU input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b ptr ofs:
YiBJ ev msg ptr ofs ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in

let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->
Yaj bs tx ->
Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
(qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs) \/
YzL fb h ev(strlit "warm_after_charge") /\YzL fb h ev(strlit "ext_code_of") /\
(exists u last,reached fb h YzO u/\mapped u/\qbb h ev rec u/\Yj u ptr ofs=Yj h ptr ofs/\
evaluate(YzO,u)=(r,last) /\Yl t=Yl last).
Proof.
intros Watch D start fb Root Order Bh Sponge U P Run Good Low.
pose proof Bh as(N&_).
destruct N as(Fr&Gap).
destruct(YiBR input ctxt s0 k YxD h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch
D Root Bh U P Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Ba&Bx&Ptrx&Addr&Rx&F)].
{ left;exact Done. }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(YiBS start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ptr ofs Watch
C Hit M Bx(proj2(proj1(proj2 Bx)))Ba Ent Eval)as(By&Bfy&Bay&Ptry).
pose proof(YRU h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YRU h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&Ien&_& (RMen&Cache&Idx) &_).
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Yn _ _ _ _ _ _ Root In)as HitCode.
destruct(Yi3F input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Fr Gap Ien RMen Idx Order Kaddr(or_introl(conj Hi Fit))Body)as(Iz&Upper).
assert(Ptrz:Yj z ptr ofs=Yj en ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> &_)];[exact Upper|].
exact(proj1(YgWS input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _
D HitCode U P ltac:(lia)Sponge RMen Cache Idx Order Kaddr Hi Fit Body)). }
pose proof(YiBT input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia)Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply Cells.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Ptr5:Yj u5 ptr ofs=Yj h ptr ofs).
{ unfold Yj;rewrite(f_equal memory Frame:memory u5=memory y);exact(eq_trans Ptry Ptrx). }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)
(conj(YgV h z u ev rec eq_refl Iz)(conj(eq_trans Ptrz Ptr5)(conj Tail(eq_trans F Ft)))))).
Qed.
End QcNd.

Module QcNe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjA QZq Q8s Qo2 Qe2 QT Qng Qap QbM QbNG QaU Qbq Q3y Qkb Qsu QQ Qab Qao QJ Qbw Qag QN QkE Qam QY QZ QcNX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.
Lemma YiBV {F}(x z h:state 64 F)ev rec args p ls rt r msg ptr ofs:
YiBJ ev msg ptr ofs ->
panSem.code x=Yi ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->
copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->qbb h ev rec z/\Yj z ptr ofs=Yj x ptr ofs.
Proof.
intros Watch Cy Fr Gap(Bank&Buf)Span En Body Flow.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1 Bank))as(sp&Top&_&Bound).
destruct(proj1(proj1 Bank))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
split.
2:{ unfold Yj;apply W;destruct Watch as[(-> & ->)|(-> & -> &Low)];[right|left;lia].
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YBZ h x z ev rec Fr Gap _ _ Bank Buf).
- intros k _;rewrite G;reflexivity.
- intros addr A;apply W;right;lia.
Qed.

Lemma YiBW {F}(x z h:state 64 F)ev rec r msg ptr ofs:
YiBJ ev msg ptr ofs ->
mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->Yj x ptr ofs=Yj h ptr ofs ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->qbb h ev rec z/\Yj z ptr ofs=Yj h ptr ofs.
Proof.
intros Watch M Fr Gap B Ptr0 Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun y:state 64 F=>qbb h ev rec y/\Yj y ptr ofs=Yj h ptr ofs).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)
by(intros s t E _ _(H&Ptr);split;[exact(Ypa h s t ev rec E H)|unfold Yj;rewrite(f_equal(@fst _ _)E:memory t=memory s);exact Ptr]).
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Ptr)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YiBV u y h ev rec args p ls rt o msg ptr ofs Watch(proj1(path_mapped _ _ _ _ M At))Fr Gap I
(Span site args u At Here(proj2 I))Entry Body Flow)as(Q&Eq);exact(conj Q(eq_trans Eq Ptr)). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)(conj B Ptr0)E Lf).
- destruct(Guard _ _(reached_root _ _)(conj B Ptr0)E Logic.I)as(Q&Ptr).
exact(YiBM y z h ev rec copy_pc 3 r msg ptr ofs Watch ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)
Fr Gap Q R Lf Ptr).
Qed.
End QcNe.

Module QcNf.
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
Import BBCopy QbSI QbSJ Qb3 QaJ Qap QbM Qaj QwN QbEK QSX QOl Qkb QcNd QcNe Qsu QQ QbT Qbm Qab Qai QJ Qaa QN Q1p QGL QG.
Import QT Q3y QY QaU QUG QWR Qfb Qac Qd3 Qan QcNX Qid Qkz QS8 QdX Qfv QaF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem YiBX input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
Yd8 a ->YgT a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ->
Yet a bs pl rows n bo arr tx log builder msg fence first ->YiBJ ev msg ptr ofs ->qbb a ev rec u/\Yj u ptr ofs=Yj a ptr ofs.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready L LH Watch.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 60 YAT)by(cbn;tauto).
assert(Handler:forall h t r,reached YA a(Yh(YtW 60))h ->
Yl h=Yl a ->evaluate(Yh(YtW 60),h)=(r,t) ->Yaf r ->
qbb a ev rec t/\Yj t ptr ofs=Yj a ptr ofs).
{ intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Bh:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YRU h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t ptr ofs=Yj h ptr ofs).
{ pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct(YiBU input ctxt s0 k h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs Watch
D Site Order Bh Floor U P Body Good ltac:(lia))as[Done|(Warm&Code&x&last&Visit&Mx&Ix&Ptr&Tail&Frame)].
- exact Done.
- apply(YiBL h last t ev rec ptr ofs Frame).
destruct(YiBW x last h ev rec r msg ptr ofs Watch Mx Fr Gap Ix Ptr
(Y6N a ev rec M Fr Gap St Pb Ready h E(Y8g h ev(proj1 Mh)Warm Code)x Visit)
Tail Good)as(Q&Slot);exact(conj Q Slot). }
destruct Final as(((Stack&Obs) &Buf) &Slot);split.
2:{ unfold Yj;rewrite<-(f_equal memory E:memory h=memory a);exact Slot. }
refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
}
split.
- refine(Yhyl a u ev rec 60 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good;exact(proj1(Handler h t r At E Body Good)).
- assert(Hand:YeC ev rec(ptr+n2w ofs)%w).
{ destruct Watch as[(-> & ->)|(-> & -> &Lo)].
- exact(proj1(proj2(Y6k a ev rec Fr Gap St))).
- exact(proj1(proj2(YT9 a ev rec _ Fr Gap St Lo))). }
refine(YVg YA a a u ev rec 60 _ Byte(reached_root _ _)Fetch M Fr Gap(YcD a ev rec St)Hand _ Run).
intros h t r At E Body Good.
destruct(Handler h t r At E Body Good)as(((Stack&Obs) &Buf) &Slot).
unfold Yj in Slot;rewrite<-Slot.
destruct Watch as[(-> & ->)|(-> & -> &Lo)].
+exact(proj2(proj2(Y6k t ev rec Fr Gap Stack))).
+exact(YWZ t ev rec _ _ Lo Stack eq_refl).
Qed.

Theorem YiBY input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
Yd8 a ->YRf a ev rec ->qbb a ev rec u/\Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
exact(YiBX input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ev 112
D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_introl(conj eq_refl eq_refl))).
Qed.

Theorem YiBZ input ctxt s0 k lower(a u:S)ev rec
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->Yd8 a ->
eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
YlU bs pl rows n bo arr tx log builder msg fence first a ->
YoK a ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Ready Fetch Run Low St Pb Fr Gap(e&rr&aa&ak&_&_&_&L)Core Sponge.
pose proof L as((E0&R0&_) &Rm&_).
pose proof St as((A&B&_) &_).
unfold YF in E0,A;rewrite A in E0;injection E0 as<-;rewrite B in R0;injection R0 as<-.
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(Yhyw a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }

exact(proj2(YiBX input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak msg 32
D U P Root Fetch Run Low St Pb Fr Gap Ready L LH(or_intror(conj eq_refl(conj eq_refl Below))))).
Qed.

Theorem YiBa input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->
Yd8 a ->YRf a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head.
exact(proj1(YiBY input ctxt s0 k lower a u ev rec D U P Root Fetch Run Low St Pb Fr Gap Ready Head)).
Qed.
End QcNf.

Module QcNg.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QfA QkN Qb5 QvQ QjC QeA QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh Qu7 QuP Qil QlU QCV QtU.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNg.

Module QcNh.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qid QbRQ QeC Qjj QfA QkN Qb5 QvQ QjC QaF QaM QcO QcDy Q0n QeA QcKF QcJp QdH Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QZr QwO QcFy Qxl QG Qwo Qnh Qu7 QuP Qil QcNg QlU QCV QtU QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNh.

Module QcNi.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QfA QkN Qb5 QvQ QjC QcKG QeA QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh Qu7 QuP Qil QcNh QlU QCV QtU.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNi.

Module QcNj.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QfA QkN Qb5 QvQ QjC QcKG QeA QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh Qu7 QuP Qil QcNh QlU QCV QtU Qvr QcNi.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNj.

Module QcNk.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC BBCall QbRM QfA BBCopy QtI Qqk QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QcDy Q0n QeA QcNf QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QJ QwL Qis Qcy QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNj QlU QCV QtU QbRR Qav.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNk.

Module QcNl.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNl.

Module Qjk.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qqk Qac Qb3 Qap.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Definition YiBb(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBO a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBf a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBj a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->List.In(w2n op)(YiAj++YmX) ->~Yd8(dec_clock x) ->YbR start y.

Definition YiBc(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
Yd8 s ->exists l,YLX(Yl s)ev rec l.
End Qjk.

Module QcNm.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qqk Qac Qb3 Qap Qjk QjT.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNm.

Module QcNn.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qqk Qac Qb3 Qap Qjk QjT QcNm QcJv.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNn.

Module QcNo.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qe7 Qid QbRQ QeC QfA QkN Qb5 QvQ QjC Qvr QaF QaM QcO QcDy Q0n QeA QjT QcJp Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QZr QwO QcFy Qxl QG Qru Qwo Qnh Qu7 QuP Qil QcNl Qjk QcNn QlU QCV QtU QbRR.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
End QcNo.

Module Quk.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qe7 QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qqk Qac Qb3 Qap Qjk QjT QcNm QcJv QcNT QcNS.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.

Import QcNo Qru QbM Qs2 QbY QbP Qkb Qau Qqk.
Definition YiBd(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBO a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBf a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBj a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->List.In(w2n op)YnS ->
forall ev rec tail root stack,YaK x ev rec tail ->Yay a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad a ev ->
qbb a ev rec u \/YUk start a a u ev rec tail lower/\YiAg a u(w2n op).
End Quk.

Module QcNp.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr QcNT QcNS.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qac Qb3 Qap Qjk QjT QcNm QcJv Qe7 QbM Quk Qs2 QbY QbP Qkb Qau Qqk Qy3 QcNM QbT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition YiBe(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBO a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBf a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBj a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->List.In(w2n op)[240;241;242;245] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yay a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad a ev ->
qbb a ev rec u \/YUk start a a u ev rec tail lower/\YiAg a u(w2n op).
End QcNp.

Module QcNq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QhY QblB Qbvo QJs QyK QY QT Qon QcA QZ Qap QbU QqH QpW Qyx QQ QjE Qe8 QeF Qab QDt Qao Qbw Qag Qbz Qkw Qk5 Qy3 QN Qam Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yiq x ev).

Lemma entry_transfer:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof. intros x z E _ _;exact(rjbL_data o x z ev rec E). Qed.

Theorem YiBf(e:state 64 F)stmt bnd extra special suffix:
Yj3 special(effect_function bnd 5)suffix=true ->
(forall f,bnd f=true ->Ywq f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(Ydr YhW f=true \/extra f=true) ->YN site f args ->
YcE stmt e Inv site f args) ->
(forall q,special q=true ->Ypt q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdW stmt e Inv q) ->
YdW stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(YY3 x z ev Fits);intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(YAa _ e Inv T0 _(YoW _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(conj Ix Fits)as Full.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split.
2:{ subst f;apply(YY3 x z ev Fits);intros i I;unfold Yj.
apply(YeT0 x z args p ls rt r0 ev(proj1 Mx)Ev Enter Body Fl);
intro Eq;apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
subst f;split.
*exact(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
2:{ subst f;exact(Ygw4 x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
subst f;split.
*exact(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Yvs _ e ev rec M Fr site _ args(or_introl eq_refl)Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(YY3 x z ev Fits);intros i I;unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(Ypt q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix&Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split;[exact(Yfys x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl)|].
exact(YhGr ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj1 Ix))))Body Fl Fits).
Qed.

Theorem YiBg(e y:state 64 F)stmt bnd extra special:
(exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix/\

Yj3 special(effect_function bnd 5)suffix=true) ->
(forall f,bnd f=true ->Ywq f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(Ydr YhW f=true \/extra f=true) ->YN site f args ->
YcE stmt e Inv site f args) ->
(forall q,special q=true ->Ypt q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
YdW stmt e Inv q) ->
Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros(key&sh&es&tail& -> &Check)Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
pose proof(proj1(proj1 Seed))as St.
refine(Ygw5 e y key sh es tail ev rec Entry M Fr St entry_transfer _
(YiBf e stmt bnd extra special tail Check Class M Writers Special)Seed Run).
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(Yj7 _ e o ev rec stmt(strlit "stack_pop")es M Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Yvs _ e ev rec M Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.

Theorem YiBh(e y:state 64 F)f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,Ydr YhW f=true ->YN site f args ->
YcE(YdK(Yh f0))e Inv site f args) ->
Entry e ->evaluate(YdK(Yh f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(YiBg e y _ Ywq(fun _=>false)Ypt _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _[W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End QcNq.

Module QcNr.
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
Import QblB Qbvp QbDL Qpm QY QT QU Qkd QbRG QbRF Qj8 Qb3 QaJ Qap QbU QbM QDW Q7S Qkb QpW QcNq QaN QQ QjE Qbm Qab QoU QbEP Qao QJ Qbw Qac Qag Qk5 Qy3 Qiu Qaa QN QG Qd8 Qav QcNO QcNJ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YiBi(start e t:S)f0 ev rec ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args) ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(fun x=>rjbL e ev rec x/\Yiq x ev)site f args) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->
exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl7 en/\
rjbL e ev rec en/\Yiq en ev/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(flag<>ValWord(n2w 1) ->Ydw e t ev rec/\Yad t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Rooms Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(YfSm op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Fit:rjbL e ev rec pre/\Yiq pre ev).
{ refine(YiBh e ev rec Fe Gap e pre f0 Kind M _ Ie Pre).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YFm start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhGw start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
destruct Fit as(Ipre&Fpre).
assert(Fen:Yiq en ev).
{ apply(YY3 pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst Data:memory pre=memory en). }
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact Fen|split;[exact One|]]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(Yfyq en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:Ydw e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:Ydw e post ev rec).
{ apply(Yrf e mid post ev rec);[|exact Im].
unfold Yy;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(YMp post fin e ev rec QDW.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfSk en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:YiG post ev rec).
{ apply(Ysm mid post ev rec);[|exact Bmid].
unfold Yy;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(Ysl QDW.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yy t=Yy fin)
by(unfold Yy;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),(f_equal(@globals 64 _)End:globals t=globals fin);reflexivity).
split;[exact(Yrf e fin t ev rec Et Ifin)|exact(proj2(Ysm fin t ev rec Et Bfin))].
Qed.

Definition YiBj {F}(s z:state 64 F)ev rec:=
exists en mid,reached YA s(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl7 en/\quiet_path s en/\YiAM s en ev/\qbb s ev rec en/\Yiq en ev/\Yy z=Yy mid.

Theorem YiBk(start s t:S)ev rec op:
(op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->
Yl e=Yl(Ya0 s(n2w op)) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->
Yl e=Yl(Ya0 s(n2w op)) ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(fun x=>rjbL e ev rec x/\Yiq x ev)site f args)) ->
evaluate(YA,s)=(None,t) ->
(Ydw s t ev rec/\Yad t ev) \/(exists z,YiBj s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Call.
pose proof(YiO YA s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 s(n2w op))=Yi)by exact(proj1 M).
apply(YgBM s t ev rec(n2w op)(fun z=>YiBj s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(YgBN op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yl h=Yl(Ya0 s(n2w op)) ->
Yy h=Yy s/\mapped h/\Yay h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yer s h ev rec MGh Sx)|split;[exact(Yen s h ev MGh Bf)|]]]].
unfold Y8,YaL in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(Yet8 _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiBi start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)(RR h f0 Kind AtH AtG En)Sh Bh Ah HRun)
as(en&mid&flag&Inner&CallG&Qg&Ien&Fits&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Qg|split]].
{ exists f0,h;exact(conj Kind(conj AtH Inner)). }
split.
{ exact(YiAN op _ s h t' en ev value Op Fb Mh Fe(proj1(proj1 Sx))MGh HRun Inner). }
split.
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yy HostMemory.HostMemory)(eq_trans HEnd(One F1)))].
+left.
destruct(Rej F1)as((St&Ot) &Pt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yer t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yen t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZ9 _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfyz start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yer t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ysm t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcNr.

Module QcNs.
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
Import QT QEs Qnk QcLR QaJ Qap Qbr Qaj Q9h QRo QpW Qsz QQ Qab Qai QcLS Qao QJ Qbw Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YiBl input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
Yi3M(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(has_room o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At(Ix&Fits)Enter Body Fl.
split;[exact(Yi3P input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YrZ a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4H en z ev Fe Fits(Yi4G input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4J input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body Fits).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3J en z ex C Body).
Qed.
End QcNs.

Module QcNt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb8 QT Qpa Qkd Q8U QPy Qb3 QaJ Qap QbU QAX Qrk QQ QbT QjE Qai QcLS Qao QJ Qbw Qac Qag QcNs Qk5 Qaa QN QG QEw QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiBm input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yh5 op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->YrD(Yob op)z P) ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->
YcE(YdK(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
refine(YiBl input ctxt s0 k lower a u e e ev rec Yg6 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6Q input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcNt.

Module QcNu.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QKp QaB QY QT QU QDr QcA Qap QaU Qkb Qsu Qsz QQ Qbm Qab Qbn QcLS Qao QJ Qac Qbz Qy3 Qbo QN Qas Qc0 QhR Qad Qam Qcp Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem warm_address_above {F}(s t o:state 64 F)ev rec r hp addr ret:
YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeYu en fin hp r addr(n2w 1)rv(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiBn {F} root(start o:state 64 F)ev rec site args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_above(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma YiBo {F} root(start o:state 64 F)ev rec site args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Yiq x ev ->Yiq z ev.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl Fits.
apply(Yi4H x z ev Fe Fits).
exact(YiBn root start o ev rec site args M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl).
Qed.
End QcNu.

Module QcNv.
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
Import QY QT QZ Qap QaU QRo QpW QcLS QJ Qbw QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Definition YiBp root(e o:S)ev rec site f args:=
forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
rjbL o ev rec z/\forall addr,w2n ev<=w2n addr ->memory z addr=memory x addr.

Lemma YiBq root(e o:S)ev rec site f args:
YH ev ->YiBp root e o ev rec site f args ->
YcE root e(has_room o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
exact(conj Iz(Yi4H x z ev Fe Fits High)).
Qed.

Lemma YiBr root(e o:S)ev rec site f args:
YH ev ->YiBp root e o ev rec site f args ->
YcE root e(Yi3N o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Slot)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
split;[exact Iz|rewrite<-Slot;unfold Yj;apply High].
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcNv.

Module QcNw.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ Qbg QT QU Qnk QaJ Qap QbEX Qbr Qaj QcLK Qkb Qsu Qsz QQ QbT Qbm Qab Qai QcLS Qao QJ Qbw Qy3 Qaa QXy QaI QN Qb9L QkE QG Qam QcNv.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YiBs input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->forall a,w2n ev<=w2n a ->memory z a=memory en a.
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
intros addr Bnd;apply High;lia.
Qed.
Lemma YiBt input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
YiBp(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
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
- exact(YiBs input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(Ypa o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcNw.

Module QcNx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcNw Q3s Qxg QxQ Qb8 QT Qpa Qkd QPy Qb3 QaJ QZ Qap QbU QAX Qbr Qf5 Quo Qrk QQ QbT QjE Q7W QVp Qai QcLS Qaf Qao QJ Qbw Qac Qag QcNs Qaa QN QG QPu QiE Qav Qae QRo QpW QY QcNv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiBu(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
YiBp(before_mark YbX(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiBt input ctxt s0 k lower a u e o ev rec YbX _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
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

Lemma YiBv input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
YcE(before_mark YbX(Yh f0))e(has_room e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Here.
apply YiBq;[exact Fe|].
exact(YiBu e input ctxt s0 k lower a u e f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb Here).
Qed.

Lemma YiBw input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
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
YcE(before_mark YbX(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
refine(YiBl input ctxt s0 k lower a u e e ev rec YbX _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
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

Lemma YiBx(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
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
YcE(before_mark YbX(Yh f0))e(Yi3N o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0&Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0/\Yj z0 ev 112=Yj x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)). }
refine(Yi3O input ctxt s0 k lower a u e o ev rec YbX _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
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
End QcNx.

Module QcNy.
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
Import QT Qnk QaJ Qap Qbr Qaj QVe Qsz QQ Qab QVg Qai QcLS Qao QJ Qbw Qaa QN QkE QG Qam QcNu QcNv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YiBy input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))) ->
YiBp(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(YgBT input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Site Rd))as Me.
exact(YiBn _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At
(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma YiBz input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(has_room o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiBq;[exact Fe|].
exact(YiBy input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
Lemma YiC0 input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y5T(set_locals ls(dec_clock x))) ->
YiBp(before_mark mark body)e o ev rec site(strlit "get_account")args.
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
Lemma YiC1 input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y5T(set_locals ls(dec_clock x))) ->
YcE(before_mark mark body)e(has_room o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiBq;[exact Fe|].
exact(YiC0 input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
End QcNy.

Module QcNz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QblB QbXp QxQ QY QT Qap QbU Qbr QT3 QD5 QqH QbNF QpW QcNq QQ QjE Qab Q3O QcLS Qao Qbw QN Qam Qa6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Theorem YiC2 {F}(e y:state 64 F)ev rec f0 bnd:
((f0=guestFn_op_call/\bnd=YNc) \/ (f0=guestFn_op_callcode/\bnd=cc_bnd)) ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,bnd f=true ->(Ydr YhW f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
YcE(before_mark YbX(Yh f0))e(has_room e ev rec)site f args) ->
rjbL e ev rec e ->evaluate(before_mark YbX(Yh f0),e)=(None,y) ->has_room e ev rec y.
Proof.
intros Kind M Fr Gap Writers.
refine(YiBg e ev rec Fr Gap e y _ bnd funds_extra Ypt _ _ M _ _).
- destruct Kind as[(-> & ->)|(-> & ->)];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;assert(C:YNc f=true).
{ destruct Kind as[(_& ->)|(_& ->)];[exact B|unfold YNc;rewrite B;reflexivity]. }
clear B;rename C into B;unfold YNc,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;
apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args B[Wr|Ext]Here;[exact(Writers site f args B(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+exact(Writers site f args B(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+exact(Writers site f args B(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&Fits)En Body Flow.
split;[exact(Yfz7 _ e e ev rec site args M Fr Gap Here x p ls rt r0 z At Ix En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YGl(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
apply(YY3 x z ev Fits);intros i I;unfold Yj;apply Keep;intros j J Eq.
apply Qa6.Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- intros;congruence.
Qed.
End QcNz.

Module QcO0.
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
Import QaB QblB Q7r QbfC QbfK Qbvp Qch QbDL Qpm QxQ QjP QY QT QU Qkd Qj8 Qb3 Qap QbU Qbr QbM QDW QT3 QJd QD5 QQ1 QbNF Qkb QpW QaN QQ QjE Qbm Qab QcNz QcLS Qao QJ Qbw Qac Qag QN QG Qav QcNN.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Definition paid_ready(h:S)f0:=
forall pre u tgt,evaluate(before_mark YbX(Yh f0),h)=(None,pre) ->
caller_path YbX tgt u(Yh f0)h ->Yy pre=Yy u ->
YgjI pre u.

Theorem YiC3(start e t:S)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) ->
paid_ready e guestFn_op_callcode ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) ->
(Ydw e t ev rec/\Yad t ev) \/
(exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\
has_room e ev rec en/\YiAJ e en ev/\YzY en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(YgF _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiC2 e pre ev rec guestFn_op_callcode cc_bnd(or_intror(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgI YbX _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YFm start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhGw start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre&Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydw e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YMp m last e ev rec QDW.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ysl QDW.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yy t=Yy last)by exact(f_equal(@Yy _)Exit).
exact(conj(Yrf e last t ev rec Et Bl)(proj2(Ysm last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfz2 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Yg0K cc_pay _ _ _ _(or_introl eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QDW.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yy en=Yy pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiAL e u en ev 242 _(or_intror eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y2X _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(YY3 pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(Yfyq en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSk en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy _)SFm).
apply Tail;split.
*apply(Yrf e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ysm mid m ev rec Em Pm)).
Qed.

Theorem YiC4(start e t:S)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(has_room e ev rec)site f args) ->
paid_ready e guestFn_op_call ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
(Ydw e t ev rec/\Yad t ev) \/
(exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\
has_room e ev rec en/\YiAJ e en ev/\YzY en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
destruct(YgF _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiC2 e pre ev rec guestFn_op_call YNc(or_introl(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgI YbX _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YFm start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhGw start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre&Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydw e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YMp m last e ev rec QDW.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ysl QDW.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yy t=Yy last)by exact(f_equal(@Yy _)Exit).
exact(conj(Yrf e last t ev rec Et Bl)(proj2(Ysm last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(YfzD u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Yg0K YuT _ _ _ _(or_intror eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QDW.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yy en=Yy pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiAL e u en ev 241 _(or_introl eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y2X _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(YY3 pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(Yfyq en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSk en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy _)SFm).
apply Tail;split.
*apply(Yrf e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ysm mid m ev rec Em Pm)).
Qed.
End QcO0.

Module QcO1.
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
Import QbfK Qpm QxQ QT QU QbRF Qj8 Qb3 QaJ Qap QbU Qbr Qf5 QbM QbES QbNF Qkb QpW QQ QjE Qbm QcO0 QcLS Qao QJ Qbw Qac Qag Qy3 Qiu Qaa QN QG Qd8 Qav QcNN.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Definition YiC5(s z:S)ev rec:=
exists en mid,reached YA s(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
YzY en/\YiAJ s en ev/\qbb s ev rec en/\Yiq en ev/\Yy z=Yy mid.

Theorem YiC6(start s t:S)ev rec:
panSem.code start=Yi ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(Ya0 s(n2w 242)) ->
forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
(forall e,reached YA s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(Ya0 s(n2w 242)) ->
forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) ->
(forall e,reached YA s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(Ya0 s(n2w 242)) ->
paid_ready e guestFn_op_callcode) ->
evaluate(YA,s)=(None,t) ->
(Ydw s t ev rec/\Yad t ev) \/(exists z,YiC5 s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(YiO YA s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(YgBM s t ev rec(n2w 242)(fun z=>YiC5 s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(Ya0 s(n2w 242)) ->
Yy h=Yy s/\mapped h/\Yay h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy _)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yer s h ev rec MGh Sx)|split;[exact(Yen s h ev MGh Bf)|]]]].
unfold Y8,YaL in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfZY _ s _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yaz 242)with guestFn_op_callcode in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiC3 start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy _)HEnd).
pose proof(Yer t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yen t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiAK s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yy _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZZ _ s _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yaz 242)with guestFn_op_callcode in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfz5 start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy _)HEnd).
pose proof(Yer t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ysm t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.

Theorem YiC7(start s t:S)ev rec:
panSem.code start=Yi ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
(forall e,reached YA s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(Ya0 s(n2w 241)) ->
forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->
(forall e,reached YA s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(Ya0 s(n2w 241)) ->
forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(has_room e ev rec)site f args) ->
(forall e,reached YA s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(Ya0 s(n2w 241)) ->
paid_ready e guestFn_op_call) ->
evaluate(YA,s)=(None,t) ->
(Ydw s t ev rec/\Yad t ev) \/(exists z,YiC5 s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(YiO YA s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(YgBM s t ev rec(n2w 241)(fun z=>YiC5 s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(Ya0 s(n2w 241)) ->
Yy h=Yy s/\mapped h/\Yay h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy _)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yer s h ev rec MGh Sx)|split;[exact(Yen s h ev MGh Bf)|]]]].
unfold Y8,YaL in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfZY _ s _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yaz 241)with guestFn_op_call in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiC4 start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy _)HEnd).
pose proof(Yer t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yen t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(Yn _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiAK s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yy _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfZZ _ s _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yaz 241)with guestFn_op_call in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YfzG start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy _)HEnd).
pose proof(Yer t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ysm t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcO1.

Module QcO2.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr QcNp QcNr QcNt QcLS QcNu Qsz QcNT QcNS.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qac Qb3 Qap Qjk QjT QcNm QcJv Qe7 QbM Quk Qs2 QbY QbP Qkb Qau Qqk Qy3 QcNM QbT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx QcMB QcMC QcMH Q7g Qxg Qf5 QaF QgL QVg QZs QbVz Qef QY Qgr Q7X QcMI QkP.

Import Qkz.
 
Import Qj8 QtU QcNx QcNy QcO0 QcO1 QbfK.
Definition YiC8(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBO a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBf a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBj a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yay a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad a ev ->
qbb a ev rec u \/YUk start a a u ev rec tail lower/\YiAe a u.

Definition YiC9(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBO a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBf a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBj a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->List.In(w2n op)[241;242] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yay a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad a ev ->
forall h,reached YA a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(Ya0 a(n2w(w2n op))) ->
QcO0.paid_ready h(Yaz(w2n op)).

Theorem YiCA input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yi7x start lower ->YmD start lower ->Yi80 start lower ->
YiC9 start lower ->YiC8 start lower ->YiBe start lower.
Proof.
intros D start U P B AWH GS Ready Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(List.In(w2n op)[241;242]))as[Two|No].
2:{ assert(Cr:List.In(w2n op)[240;245])by(cbn[List.In]in I,No|-*;tauto).
destruct(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Cr ev rec tail root stack Chain Ex Nest Pb)as[Keep|Pub].
- left;exact Keep.
- right;split;[exact(proj1 Pub)|intros fresh Cur;split].
+intro Tag;split;[|exact(proj2 Pub)];destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq.
+split.
2:{ intro Other;exfalso;apply Other;destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq. }
intros _;destruct(proj2 Pub)as(ch&cr&cm&key&_&C&Tag&_).
rewrite Cur in C;injection C as<-;exact Tag. }
pose proof(Ready head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Two ev rec tail root stack Chain Ex Nest Pb)as Fund.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Use:(Ydw a u ev rec/\Yad u ev) \/(exists z,YiC5 a z ev rec/\u=set_locals(locals a)z) ->
qbb a ev rec u \/YUk start a a u ev rec tail lower/\YiAg a u(w2n op)).
{ intros[Ok|(z& (en&mid&Reach&ReturnG&Rows&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiAh(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest
(proj1(proj1 Live))(proj2 Live)Fits
(proj2(proj1 Live))(or_intror Rows)ReturnG(N.le_trans _ _ _ Low Time)
ltac:(rewrite Exit;exact End)ltac:(cbn[List.In]in Two;intuition congruence)Ex ltac:(cbn[List.In]in Two;intuition congruence) (fun _=>Operand)). }
apply Use.
cbn[List.In]in Two;destruct Two as[E241|[E242|[]]].
- symmetry in E241.
assert(Fa:eval a Yaq=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
(or_introl E241)ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi7z a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiC7 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YQM input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBT input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yi6l input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3h input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yi7w input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHi x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);
exact(YKf 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5W _(Yi6z input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi74 input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6a input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YQM input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiBz input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yi6l input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiC1 input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yi7w input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHi x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);
exact(YKf 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5W _(Yi6z input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(YiBv input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiBw input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E241 in Fund;intros h AtH _ En;exact(Fund h AtH En).
- symmetry in E242.
assert(Fa:eval a Yaq=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
(or_intror E242)ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi7z a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiC6 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YQM input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YgBT input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yi6l input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3h input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yi7w input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHi x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);
exact(YKf 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5W _(Yi6z input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6a input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YQM input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiBz input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yi6l input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiC1 input ctxt s0 k lower a u e e ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with
|left Yes=>
let Facts:=Yi7w input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
Yi5Y 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts)
(ltac:(destruct(YHi x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);
exact(YKf 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x z addr Reg Key))))
|right No=>Yi5W _(Yi6z input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiBw input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E242 in Fund;intros h AtH _ En;exact(Fund h AtH En).
Qed.
End QcO2.

Module QcO3.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ Qbg QT QU QcLL QcLP Qnk QaJ Qap QFs Qbr Qaj QbNG Qsu Qsz QQ QbT Qbm Qab QVg Qai QcLS Qao QJ QhT Qaa QXy QaI QN QkE Qa2 QG Qam QcLT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Import alignment.
Theorem YiCB saved input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
forall key,YGd true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
Yi4K saved o ev rec en ->Yi4K saved o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec((Bs&Ps) &Fits).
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
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3r x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3e input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y5r en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y5r en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|apply(Yi4L saved en _ ev Fe Fits);intros addr Bnd;apply High;lia].
exact(Ypa o last _ ev rec eq_refl(YBZ o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma YiCC saved input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->
YSV(before_mark mark body)h(strlit "is_account_alive")Y5T ->
Yhx(before_mark mark body)h(Yi4K saved o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:Yi4K saved o ev rec(set_locals ls(dec_clock x)))by exact(Yi4M saved o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1(proj1 Ien))))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCB saved input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcO3.

Module QcO4.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbbp Qbc0 Qbby Qbc4 Qb9E Qb9J QT Qa3 QU QcLP QcLZ Qap QFs Qaj QbNG QQ QbT Qab Qai Qg7 QcLS QJ Qgr Qac Qag Qaa QaI QN QkE Qnw QG Qad Qae QcLT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiCD saved(o x z:S)ev rec:
Yl z=Yl x ->Yi4K saved o ev rec x ->Yi4K saved o ev rec z.
Proof. intros E;exact(Yi4M saved o x z ev rec(f_equal Yy E)). Qed.

Theorem YiCE saved input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yi4K saved o ev rec s ->Yi4K saved o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(YiCD saved o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YiCD saved o s x ev rec Ex I)as Ix.
destruct(YeV x ev rec(proj1(proj1(proj1 Ix))))as(sp&Sp&Floor&Cap).
assert(Iy:Yi4K saved o ev rec y).
{ destruct Ix as(Ix&Fits).
split.
2:{ refine(Yi4L saved x y ev Fr Fits _);intros addr Hi.
apply(Yf5U x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yz)with scratchStart;lia. }
refine(YBZ o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold YwR,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf5U x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yz)with scratchStart;lia. }
pose proof(YiCD saved o y a ev rec Ea Iy)as Ia.
apply(YiCD saved o b t ev rec Et).
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4b input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YwR ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold YwR;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct Ia as(Ia&Fits).
split.
2:{ refine(Yi4L saved a b ev Fr Fits _);intros addr Hi.
refine(YgbD input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yz)with scratchStart in Lim;lia. }
refine(YBZ o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgbM \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgbM;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbG _ _(@YmP _ name) (Yh guestFn_ws_storage_root_of) (All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgbL a b sp q Ma Spa Read).
- intros addr Hi;refine(YgbD input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yz)with scratchStart in Lim;lia.
Qed.
End QcO4.

Module QcO5.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbbp QT QU QcLc QcLL QcLb QcLP QcO4 QaJ Qap Qbr Qsu Qsz QQ QbT Qe8 Qab QVg Qai QcLS Qaf Qao QJ Qgr QhT Qy3 Qfd Qnx Qaa QN QkE Qa2 QG Qam QcLT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem YiCF saved input ctxt s0 k(en z o:S)ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->Yi4K saved o ev rec en ->Yi4K saved o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr) (I&Fits).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.

pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycl en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YnC en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4d input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia)Sponge Re Te(YnC en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(YeV en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi3f input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YgV o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Fit:parent_watch saved mid ev).
{ refine(Yi4L saved en mid ev Fr Fits _);intros addr H.
exact(YIF input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
apply(YiCD saved o last z ev rec Frame).
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(YiCE saved input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key
(Ycl mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YiCD saved o mid x ev rec eq_refl(conj Im Fit))).
Qed.

Lemma YiCG saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->
YSV(before_mark mark body)h(strlit "account_deployable")deploy_seed ->
Yhx(before_mark mark body)h(Yi4K saved o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(YiCF saved input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(Yi4M saved o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcO5.

Module QcO6.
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

Import Base.
Import Qbg QyK Qe2 Qke Q8J QcLP QyR QcLQ Qap QbU Qbr QD5 Qbq QpP Qyx QQ Qab Qao Qag QhT QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YiCH(writers:funname->bool)f:=bool_decide(f=strlit "u256_lt") ||
bool_decide(f=strlit "charge_state_gas") ||writers f.
Definition YiCI(p:prog 64):=YfZK p||match p with panLang.Store a e=>Yvn[64;72;184]a e|_=>false end.
Definition YiCJ writers:=Yj3 YiCI(YiCH writers).
Example room_segments:
YiCJ YYI(before_mark gc_m1 YbB)=true/\
YiCJ YNh(before_mark gc_m2 YgH)=true/\
YiCJ YSu(before_mark Ysg YcR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition YiCK {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=
forall site f args,writers f=true ->YN site f args ->
Yhx q s(qroom o ev rec)site f args.

Lemma YiCL {F}(s t o:state 64 F)ev rec stmt r writers:
YiCJ writers stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
YiCK o ev rec stmt s writers ->qroom o ev rec s ->evaluate(stmt,s)=(r,t) ->YaW r ->qroom o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qroom o ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Yi49 o x y ev rec E)).

assert(Calls:forall site f args,YEy(YiCH writers)f=true ->YN site f args ->Yhx stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytg;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YiCH in B;rewrite !Bool.orb_true_iff in B;destruct B as[[Lt|Cg]|Wg].
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytg;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytg;exact(Yi4A stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }

refine(YevO stmt s Q(fun x y=>Yi49 o x y ev rec) (fun p=>YiCI p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Yi49 o x z ev rec(Ydk _(YbQ 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YiCI in Sp;apply orb_true_iff in Sp as[Rc|Sp].
- apply YfZL in Rc;subst q.
exact(Yi4B x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
exact(Yi4C x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
End QcO6.

Module QcO7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbQ QYG QbbP QbdQ Qch Q6n Qke QcMX Qb3A Qbr QaN QQ Qbm QJ Qag QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import ListNotations.
Lemma YiCM(s w:S)k sh f args b:
caller_path Yi8H YgH w(DecCall k sh f args b)s ->
exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh/\shape_of v=rt/\
caller_path Yi8H YgH w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;[reflexivity|eassumption]]]]. Qed.

Lemma YiCN(en w:S):
mapped en ->reached YbB en YgH w ->
exists pre,evaluate(before_mark gc_m1 YbB,en)=(None,pre) /\Yy pre=Yy w.
Proof.
intros M At.
pose proof(sequence_spine_path Yi8H Yi8J warming_closed YbB warming_spine en w YgH(proj1 M)At eq_refl)as Path.
rewrite YgZj in Path.
destruct(Qb3A.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfS0 _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfS0 _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3A.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfS0 _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfS0 _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).

set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
rewrite sender_binding in Last.
destruct(YiCM _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Sh&Ty&Next).
rewrite YgZn in Next.
destruct(YiCM _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Sh2&Ty2&Tail).
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3A.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3A.YUS _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgZr _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
refine(YfH gc_m1 gc_t1(set_var(strlit "insufficient")val(set_locals(locals post)t))_ _ _).
rewrite YgZj;unfold post,x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
rewrite sender_binding.
eapply after_bind;[reflexivity|exact Enter|exact Run|exact Sh|exact Ty|].
rewrite YgZn.
eapply after_bind;[reflexivity|exact E|exact Call|exact Sh2|exact Ty2|].
apply at_mark;reflexivity.
Qed.
End QcO7.

Module QcO8.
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

Import Base.
Import HostMemory.
Import Qch Qke Q8J QcMc QcLP QcO6 QSh QyR QcLQ QcO7 Qap Qbr QQ Qab QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCO(en h w o:S)ev rec:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec en ->
reached YbB en YcR h ->reached YcR h YhO w ->
YiCK o ev rec(before_mark gc_m1 YbB)en YYI ->
(forall x,reached YbB en YgH x ->YiCK o ev rec(before_mark gc_m2 YgH)x YNh) ->
YiCK o ev rec(before_mark Ysg YcR)h YSu ->
qroom o ev rec w.
Proof.
intros M Fe Gap I Reach Site First Middle Last.
destruct room_segments as(K1&K2&K3).
destruct(Yi8b en h YcR(proj1 M)Reach(or_intror eq_refl))as(x&Enter&Path).
destruct(YiCN en x M Enter)as(pre&Run&Data).
pose proof(Yi49 o pre x ev rec(eq_sym Data)
(YiCL en pre o ev rec _ None YYI K1 M Fe Gap First I Run Logic.I))as Ix.
destruct(YfH _ _ _ _ _ Path)as(mid&Run2&Data2).
pose proof(Yi49 o mid h ev rec(eq_sym Data2)
(YiCL x mid o ev rec _ None YNh K2(path_mapped _ _ _ _ M Enter)
Fe Gap(Middle x Enter)Ix Run2 Logic.I))as Ih.
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
destruct(YfH _ _ _ _ _(Yi9A _ _ _ start_spine_checked(proj1 Mh)Site))as(stop&Run3&Data3).
exact(Yi49 o stop w ev rec(eq_sym Data3)
(YiCL h stop o ev rec _ None YSu K3 Mh Fe Gap Last Ih Run3 Logic.I)).
Qed.
End QcO8.

Module QcO9.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QT QcLL QcLP Qnk QaJ Qap Qbr Qkb Qsu Qsz QQ Qab QVg Qai QcLS Qao QJ QhT Qaa QN QkE Qa2 QG Qam QcNu QcLT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiCP saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->
YSV(before_mark mark body)h(strlit "get_account")Y5T ->
Yhx(before_mark mark body)h(Yi4K saved o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi3x input ctxt s0 k lower a u h o ev rec mark body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct(YeV _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(Yi4L saved x z ev Fe Fits);intros addr A.
exact(YIF input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Re RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Low).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcO9.

Module QcOA.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QYQ QbJ QaB QY QT QU Qke QcLP QcLg QcA Qap Qbr QbNG Qkb Qsu Qsz QQ Qbn QjV QcLS Qao Qac Qbz QhT Qy3 Qbo QzR Qjh QaI QN QkE Qas Qa2 Qc0 QhR Qad Q63 Qae QcLT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

 
Theorem YiCQ {F} saved(s t o:state 64 F)ev rec r hp addr ret:
YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->
Ybe s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YK2 en fin hp r addr(n2w 1)rv(YCO s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YV4 en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YBZ o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
intros Fit;apply(Yi4L saved s t ev Fr Fit).
intros a A;rewrite(f_equal memory FrT:memory t=memory fin);apply High;lia.
Qed.

Lemma YiCR saved(s o:S)ev rec site args:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi4p s ev ->
YN site(strlit "warm_address")args ->
Yhx(before_mark gc_m2 YgH)s(Yi4K saved o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4r s o ev rec site args M Fe Gap
(ex_intro _ hp(ex_intro _ row(conj Cell(conj Ready(conj Hp Lim)))))Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YVz)s site x)in Route.
assert(E:x=s).
{ destruct(YeD _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeQF _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(YeV s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yz<=w2n rec)by(change(w2n Yz)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCQ saved en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell
(YCO s en hp row eq_refl Ready)Hp Lim Addr(Ypa o s en ev rec eq_refl Ix)Body Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18 en z ex(proj1 M)Body).
Qed.
End QcOA.

Module QcOB.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qke Q8J QcMd QcLP QyR QcLQ QcO3 QcO5 QcLU QcO8 QcO9 QcOA QaJ Qap Qaj QQ Qab Qai QJ Qaa QN QG QtX QcMv.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Lemma YiCS input ctxt s0 k lower(a u e:RunState)ev rec d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->reached YA a(Yff d)e ->
inputs92 d e ev rec ->
(forall en,reached(Yff d)e YbB en ->qroom e ev rec en) ->
forall h w,reached(Yff d)e YcR h ->reached YcR h YhO w ->qroom e ev rec w.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros Seed h w Rh Rw.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rd))as Map.
destruct(Yi8c d e h(proj1 Map)Rh)as(en&At&Path).
destruct(G en At)as(Get&Inc&Others).
pose proof(Yn _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site R))as Me.
refine(YiCO en h w e ev rec Me Fr Gap(Seed en At)Path Rw _ _ _).
- intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
exact(YiCP None input ctxt s0 k lower a u en e ev rec gc_m1 YbB site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiCR None s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiCC None input ctxt s0 k lower a u s e ev rec gc_m2 YgH site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiCG None input ctxt s0 k lower a u s e ev rec gc_m2 YgH site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
- intros site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
+exact(Yi4O None input ctxt s0 k lower a u h e ev rec site args D U P Site
(Yn _ _ _ _ _ _ Rd Rh)Body Low(path_mapped _ _ _ _ Map Rh)Fr Gap Here(proj1(T h Rh))).
+exact(Yi4P None input ctxt s0 k lower a u h e ev rec Ysg YcR site args D U P Site
(Yn _ _ _ _ _ _ Rd Rh)Body Low Fr Gap Here).
Qed.
End QcOB.

Module QcOC.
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
Import QbcV QJj QblB QRD QbcC QbcB Qbc7 QcM0 Qan QZ Qap Qcb QpW QQ Qab Qy3 QN Qad Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb4 x Yc8 Yc7 YG).

Lemma YiCT(x y o:S)ev rec hp stop:
YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->
rjbL o ev rec x/\Yiq x ev ->rjbL o ev rec y/\Yiq y ev.
Proof.
intros Fe Gap H(I&Fits).
split;[exact(Yi6A x y o ev rec hp stop Fe Gap H I)|].
refine(YY3 x y ev Fits _).
intros i[-> | ->];apply(fresh_high _ _ _ _ H);
destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof;
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YiCU(h:S)ev rec second:
mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_prefix second)h(fun x=>rjbL h ev rec x/\Yiq x ev).
Proof.
intros M Layout Fe Gap.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(YiCT x z h ev rec hp(Yab hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc h en second _ M Layout Visit)as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygbp x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
Qed.
End QcOC.

Module QcOD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg Qbc6 QbwB QblB Qbc7 QJs QyK QbEU Qap QpW QcNq Qyx QQ QeF Qab Qao QJ Qbw Qy3 Qaa QN.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x/\Yiq x ev).

Lemma YiCV(h y:state 64 F)early second:
mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YN site f args ->
YcE(creation_cut early second)h Inv site f args) ->
Y3u(creation_cut early second)h Inv ->
Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yj3(pair_store second n)(effect_function(YgbZ second)5)q=true ->
YdW(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YiBf o ev rec Fr Gap h(creation_cut early second) (YgbZ second)
(fun f=>negb second&&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[
intros f B;unfold YgbZ in B;rewrite !orb_true_iff in B;
destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold YfZj in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity
|apply bool_decide_spec in Ex;subst f;left;reflexivity
|now right;right]].
all:try solve[
intros site f args B W Here x p ls rt v z Visit;
refine(Writers site f args _ Here x p ls rt v z Visit);
unfold YgbZ in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;
apply orb_true_iff in B as[R|R];
[unfold YfZj in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W
|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(Ygbb _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(Ygbb _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YhHQ early second)as(key&sh&es&tail&Shape&Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YhHP,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ydk _(YbQ 8)YhHP ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D&_&Bt&_).
pose proof(QcNq.entry_transfer o ev rec)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj1 Ie))as St.
refine(Ygw5 e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(Yn _ _ _ _ _ _ Visit At)). }
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(Yj7 _ e o ev rec stmt(strlit "stack_pop")es Me Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Yvs _ e ev rec Me Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.

End Prefix.
End QcOD.

Module QcOE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbvp QT QcLu Qke QcMT QcM3 QcOC Qkd Qan QaJ Qap Qcb QXU QcOD QpW QQ Qa8 Qab QcNy Qai QJ Qac Qy3 Qaa QN QG QtX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiCW input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall en,reached(Yff d)e YbB en ->Yiq en ev.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
destruct(YXl d e en(proj1 M)At)as(pre&Run&Frame).
assert(Full:rjbL e ev rec pre/\Yiq pre ev).
{ refine(YiCV e ev rec Fr Gap e pre false d M _(YiCU e ev rec d M Scratch Fr Gap) (proj1 Seed)Run).
intros site f args[-> | (-> & ->)]Here.
- intros x p ls rt r z At0(Ix&Fits)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At0)as Mx.
destruct(YgI Yjh _ _ _ _ _ _ _ _ Root At0 Here)as(site' &Root' &Here').
split;[exact(YFm start x z e site' ev rec args p ls rt r C Root' Here' Mx Fr Gap Ix Enter Body Fl)|].
exact(YhGw start x z site' ev rec args p ls rt r C Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits).
- refine(YiC1 input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5g start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target Hit Here Enter). }
change(Yiq(Yl en)ev);rewrite Frame;exact(proj2 Full).
Qed.
End QcOE.

Module QcOF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QhY QblB Qbvo QJs QyK QY QT Qon QcA QZ Qap QbU QqH QpW Qyx QQ QjE Qe8 QeF Qab QDt Qao Qbw Qag Qbz Qkw Qk5 Qy3 QN Qam Qa6 Qkd QRo Qsu Qbq Qx6 Qi7 Qh2 Qo2 QaG QJ QU QkM QWR QG Qac Qfb QaU Qbr QS8 Qd3 Qb3 QgF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

 
Definition launch_cell {F}(o:state 64 F)ev rec base off(x:state 64 F):=
rjbL o ev rec x/\Yj x base off=Yj o base off.
Definition YQD(ev base:word 64)off:=
(base=ev/\off=112) \/w2n(base+n2w off)%w+8<=scratchStart.

Lemma YiCX {F}(x:state 64 F)ev rec base off:
YH ev ->w2n rec+104<=w2n ev ->Yay x ev rec ->
YQD ev base off ->
let a:=(base+n2w off)%w in
YlN ev rec a/\YeC ev rec a/\cellP x ev rec a(memory x a).
Proof.
intros Fe Gap Live[(-> & ->)|Low].
- exact(Y6k x ev rec Fe Gap Live).
- exact(YT9 x ev rec _ Fe Gap Live Low).
Qed.

Lemma YiCY {F} base off(start x z o:state 64 F)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z base off=Yj x base off.
Proof.
intros Cs Root Here Mx Fe Gap Loc((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
destruct Loc as[(-> & ->)|Low];[|exact(Heap _ Low)].
unfold Yj;apply Hz;
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YiCZ {F} base off(x z o:state 64 F)ev rec a e r:
Yvn[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaW r ->Yj z base off=Yj x base off.
Proof.
intros Sq Fe Gap Loc Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
unfold Yj;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run))).
change(scratchStart<=w2n ev)in Pf.
intro Same;apply(f_equal(@w2n 64))in Same.
destruct Loc as[(-> & ->)|Low];rewrite !Off in Same by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.

Theorem YiCa base off(start e o:state 64 HostMemory.HostMemory)f0 ev rec mark bound special q:
Yj3 special(effect_function bound 5)q=true ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
(forall site f args,bound f=true ->Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->
(forall site f args,bound f=true ->Ywq f=false ->YN site f args ->
YcE(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->
(forall p,special p=true ->Ypt p=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->launch_cell o ev rec base off x ->launch_cell o ev rec base off z) ->
YdW(before_mark mark(Yh f0))e(launch_cell o ev rec base off)p) ->
YdW(before_mark mark(Yh f0))e(launch_cell o ev rec base off)q.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Extra.
set(Q:=launch_cell o ev rec base off).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
refine(YAa _ e Q T _(YoW _ _ Q T bound _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct(Ywq f)eqn:BaseCase.
2:{ exact(Other site f args B BaseCase Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Registered;rename BaseCase into B.
pose proof Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiCX x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YB6 _ e ev rec _ _ M Fe Gap Clear site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiCX x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YB6 _ e ev rec _ _ M Fe Gap Clear site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ rewrite<-Slot;unfold Yj;apply Mem;left;change(scratchStart<=w2n ev)in Pf.
destruct Loc as[(-> & ->)|Low];[rewrite Yq by lia;lia|lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Registered Wr Ne Here x p ls rt r0 z At Full Enter Body Fl)].
destruct(YgI mark _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
split.
2:{ exact(eq_trans(YiCY base off start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Loc Ix Enter Body Fl)Slot). }
exact(YFm start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros part CheckPart;destruct(Ypt part)eqn:Sp;[|exact(Extra part CheckPart Sp T)].
intros x r0 z At(Ix&Slot)Body Fl;destruct part;try discriminate Sp.
split;[|exact(eq_trans(YiCZ base off x z o ev rec _ _ r0 Sp Fe Gap Loc Ix Body Fl)Slot)].
exact(Yfys x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Theorem YiCb base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r mark bound:
Yj3 Ypt(effect_function bound 5)(before_mark mark(Yh f0))=true ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
(forall site f args,bound f=true ->Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->
(forall site f args,bound f=true ->Ywq f=false ->YN site f args ->
YcE(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(before_mark mark(Yh f0),e)=(r,y) ->YaW r ->
launch_cell o ev rec base off y.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Ie Run Flow.
refine(YiCa base off start e o f0 ev rec mark bound Ypt _ Check Cs Root M Fe Gap Loc Writers Other _
e r y(reached_root _ _)Ie Run Flow).
intros part On Off;congruence.
Qed.

Theorem YiCc base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(YdK(Yh f0),e)=(r,y) ->YaW r ->
launch_cell o ev rec base off y.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yj3 Ypt(effect_function Ywq 5)(YdK(Yh f0))=true)
by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YiCb base off start e y o f0 ev rec r Yg6 Ywq Check Cs Root M Fe Gap Loc(fun site f args _=>Writers site f args)_ Ie Run Flow).
intros site f args Yes No;rewrite Yes in No;discriminate No.
Qed.
End QcOF.

Module QcOG.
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
Import HostMemory.
Import Arith.Wf_nat.
Import Qbg QbcV Qbc6 QJj QRD QbcC QbcB Qbc7 QyK QY QT QcM0 QbEU Qan QZ Qap Qcb QXU Qbq QRo QpW Qyx QQ QeF Qab Qao QJ Qbw QcOF QN QG Qad Qae QS8 QaI Qax QcG QcY Qdx QcU Qeq.
Open Scope N_scope.

Definition YiCd(p:prog 64):bool:=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_contract_address") ||bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.
Lemma YiCe:
forallb(YaG YiCd QcG.writer_family)(functions guestAst)=true/\
forall second,YCI(creation_prefix second)=true.
Proof. split;[vm_compute;reflexivity|intros[];vm_compute;reflexivity]. Qed.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb4 x Yc8 Yc7 YG).


Lemma YiCf(h en:S)second msg f args size b(hp:word 64):
mapped h ->Yhyu h msg ->output_callee f size b ->
reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->
Yo en(Yab hp size) ->w2n hp<=w2n Yz ->
w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:YjA(Yks(w2n msg+176))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiCd(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(Yo9 YiCd _ h en _ _(proj1 YiCe)
(proj1 M)(proj2 YiCe second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yo in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yz)with 2952790016 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
unfold Yab in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;
change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
End QcOG.

Module QcOH.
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
Import HostMemory.
Import Arith.Wf_nat.
Import Qbg QbcV Qbc6 QJj QRD QbcC QbcB Qbc7 QyK QY QT QcM0 QbEU Qan QZ Qap Qcb QXU Qbq QRo QpW Qyx QQ QeF Qab Qao QJ Qbw QcOF QN QG Qad Qae QcOG QS8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb4 x Yc8 Yc7 YG).


Definition YiCg(h:S)ev base off:=
(base=ev/\off=112) \/ (Yhyu h base/\off=32).

Lemma YiCh(h:S)ev rec second base off:
YiCg h ev base off ->
mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_prefix second)h(launch_cell h ev rec base off).
Proof.
intros Loc M Layout Fe Gap.
apply Ygbo;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yab hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yo in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygcc h en second _ M Layout Visit)as ScratchE.
destruct(Ygbr en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yab hp size)).
{ refine(Ygbp x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygbq e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(Yi68 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run).
- exact(Yi69 e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi6A x z h ev rec hp(Yab hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yj.
destruct Loc as[(-> & ->)|(Root& ->)].
- apply(fresh_high _ _ _ _ Post).
destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yo in P;rewrite Hp in P;injection P as ->.
destruct(YiCf h en second base f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi).
exact(fresh_low _ _ _ _ Post _ Lo Hi).
Qed.

Lemma YiCi(h:S)ev rec second:
mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->
Y3u(creation_prefix second)h(Yi3N h ev rec).
Proof. exact(YiCh h ev rec second ev 112(or_introl(conj eq_refl eq_refl))). Qed.

Lemma YiCj base off(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:
YQD ev base off ->panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,second=false/\f=strlit "get_account" ->YN site f args ->
YcE(creation_prefix second)e(launch_cell o ev rec base off)site f args) ->
Y3u(creation_prefix second)e(launch_cell o ev rec base off) ->
launch_cell o ev rec base off e ->evaluate(creation_prefix second,e)=(r,y) ->YaW r ->
launch_cell o ev rec base off y.
Proof.
intros Loc Cs Root M Fe Gap Writers Pair Ie Run Flow.
assert(Scan:forall n q,Yj3(pair_store second n)(effect_function(YgbZ second)5)q=true ->
YdW(creation_prefix second)e(launch_cell o ev rec base off)q).
{ intros n;induction n using lt_wf_ind;intros q Check.
refine(YiCa base off start e o _ ev rec Yjh _ _ _ Check Cs Root M Fe Gap Loc _ _ _).
3:{ intros part Sp Off Same.
destruct(Ygbb _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill Same(H fuel ltac:(lia)tail Next)). }
all:intros site f args B;unfold YgbZ in B.
- intros W Ne Here;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
+unfold YfZj in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;contradiction|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
- intros No Here;rewrite No in B;cbn[andb]in B;rewrite orb_false_l in B.
apply orb_true_iff in B as[R|R].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YfZj in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity. }
refine(reader_invocation _ e(launch_cell o ev rec base off)f Ar _ M site args Here).
intros x z E _ _(Live&Slot);split;[exact(rjbL_data o x z ev rec E Live)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;subst f;discriminate No|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
}
exact(Scan 2%nat _(Ygba second)e r y(reached_root _ _)Ie Run Flow).
Qed.

Lemma YiCk(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:
panSem.code start=Yi ->
reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,second=false/\f=strlit "get_account" ->YN site f args ->
YcE(creation_prefix second)e(Yi3N o ev rec)site f args) ->
Y3u(creation_prefix second)e(Yi3N o ev rec) ->
Yi3N o ev rec e ->evaluate(creation_prefix second,e)=(r,y) ->YaW r ->
Yi3N o ev rec y.
Proof. exact(YiCj ev 112 start e y o second ev rec r(or_introl(conj eq_refl eq_refl))). Qed.
End QcOH.

Module QcOI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj QT QcLu QcM3 Qan QaJ Qap Qcb QXU Qbq QRo QQ Qa8 QcNy Qai QJ QcNv QcOH Qaa QN QG QtX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiCl input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
Yi3N e ev rec pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
refine(YiCk start e pre e d ev rec r C Root M Fr Gap _
(YiCi e ev rec d M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here.
refine(YiBr _ e e ev rec site _ args Fr _).
refine(YiC0 input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5g start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target Hit Here Enter).
Qed.
End QcOI.

Module QcOJ.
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
Import asm.
Import QaB QFZ QY QT QqM Qx7 Qj8 Qb3 QcA Qap QaK Qak QaF Q0y QbDI QaU QpW QQ Qrj Qab Qbn QcOF QZ QWR Qa62 QbDF QN QkM Qkl QbDM Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YiCm ev base off i:
YH ev ->YQD ev base off ->i<=232 ->i<>112 ->
(base+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(Floor&Roof&_) [(-> & ->)|Low]I Ne E.
- apply Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia.
- change(scratchStart<=w2n ev)in Floor;change scratchEnd with 2965299200 in Roof.
rewrite E,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YiCn {F} base off(s t:state 64 F)ev:
mapped s ->YH ev ->YQD ev base off ->YF s ev ->
evaluate(Ypu,s)=(None,t) ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Ev Run.
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
unfold Yj;apply Other;apply(YiCm ev base off _ Fr Loc);lia.
Qed.

Lemma YiCo {F} base off(s t:state 64 F)ev rec r:
mapped s ->YH ev ->YQD ev base off ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YPE,s)=(r,t) ->Yaf r ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Gap Stack Run Flow.
assert(Is:Ydw s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
assert(Parts:exists u v w,evaluate(Yux 64 "gas",s)=(None,u) /\
evaluate(Yux 72 "reservoir",u)=(None,v) /\evaluate(Ypu,v)=(None,w) /\
evaluate(YIG,w)=(r,t)).
{ destruct r as[[| | | |rv|tag rv|evt]|];try contradiction Flow.
- destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD Ypu _ _ _ _ eq_refl End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YFx(Yux 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))). }
destruct Parts as(u&v&w&A&B&Cond&Push).
pose proof(Yfym s u s ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfym u v s ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyn v w s ev rec Mv Fr Gap Iv Cond)as Iw.
destruct(YiCX w ev rec base off Fr Gap(proj1 Iw)Loc)as(Cls&_&Words&Apart&_).
assert(Ptr:Yj t base off=Yj w base off)by
exact(YfAn _ w t ev rec 2 _ _ reject_push_effect(YQ _ _ _ _ Cond Mv)Fr Gap Words Apart Cls Push ltac:(destruct r;exact Flow||contradiction)).
rewrite Ptr.
rewrite(YiCn base off v w ev Mv Fr Loc(proj1(proj1(proj1 Iv)))Cond).
destruct(Yaob _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yaob _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybj _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yj;rewrite Other,Keep by(apply(YiCm ev base off _ Fr Loc);lia);reflexivity.
Qed.

Theorem YiCp {F} base off(s t:state 64 F)ev rec flag:
mapped s ->YH ev ->YQD ev base off ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfSa s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).

pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Ydw s u ev rec).
{ apply(Yfyl s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
pose proof(YiCo base off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch Logic.I)as K.
unfold Yj in*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),K.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiCm ev base off _ Fr Loc);lia.
Qed.
End QcOJ.

Module QcOK.
Import QcOF QcOJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw QyK QY QT Qog QU QZ Qap QaG QbU QT3 QJd QD5 Qbq QbNF Qkb Qsu QQ QqE QeF Qab QJ Qag QWR Qkw QN QkM Qam Qay Qao Qyx Qbg Qeo Qe2 QpP QhT Qa2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YiCq {F} base off(x z o:state 64 F)ev rec r:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaW r ->
Yj z base off=Yj x base off.
Proof.
intros Mx Fe Gap Loc((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDu F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbC _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y6L entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
unfold Yj;apply Keep;intros i In.
apply(YiCm ev base off i Fe Loc);cbn in In;intuition lia.
Qed.

Definition YKc(p:prog 64):bool:=YfZK p||match p with panLang.Store a e=>Yvn[64;72;184]a e|_=>false end.

Definition YZG {F} base off(s o:state 64 F)ev rec(x:state 64 F):=
qbb o ev rec x/\Yj x base off=Yj s base off.

Lemma YiCr {F} base off(s t o:state 64 F)ev rec stmt r bound:
Yj3 YKc bound stmt=true ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->qbb o ev rec s ->
(forall site f args,bound f=true ->YfZc f=false ->YN site f args ->
Yhx stmt s(YZG base off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->YaW r ->YZG base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x/\Yj x base off=Yj s base off).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _(H&Slot);split;[exact(Ypa o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yy z=Yy x ->Q x ->Q z)
by(intros x z E(H&Slot);split;[exact(Ypa o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YEy bound f=true ->YN site f args ->
Yhx stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytg;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(YfZc f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix&Slot)Enter Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
unfold YfZc in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+split;[exact(YVm _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
destruct(YiCX x ev rec base off Fe Gap(proj1(proj1 Ix))Loc)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(YB6 _ s ev rec _ _ M Fe Gap Cls site f args Stack Here x p ls rt r0 z At Cell Enter Body Fl)))Slot).
+apply bool_decide_spec in Credit;subst f.
split;[exact(Yfz8 _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YfZT Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YGl(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(YiCm ev base off i Fe Loc);cbn in I;intuition lia.
}
refine(YevO stmt s Q Same(fun p=>YKc p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(Ydk _(YbQ 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YKc in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfZL in Rc;subst q.
exact(conj(YfzN x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YiCq base off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+destruct q;try discriminate Sp.
split;[exact(YfzO x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite<-Slot;unfold Yj.

pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_=>
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Body)));apply(YiCm ev base off i Fe Loc);cbn in In;intuition lia.
Qed.

Lemma YiCs {F} base off(s t o:state 64 F)ev rec stmt r:
(stmt=YyZ \/stmt=YBw) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->qbb o ev rec s ->
evaluate(stmt,s)=(r,t) ->YaW r ->Yj t base off=Yj s base off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yj3 YKc YfZc stmt=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(YiCr base off s t o ev rec stmt r YfZc Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.

Definition YiCt {F}(s o:state 64 F)ev rec:=YZG ev 112 s o ev rec.
End QcOK.

Module QcOL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg QyK QY Qke QZ Qap Qbr QT3 QJd Qbq Qkb Qsu Qyx QQ QeF Qab Q3O Qao Qbw QcOK QN Qam QhT Q8J Qa2 QcOF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Lemma YiCu:
Yj3 YKc(YFe YYI)(before_mark gc_m1 YbB)=true/\
Yj3 YKc(YFe(fun _=>false))YfZo=true/\
Yj3 YKc(YFe YNh)(before_mark gc_m2 YgH)=true/\
Yj3 YKc(YFe YO4)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YiCv {F} base off(s t o:state 64 F)ev rec stmt r writers:
Yj3 YKc(YFe writers)stmt=true ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->qbb o ev rec s ->
(forall site f args,writers f=true ->YN site f args ->
Yhx stmt s(YZG base off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->YaW r ->YZG base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Writers Run Flow.
refine(YiCr base off s t o ev rec stmt r(YFe writers)Check M Fe Gap Loc Init _ Run Flow).
intros site f args B Ex Here.
unfold YfZc in Ex;apply orb_false_iff in Ex as[Stack Credit].
unfold YFe in B;rewrite Stack,Credit in B;rewrite !orb_true_iff in B.
destruct B as[[[[Bad|Lt]|Cg]|Bad]|Wr];try discriminate Bad.
- apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytg;refine(reader_invocation stmt s(YZG base off s o ev rec)_ Ar _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(Ypa o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- apply bool_decide_spec in Cg;subst f.
apply Ytg;intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(YfzM _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YGl(set_locals ls(dec_clock x))z ev _ YbNy r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Loc as[(-> & ->)|Low].
+apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+assert(H:w2n ev<=w2n(ev+n2w i)%w)by(destruct I as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
apply(f_equal w2n)in E;lia.
- exact(Writers site f args Wr Here).
Qed.
End QcOL.

Module QcOM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qch QjP QyK QY Qke Qkd Qap Qbr QaU QCd Qbq Qkb Qsu QaN QQ QeF Qab Qao QJ Qbw Qac QcOL QcOK Qaa QN QRT QhT Q8J QcOF.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Section Creation.
Context {F:Type} (base:word 64) (off:N)(en o:state 64 F)(ev rec:word 64).
Local Abbreviation Inv:=(YZG base off en o ev rec).
Definition YiCw p(s:state 64 F) (writers:mlstring->bool):=
forall site f args,writers f=true ->YN site f args ->
Yhx p s(YZG base off s o ev rec)site f args.

Definition YiCx:=
YiCw(before_mark gc_m1 YbB)en YYI/\
(forall s,reached YbB en gc_col s ->YiCw gc_col s YO4) /\
(forall s,reached YbB en YgH s ->YiCw(before_mark gc_m2 YgH)s YNh).

Hypotheses(M:mapped en)(Fe:YH ev)(Gap:w2n rec+104<=w2n ev)(Loc:YQD ev base off).

Lemma YiCy s t p r writers:
Yj3 YKc(YFe writers)p=true ->
mapped s ->YiCw p s writers ->
Inv s ->evaluate(p,s)=(r,t) ->YaW r ->Inv t.
Proof.
intros Check Ms Sites(Bank&Slot)Run Flow.
destruct(YiCv base off s t o ev rec p r writers Check Ms Fe Gap Loc Bank Sites Run Flow)as(Q&E).
exact(conj Q(eq_trans E Slot)).
Qed.

Lemma YiCz p mark c a b(s t:state 64 F)r first arm:
prefix_target mark[]p=Some(Seq(If c a panLang.Skip)b) ->
Yj3 YKc(YFe first)(before_mark mark p)=true ->
Yj3 YKc(YFe arm)a=true ->
YiCw(before_mark mark p)s first ->(forall u,reached YbB en a u ->YiCw a u arm) ->
reached YbB en p s ->Inv s ->evaluate(p,s)=(r,t) ->Yaf r ->
Inv t \/exists m last,reached YbB en b m/\Inv m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros Cut K L Start ArmSites Root Is Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c a panLang.Skip)b)u p s/\
reached YbB en(Seq(If c a panLang.Skip)b)u/\evaluate(Seq(If c a panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDo _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaW v ->Inv y).
{ intros y v E G;exact(YiCy s y _ v first K Ms Start Is E G). }
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
assert(Iu:Inv u).
{ split;[exact(Ypa o pre u ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c a panLang.Skip,u)=(v,m) ->YaW v ->Inv m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiCy u m _ v arm L(path_mapped _ _ _ _ M Site) (ArmSites u SiteB)Iu E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;destruct(Arm last r Test Go)as(Bank&E).
split;[exact(YgV o last t ev rec Exit Bank)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact E.
Qed.

Theorem YiD0 t r:
YiCx ->qbb o ev rec en ->evaluate(YbB,en)=(r,t) ->Yaf r ->
Inv t \/exists m last,reached YbB en YcR m/\Inv m/\
evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros(Get&Inc&Reads)Seed Run Flow.
destruct YiCu as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct(YiCz _ _ _ _ _ en t r _(fun _=>false)C1 K1 K2 Get(fun x _ site f args N=>False_rect _(Bool.diff_false_true N)) (reached_root _ _)(conj Seed eq_refl)Run Flow)
as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct(YiCz _ _ _ _ _ m last r _ _ C2 K3 K4(Reads m Visit)Inc Visit Im Rest Flow)
as[(B&Slot)|(u&z&Hit&Iu&Body&Final)].
- left;split;[exact(YgV o last t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact Slot.
- right;exists u,z;exact(conj Hit(conj Iu(conj Body(eq_trans Exit Final)))).
Qed.
End Creation.

Definition YiD1 {F}(en o:state 64 F)ev rec M Fe Gap:=
YiD0 ev 112 en o ev rec M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcOM.

Module QcON.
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
Import QT Qke Q8J QcLL QEF QcLM QcO3 QcO5 QcLU QcO9 QcOA QaJ Qap QaU Qkb Qsu Qsz QQ QbT Qe8 Qab Qai Qao QJ Qac QcOM QcOK QhT Qaa QN Qa2 QG QcMv Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiD2 input ctxt s0 k lower(a u h o:S)ev rec body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->
YSV(body)h(strlit "increment_nonce")Yi42 ->
Yhx(body)h(YiCt h o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Slot)Enter Body Fl.
split;[exact(Yi44 input ctxt s0 k lower a u h o ev rec body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yac _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd At)(YNe x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4N(Some h)input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(Ypa o x _ ev rec eq_refl Ix)Slot).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Theorem YiD3 input ctxt s0 k lower(a u en o t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->Yi90 ev en ->
qbb o ev rec en ->evaluate(YbB,en)=(r,t) ->Yaf r ->
YiCt en o ev rec t \/exists m last,reached YbB en YcR m/\YiCt en o ev rec m/\
evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R Body Low Me Fr Gap(Get&Inc&Others)Init Run Flow.
refine(YiD1 en o ev rec Me Fr Gap t r _ Init Run Flow).
split;[|split].
- intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
exact(YiCP(Some en)input ctxt s0 k lower a u en o ev rec gc_m1 YbB site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YO4 in Name;apply bool_decide_spec in Name;subst f.
exact(YiD2 input ctxt s0 k lower a u s o ev rec gc_col site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiCR(Some s)s o ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiCC(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 YgH site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiCG(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 YgH site args
D U P Site(Yn _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcON.

Module QcOO.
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
Import Qch QjP Qka QyK QY Qke Q8J QcLL QcLM QyR QcLQ QcLU QaJ Qap Qbr QaU QCd Qbq Qkb Qsu QaN QQ Qab Qai QJ Qac QcOL QcON QcOK Qaa QN QG QRT QcMv QcOF QcOM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark Ysg YcR).

Lemma YiD4:
Yj3 YKc(YFe YSu)prefix=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YiD5(w last:S)ret:
evaluate(YhO,w)<>(Some(panSem.Return ret),last).
Proof.
unfold YhO;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock w=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]z];[destruct res|];try discriminate.
destruct(negb _);discriminate.
Qed.

Definition YiD6 base off(en o t:S)ev rec r:=
exists h z w last v,reached YbB en YcR h/\qbb o ev rec h/\Yl t=Yl z/\
evaluate(YcR,h)=(r,z) /\reached YcR h YhO w/\YZG base off en o ev rec w/\
evaluate(YhO,w)=(v,last) /\Yl t=Yl last/\
((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).

Definition YiD7(en o t:S)ev rec r:=YiD6 ev 112 en o t ev rec r.

Theorem creation_launch_cell base off(en o t:S)ev rec r:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
(YZG base off en o ev rec t \/exists h z,reached YbB en YcR h/\YZG base off en o ev rec h/\
evaluate(YcR,h)=(r,z) /\Yl t=Yl z) ->
(forall h,reached YbB en YcR h ->YiCw base off o ev rec prefix h YSu) ->
Yaf r ->
YZG base off en o ev rec t \/YiD6 base off en o t ev rec r.
Proof.
intros Me Fr Gap Loc Step0 Sites Flow.
destruct Step0 as[Done|(h&z&At& (Bank&Slot) &Rest&Exit)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaW v ->YZG base off en o ev rec pre).
{ intros pre v Prefix Good.
assert(Step:YZG base off h o ev rec pre).
{ refine(YiCv base off h pre o ev rec _ v YSu YiD4 Mh Fr Gap Loc Bank(Sites h At)Prefix Good). }
exact(conj(proj1 Step)(eq_trans(proj2 Step)Slot)). }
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
destruct(Check z r Early Go)as(B&E);split;[exact(YgV o z t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory z);exact E. }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Check pre None Exec Logic.I)as(Ipre&Saved).
assert(Iw:YZG base off en o ev rec w).
{ split;[exact(Ypa o pre w ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory w);exact Saved. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;unfold YiD6;exists h,z,w.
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

Theorem YiD8 input ctxt s0 k lower(a u en o t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->Yi90 ev en ->
(forall h,reached YbB en YcR h ->YSV prefix h(strlit "increment_nonce")Yi42) ->
qbb o ev rec en ->evaluate(YbB,en)=(r,t) ->Yaf r ->
YiCt en o ev rec t \/YiD7 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Sources Tail Init Run Flow.
refine(creation_launch_cell ev 112 en o t ev rec r Me Fr Gap(or_introl(conj eq_refl eq_refl))
(YiD3 input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low Me Fr Gap Sources Init Run Flow)_ Flow).
intros h At.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(path_mapped _ _ _ _ Me At)as Mh.
intros site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4O(Some h)input ctxt s0 k lower a u h o ev rec site args D U P Site Rh Body Low Mh Fr Gap Here(Tail h At)).
- exact(Yi4P(Some h)input ctxt s0 k lower a u h o ev rec Ysg YcR site args D U P Site Rh Body Low Fr Gap Here).
Qed.
End QcOO.

Module QwE.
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
Import QJj QY Qke QcMT QcLW QyR QcLQ QaJ Qap QaU Qbq Qsu QRo QQ Qab Qai QJ Qac QcOO QcOK Qaa QN QG QtX QcMv Qkb.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YIo(d:bool)(e:S)ev rec:=
inputs92 d e ev rec/\
(forall h,reached(Yff d)e YcR h ->
forall w last ex,tail_active h ->reached YcR h YhO w ->
evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4T w) /\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
Yi3N e ev rec pre).

Definition YiD9 d(e t:S)ev rec r:=
r=Some(panSem.Return(ValWord(n2w 1))) /\
exists h z w last,reached(Yff d)e YcR h/\qbb e ev rec h/\Yl t=Yl z/\
evaluate(YcR,h)=(r,z) /\reached YcR h YhO w/\YiCt e e ev rec w/\
evaluate(YhO,w)=(None,last) /\Yl t=Yl last.

Theorem YiDA input ctxt s0 k lower(a u e en t:S)d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->reached(Yff d)e YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->YIo d e ev rec ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
YiCt e e ev rec t \/YiD9 d e t ev rec r.
Proof.
intros D start U P Site Handler At Body Low Me Fr Gap((G&Tail) &Seeds&Setup)Run Flow.
destruct(YXl d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
pose proof(YgV e pre en ev rec Eq(conj Banks Buffer))as Init.
assert(Slot:Yj en ev 112=Yj e ev 112).
{ unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact Entry. }
pose proof(Yn _ _ _ _ _ _ Handler At)as R.
destruct(YiD8 input ctxt s0 k lower a u en e t ev rec r D U P Site R Body Low
(path_mapped _ _ _ _ Me At)Fr Gap(G en At)
(fun h V=>proj1(Tail h(Yn _ _ _ _ _ _ At V)))Init Run Flow)
as[(Bt&End)|(h&z&w&last&v&V&Hbank&Zframe&Rest&Call& (Bw&Ptr) &Test&Exit&Cases)].
{ left;exact(conj Bt(eq_trans End Slot)). }
pose proof(Yn _ _ _ _ _ _ At V)as Rh.
destruct Cases as[(-> &Ret)|(-> &ex& ->)].
- right;split;[exact Ret|];exists h,z,w,last.
exact(conj Rh(conj Hbank(conj Zframe(conj Rest(conj Call(conj(conj Bw(eq_trans Ptr Slot))(conj Test Exit))))))).
- destruct(Yi4X input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ Rh Call))
Body Low Fr Gap(Seeds h Rh w last ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Hbank))))Call Test)Bw Test)as(B&Keep).
left;split;[exact(YgV e last t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact(eq_trans Keep(eq_trans Ptr Slot)).
Qed.
End QwE.

Module QcOP.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QcLW QcLQ.
Import Qid QbRQ QeC Qjj BBCall QfA BBCopy Qqk QkN Qef QcLX Qb5 Qdg QvQ QY Qke QcLr QcMb QcLv QcMd QcMl QcMi QcMm QcMo QcMq QcMa QcLh QcMY QcLg QjC Qau Qb3 Qan QaJ Qc4 QaX Qbe Qap Qb4 Qak Qaj QaM QcO QwN QgL QcDy Q0n QbEJ QbEK Qcb QeA Quo QpW QbB Qcn Qa4 QQ QaL Qjo QjS Qab Qai QaE QjJ Qer Qew QdK QJ Qag QwL Qis Qcy Qaa QN QZr QwO QcFy Qxl QAu QG Qat Qwo Qnh QlU QCV Qvh Qvc QtU QtX QcMv QcMx QcMy QbRR.
Import QT Qbr Qf5 QcMz QcLL QcLM QyR Qac Qkb Qav QbRG QbRM QtI QvM Qk0 QcNH Qs2 QbY QbP QcO2 QbM QcN1 QBY QcOB QcOE QcMT QcLP Qy3 Qsu QcNS.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import QC7 QcNR QcOI QwE QY.
Definition YiDB(watch:option(word 64))(a w:RunState):=
forall anchor,watch=Some anchor ->Yvu w anchor/\Yj w anchor 32=Yj a anchor 32.

Definition YiDC(track:bool) (watch:option(word 64)) (a u:RunState)ev rec:=
exists w mid,YiDB watch a w/\(track=true ->Yj w ev 112=Yj a ev 112) /\reached YA a YhO w/\qbb a ev rec w/\Yiq w ev/\
Yi9K w/\(forall anchor,YiAc a u anchor ->Yvu w anchor) /\
(exists b,reached YA a(nonce_tail false)b/\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr")) /\
evaluate(YhO,w)=(None,mid) /\Yl u=Yl mid.

Definition YiDD:=YiDC false None.

Definition YiDE(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,YgBO a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,YgBf a z/\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,YgBj a z/\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,Y5u a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
Y8(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,YaK x ev rec tail ->Yay a ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad a ev ->
forall z,YiA8 a z ev rec(w2n op) ->u=set_locals(locals a)z ->
YiDD a u ev rec ->YUk start a a u ev rec tail lower/\YiAe a u.


Theorem YiDF input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YAv start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->Y8 a ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached YA a(Yff d)e ->
reached QG.entry_call start(Yff d)e ->
Yl e=Yl a ->(pair_ready d e ev rec/\
forall h,reached(Yff d)e YcR h ->
YSV(before_mark Ysg YcR)h(strlit "increment_nonce")Yi42/\
(forall w,reached YcR h YhO w ->Yiq w ev)) /\
YIo d e ev rec/\
(forall h,reached(Yff d)e YcR h ->tail_active h ->
forall w last v,reached YcR h YhO w ->evaluate(YcR,h)=(Some(panSem.Return v),last) ->Yi9L h w).
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(YiA6 input ctxt s0 k lower D M U P AWH Src)as H100.
pose proof(YiA5 start lower M H100)as H99.
pose proof(YiA3 input ctxt s0 k lower D M U P H99)as H98.
pose proof(YiA1 start lower M H98)as GS.
pose proof(path_mapped _ _ _ _ M Site)as Ma.

assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi92 a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
destruct(H100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(b1&p1&rows1&n1&bo1&arr1&tx1&log1&builder1&msg1&fence1&first1&_&_&_&Both).
intros d e Op Handler Root Ea.
assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi8P input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(Yff d)e YbB en ->reached YbB en YgH w ->
Yi4p w ev/\Yi4s w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0&Warm&Transport&ca&Arg&Owned).
destruct(Yi8M input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y4k a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(Yff d)e YbB en ->reached YbB en branch t ->
(branch=gc_col \/branch=YcR) ->Yi8i t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi8q input ctxt s0 k lower a u en t branch D U P Site
(Yn _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi8r w s ev(path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(Yn _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi4x w ev Mw Seed)|]].
exact(Yi5U input ctxt s0 k lower a u w ev D U P Site
(Yn _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi8c d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h YcR AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4Y input ctxt s0 k lower a u w last e ev rec ex
D U P Site(Yn _ _ _ _ _ _ Handler(Yn _ _ _ _ _ _ AtH R))
Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
split.
2:{ split;[|exact(proj2(Both d e Op Handler Ea))].
split;[exact Inputs|split].
- intros h AtH;exact(proj2(T h AtH)).
- exact(YiCl input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
split.
- split;[exact Prefix|exact(Yi91 input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs)].
- intros h AtH;split;[exact(proj1(proj2 Inputs h AtH))|].
intros w Sc.
refine(proj2(YiCS input ctxt s0 k lower a u e ev rec d
D U P Site Body Low Fr Gap Handler Inputs _ h w AtH Sc)).
intros en R.
destruct(YXl d e en(proj1 Me)R)as(pre&RunP&Eq).
pose proof(Prefix e None pre(reached_root _ _)I RunP Logic.I)as Ip.
split.
+exact(YgV e pre en ev rec Eq(conj(proj1 Ip)(proj1(proj2 Ip)))).
+exact(YiCW input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))en R).
Qed.

Theorem YiDG input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YAv start lower ->
YiDE start lower ->YiC8 start lower.
Proof.
intros D start U P AWH Src Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eop:w2n op=240 \/w2n op=245)by(cbn[List.In]in I;intuition congruence).
clear I;assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[K V];exact(Skip(conj(or_intror K)V))).
pose proof(YiDF input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb)as Ready.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Start:forall d,w2n op=(if d:bool then 245 else 240) ->
forall z,YiA8 a z ev rec(if d then 245 else 240) ->u=set_locals(locals a)z ->
YiDD a u ev rec).
{ intros d Op z(e&value&t&h&last&Handler&Ea&Hrun&Ez&AtH&Ih&Rlast&Et)Exit.
assert(Decl:Yh(Yaz(if d then 245 else 240))=Yff d)by(destruct d;reflexivity).
rewrite Decl in Handler,AtH.
pose proof(Yn _ _ _ _ _ _ Handler AtH)as Reach.
pose proof(proj2(proj1(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea))h AtH)as(SeedN&Fits).
destruct(Yi94 input ctxt s0 k lower a u h last a ev rec _ D U P Site Reach Body Low Fr Gap SeedN Ih Rlast)as(w&mid&Sc&Iw&Call&Last).
pose proof(proj2(proj2(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea))h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiAc a u anchor ->Yvu w anchor).
{ intros anchor Seed.
assert(Final:Yl u=Yl last)by(rewrite Exit;change(Yl z=Yl last);now rewrite Ez).
pose proof(Seed d e h ev rec w last Handler Ea AtH Ih Sc Rlast Final)as Contract.
exact(YiAb anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Bad;discriminate Bad|];refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj Iw(conj(Fits w Sc)(conj Index(conj Row(conj _(conj Call _))))))).
{ exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
rewrite Exit;change(Yl z=Yl mid);now rewrite Ez,Et. }
destruct Eop as[E|E].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiA9 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start false E z Hit Exit))].
- assert(Fa:eval a Yaq=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiAA start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start true E z Hit Exit))].
Qed.
End QcOP.

Module QcOQ.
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
Import QZ1 Qpm QY QU QVy QaJ Qap QDW QaU QQ1 Qbq Qsu QpW QQ Qbm Qab Qai QJ Qac QwE QcOK QWR QN QG QkM QtX.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YiDH input ctxt s0 k lower(a u e t:S)d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->YIo d e ev rec ->
evaluate(Yff d,e)=(r,t) ->Yaf r ->
YiCt e e ev rec t \/
((exists v,r=Some(panSem.Return v)) /\YiD9 d e t ev rec(Some(panSem.Return(ValWord(n2w 1))))).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YQb e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as((B&Pl&_) &Ptr);exact(conj(conj B Pl)Ptr). }
set(en:=set_locals ls(dec_clock caller))in*.
pose proof(fun result=>YiDA input ctxt s0 k lower a u e en mid d ev rec result D U P Site Handler At Body Low Me Fe Gap Ctx)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(B&Ptr)|(Bad&_)];[|discriminate Bad].
left;split;[exact(YgV e mid t ev rec Back B)|].
unfold Yj;rewrite(f_equal memory Back:memory t=memory mid);exact Ptr.
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QVy.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(Eq&h&z&v&last&Visit&Hbank&Zframe&Rest&Reach&W&Test&Exit)].
+left;pose proof(YgV e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YQ _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
split.
*apply(YgV e w t ev rec Back).
split;[exact(YMp post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)|].
exact(proj2(Ysl _ post w ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)Tail Go)).
*destruct(Y6k post ev rec Fe Gap(proj1 Bp))as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(YfAn _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact Ptr.
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y1Z post w _ Hs Tail)as(ret& ->).
right;split;[exists ret;reflexivity|].
split;[reflexivity|];exists h,z,v,last.
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QDW.started_skip post w ret Hs Tail);exact F. }
exact(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj W(conj Test(eq_trans Final Exit)))))))).
Qed.
End QcOQ.

Module QcOR.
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
Import QY QT QU QbEV QeZ Qb3 QaJ Qap Qf5 Qaj QQ Qbm Qab Qai QaE QJ Qac Qag QcOQ QwE QWR Qiu QN QG Qat Qgy QtX.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiDI input ctxt s0 k lower(a u:S)op ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->
(forall(d:bool)h,op=(if d then 245 else 240) ->reached YA a(Yff d)h ->
Yl h=Yl a ->YIo d h ev rec/\
(YiD9 d h u ev rec(Some(panSem.Return(ValWord(n2w 1)))) ->Yj u ev 112=Yj h ev 112)) ->
Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Yff d)by(rewrite Kind;destruct d;reflexivity).
pose proof(YiO YA a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 a(n2w op))=Yi)by exact(proj1 M).
destruct(Y6k a ev rec Fe Gap Sx)as(_&Hand&_).
destruct(YaN YI YA a)as(kk&W).
destruct(Yhj a u(n2w op)kk(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfZr _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(Ctx&Normal).
assert(Back:Yl(set_locals(locals a)z)=Yl t')by exact HEnd.
assert(Slot:Yj h ev 112=Yj a ev 112)by(unfold Yj;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
destruct(YiDH input ctxt s0 k lower a _ h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH)Fe Gap Ctx HRun Logic.I)as[(_&Eq)|(_&Live)].
+unfold Yj;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t');exact Eq.
+apply Normal.
destruct Live as(Ret&b&y&w&last&At&Bh&Ez&Hit&Bw&Start&Test&End).
split;[exact Ret|];exists b,y,w,last.
exact(conj At(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(YfZs _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiDH input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)
as[(((St&_) &_) &Keep)|((v&Bad) &_)];[|discriminate Bad].
assert(Slot:Yj z ev 112=Yj a ev 112).
{ unfold Yj in Keep|-*;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),Keep,(f_equal(@memory 64 _)En:memory h=memory a);reflexivity. }
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yer t' z ev rec MGz St)as Sz.
pose proof(YQ _(Ya0 a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOR.

Module QcOS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbeT QkY QT QU Qak QFn QAe QJ Qac Qag QN QaZ QM6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiDJ(s t:S)ret parent prev msg:
YWH s parent prev msg(n2w 2) ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists en last z,reached(Yh guestFn_start_child)s YfE en/\
YWH en parent prev msg(n2w 2) /\evaluate(YfE,en)=(Some(panSem.Return ret),last) /\
Yl t=Yl last/\
reached(Yh guestFn_start_child)s Yge(Yju s) /\
evaluate(Yge,Yju s)=(None,z) /\en=z/\Y6Q s en.
Proof.
intros Bind Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in Body end.
assert(B:YWH u parent prev msg(n2w 2)).
{ destruct Bind as(C&Ev&Rec&Msg&Kind);unfold YWH,u,Ya;cbn[set_var set_locals code globals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct start_setup_checked as(A&N).
destruct(YdBf _ _ _ _ _ _ _ _ _ A B Body)as(u1&Step1&B1&T1).
destruct(YLZ _ _ _ _ _ _ _ T1)as(Guard&T2).
destruct(YdBf _ _ _ _ _ _ _ _ _ N B1 T2)as(en&Step3&B3&T3).
exists en,z,u1;split.
2:{ refine(conj B3(conj T3(conj eq_refl(conj _(conj Step1 _))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run].
- change(evaluate(panLang.Skip,u1)=(None,en))in Step3;rewrite evaluate_eqn in Step3;injection Step3 as<-.
split;[reflexivity|].
change(evaluate(Yge,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,u1))in Step1.
apply Ygho;[exact(proj2(proj2(proj2(proj2 Bind))))|].
rewrite evaluate_eqn in Step1;cbn[Yge Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,(proj2(proj2(proj2(proj2 Bind))))in Step1;exact Step1. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Step1)]|apply(seq_right_run _ _ u1 u1);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;change(evaluate(panLang.Skip,u1)=(None,u1));rewrite evaluate_eqn;reflexivity]|exact(seq_right_run _ _ _ _ Step3)].
Qed.
End QcOS.

Module QcOT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbeg QkY Qgu QT QU QIG QcLW QyR Qb3 QcOS QFn QxI QAe QJ Qac Qag Qbo Qaa QN QM6 QcN1 Qef Qhh Qb6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiDK(s t:S)ev rec:
code s=Yi ->Yi9K s ->Yay s ev rec ->evaluate(YhO,s)=(None,t) ->
exists msg en z caller last rv,(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\
Yi9K en/\Ya en(strlit "kind")(n2w 2) /\
(forall key,key=strlit "cm" \/List.In key YfD ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\
reached YhO s Yge en/\Yl en=Yl s/\
evaluate(Yge,en)=(None,z) /\caller=z/\
reached YhO s YfE caller/\YWH caller ev rec msg(n2w 2) /\
evaluate(YfE,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\YiP caller(strlit "csnap"::YfD).
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp) ((Ev&Rec&_) &_)Run.
destruct(Yc1 s t None _ _ Run)as(p&ls&rt&rv&fin&Entry&Body&Exit&_).
assert(At:reached YhO s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs&A&L&_).
pose proof(Yb6H s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)Qbeg.create_args=Some vs)in A.
cbn[Qbeg.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Bind:YWH entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(YiDJ entry fin rv ev rec m Bind Body)as(caller&last&z&Hit&B&RunO&End&Pre&RunP&Data&Snap&Names).
assert(Keys:YiP caller(strlit "csnap"::YfD)).
{ intros key[<-|In];[exact Snap|].
destruct(Sc key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
exists m,(Yju entry),z,caller,last,rv.
split.
{ intros key[-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(Ynz s(Yju entry)bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(Yb9 s(Yju entry)_ _ _ _ _ _(Ya1 s(Yju entry)bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(Yn _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data
(conj(Yn _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
Qed.
End QcOT.

Module QcOU.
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
Import Qhh Qb6 QY QU QIG QcN1 Qac QcNQ QC7 QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YiDL(s en:S)anchor:
Yl en=Yl s ->Yi9K en ->Yvu s anchor ->Yvu en anchor.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&sp&fp&
_&_&_&Cm&_&_&_&_&Ms&Fs&Room&Sp&Fp)
(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&_&_&
T&J&Floor&_&Addr&New&Sent&Read&_&_&_&Ptr&_).
pose proof(f_equal globals Frame:globals en=globals s)as G.
pose proof(f_equal memory Frame:memory en=memory s)as W.
rewrite<-G,Sp in Ptr;injection Ptr as<-.
destruct(Ynz s en bs pl rows n bo arr tx log builder anchor fence first ca Frame T New)as(Te&Ke).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Te(conj _(conj Floor(conj Cm(conj _(conj Ke(conj _(conj _(conj Ms(conj Fs(conj Room(conj Sp Fp)))))))))))).
- now rewrite G.
- unfold Yj;rewrite W;exact Addr.
- unfold Yj;rewrite W;exact Sent.
- destruct Read as[Sep|R];[now left|right].
exact(Yb9 s en _ _ _ _ _ _(Ya1 s en bs tx anchor fence first Frame)R).
Qed.
End QcOU.

Module QcOV.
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
Import Qbew Qbet Qgu QT QU QIG QcOP QaJ Qap Qaj Qkb Qsu QQ QcOT Qab Qai QAe QJ Qac Qaa QN QG QM6 Qav QBY QyR QcN1 Qy3 QC7 QcNR QcOU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiDM(a caller:S) :=
exists b w,reached YA a(nonce_tail false)b/\reached YA a YhO w/\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr") /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=FLOOKUP(locals w)(strlit "child_mem_mark") /\
(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals w)key).

Import QY.
Definition YiDN(track:bool) (watch:option(word 64)) (a u:S)ev rec:=
exists msg caller last rv,YiDB watch a caller/\(track=true ->Yj caller ev 112=Yj a ev 112) /\
reached YA a YfE caller/\YWH caller ev rec msg(n2w 2) /\
YiDM a caller/\(forall anchor,YiAc a u anchor ->Yvu caller anchor) /\
Yi9K caller/\Y8 caller/\qbb a ev rec caller/\Yiq caller ev/\
evaluate(YfE,caller)=(Some(panSem.Return rv),last) /\Yl u=Yl last/\
exists entry opened frame ready,reached YA a(Yh guestFn_frame_open)entry/\
Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yl entry=Yl caller/\
evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached YA a YmC ready/\Yl ready=Yl opened/\
YiP ready(strlit "csnap"::YfD) /\locals ready=locals caller/\
evaluate(YmC,ready)=(Some(panSem.Return rv),last).

Definition YiDO:=YiDN false None.

Theorem YiDP track watch input ctxt s0 k lower(a u:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YiDC track watch a u ev rec ->YiDN track watch a u ev rec.
Proof.
intros D start U P Root DRun Cut Fe Gap(w&mid&Tracked&Slot&Rd&Iw&Fits&Index&Tagged& (b&Rb&Fb) &Call&End).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDK w mid ev rec(proj1 Mw)Index(proj1(proj1 Iw))Call)
as(msg&en&z&caller&last&rv&Same&Seed&Kind0&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
subst z.
assert(Fit:Yiq en ev)by(change(Yiq(Yl en)ev);rewrite Frame;exact Fits).
destruct(proj1(YiAV en)Seed)as(orig&Initial).
pose proof(YiAX orig input ctxt s0 k lower a u en caller a ev rec D U P Root
(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)
Visit Initial Kind0 Names(YgV a w en ev rec Frame Iw)Pre Fit)as(ForOrig&Room&_).
pose proof(proj2(YiAV caller)(ex_intro _ orig ForOrig))as Launch.
assert(Base:Yi4Q en).
{ destruct Seed as(bs&pl&rows&n&bo&arr&tx&log&builder&m&fence&first&cm&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,m,fence,first,cm,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind0(conj Cell K)))))). }
pose proof(Yi4R input ctxt s0 k lower a u en caller a ev rec D U P Root
(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)
Base(YgV a w en ev rec Frame Iw)Pre)as(Iz&Keep).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite DRun).
assert(Origin:YiDM a caller).
{ exists b,w;refine(conj Rb(conj Rd(conj Fb(conj _ Same)))).
destruct Index as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&fp&
_&_&_&_&_&_&_&_&_&Fp&_&_&FpG).
rewrite FpG,Fp;reflexivity. }
assert(AtCaller:forall anchor,YiAc a u anchor ->Yvu caller anchor).
{ intros anchor H.
pose proof(YiDL w en anchor Frame Seed(Tagged anchor H))as StartRows.
exact(proj1(YiAX anchor input ctxt s0 k lower a u en caller a ev rec D U P Root
(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)
Visit StartRows Kind0 Names(YgV a w en ev rec Frame Iw)Pre Fit)). }
exists msg,caller,last,rv;split.
{ intros anchor Pick.
destruct(Tracked anchor Pick)as(Row&Saved).
pose proof(YiDL w en anchor Frame Seed Row)as StartRows.
destruct(YiAX anchor input ctxt s0 k lower a u en caller a ev rec D U P Root
(Yn _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)
Visit StartRows Kind0 Names(YgV a w en ev rec Frame Iw)Pre Fit)as(Final&_&WordKeep).
split;[exact Final|rewrite WordKeep;unfold Yj;rewrite(f_equal memory Frame:memory en=memory w);exact Saved]. }
split.
{ intro Yes;rewrite Keep;change(Yj(Yl en)ev 112=Yj a ev 112);rewrite Frame;exact(Slot Yes). }
refine(conj Visit(conj Bind(conj Origin(conj AtCaller(conj Launch(conj(YXb input ctxt s0 k lower _ a caller D U P Root Visit Time)
(conj Iz(conj Room(conj RunO(conj(eq_trans End Exit)_)))))))))).
destruct Bind as(C&_&_&Cm&Kind).
destruct(Ygig _ _ _ _ _ _ C Cm Kind Visit RunO)
as(entry&opened&frame&ready&Ro&Msg&K&F&E&Rr&Fr&L&Rest).
exists entry,opened,frame,ready.
refine(conj Ro(conj Msg(conj K(conj F(conj E(conj Rr(conj Fr(conj _(conj L Rest))))))))).
unfold YiP,Ya;rewrite L;exact Keys.
Qed.

Definition YiDQ:=YiDP false None.
End QcOV.

Module QcOW.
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
Import Qbss QY Qgu QT Qa3 QU QcZ QaJ Qap Qkb QQ Qab QAe QJ Qac Qag Qmi QcOV QN QkE QM6 Qav QcN1 Qy3 QC7 QcNR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QY QcOP.
Definition YiDR(track:bool) (watch:option(word 64)) (a u:S)ev rec:=
exists msg caller last rv,YiDB watch a caller/\(track=true ->Yj caller ev 112=Yj a ev 112) /\
reached YA a YfE caller/\YWH caller ev rec msg(n2w 2) /\
YiDM a caller/\(forall anchor,YiAc a u anchor ->Yvu caller anchor) /\
Yi9K caller/\Y8 caller/\qbb a ev rec caller/\Yiq caller ev/\
evaluate(YfE,caller)=(Some(panSem.Return rv),last) /\Yl u=Yl last/\
exists entry opened frame ready,reached YA a(Yh guestFn_frame_open)entry/\
Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yl entry=Yl caller/\
evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached YA a YmC ready/\Yl ready=Yl opened/\
YiP ready(strlit "csnap"::YfD) /\locals ready=locals caller/\
evaluate(YmC,ready)=(Some(panSem.Return rv),last) /\
exists sp child cr mark mark2 entry0 final out,
FLOOKUP(globals caller)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec/\
frame=ValWord child/\YH child/\w2n child+280<=w2n sp/\
FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr) /\
Ya ready(strlit "child_mark")mark/\Ya ready(strlit "child_mem_mark")mark2/\
reached YA a(Yh guestFn_frame_start)entry0/\mapped entry0/\
globals entry0=globals opened/\(forall addr,~YIK cr addr ->memory entry0 addr=memory opened addr) /\
YiQ entry0 cr ev rec(n2w 2)msg/\
Yj entry0 cr 48=panSem.Word mark/\Yj entry0 cr 56=panSem.Word mark2/\
evaluate(Yh guestFn_frame_start,entry0)=(Some(panSem.Return out),final) /\
Yy u=Yy final.

Theorem YiDS track watch(a u:S)ev rec:
mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiDN track watch a u ev rec ->YiDR track watch a u ev rec.
Proof.
intros Ma Fe Gap(msg&caller&last&rv&Tracked&Slot&Visit&Bind&Origin&Tagged&Launch&Arena&Q&Room&Run&Exit&
en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed).
exists msg,caller,last,rv;split;[exact Tracked|];split;[exact Slot|];refine(conj Visit(conj Bind(conj Origin(conj Tagged(conj Launch(conj Arena(conj Q(conj Room(conj Run(conj Exit _)))))))))).
exists en,opened,frame,ready;refine(conj Ro(conj M(conj K(conj F(conj Open(conj After(conj AF(conj Scalars(conj L(conj Resumed _)))))))))).
destruct Bind as(C&Ev&Prev&_).
destruct Arena as(hp&fp&sp& (_&Fe0&Se0) &_&_&Floor&Low&_).
destruct(YeV caller ev rec(proj1(proj1 Q)))as(top&H&_&Le).
rewrite Se0 in H;injection H as<-.
pose proof(f_equal globals F:globals en=globals caller)as G.
rewrite<-G in Ev,Prev,Fe0,Se0.
pose proof(path_mapped _ _ _ _ Ma Ro)as Me.
destruct(Y5c en opened ev fp sp frame(proj1 Me)Ev Fe0 Se0 Floor Low ltac:(lia)Fe Open)as(child& -> &Fr&End&_).
destruct(Y2U en opened ev rec(n2w 2)msg _(proj1 Me)Ev Prev K M Open)
as(c&cr& [= <-] &_&Cur&OldLink).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Lready:YiQ ready cr ev rec(n2w 2)msg)by(change(YiQ(Yl ready)cr ev rec(n2w 2)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(YhB7 YA a ready last cr ev rec(n2w 2)msg mark mark2 rv
After(path_mapped _ _ _ _ Ma After)CurR Lready W1 W2 Scalars Resumed)
as(entry&final&out&LocalStart&Men&Ge&Keep&Link&A&B&Body&Fin).
exists sp,child,cr,mark,mark2,entry,final,out.
rewrite G in Se0.
refine(conj Se0(conj Le(conj eq_refl(conj Fr(conj End(conj Cur(conj W1(conj W2(conj LocalStart(conj Men _)))))))))).
refine(conj _(conj _(conj Link(conj A(conj B(conj Body _)))))).
- rewrite Ge;exact(f_equal globals AF).
- intros addr Away;rewrite Keep by assumption;rewrite(f_equal memory AF:memory ready=memory opened);reflexivity.
- change(Yy(Yl u)=Yy final);rewrite Exit;exact Fin.
Qed.

Definition YiDT:=YiDS false None.
End QcOW.

Module QcOX.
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
Import QcNP Qhh QbfM Qef QCe QY QU Qu4 QcN1 QN Qbp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiDU(s en:S)msg hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->Yj en msg off=Yj s msg off) ->
Ya s(strlit "cm")msg ->Yi9K s ->
Ygjq en msg/\exists key,YiAP en msg key.
Proof.
intros Frame J Cells Cm(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&m&recipient&sender&sp&fp&
(R&Ix&Fld&Links) &Log&Mark&Name&Recv&B&Send&A&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
pose proof(Yr0 s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yb9 s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxt s en bs tx anchor fence first hp hp Frame X Y)). }
split.
2:{ exists recipient;split;[rewrite Cells by lia;exact Recv|].
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender.
split;[exact Tables|split;[now rewrite J|split;[exact Mark|split;[rewrite Cells by lia;exact Send|split;[exact(Lift sender A)|]]]]].
refine(Yb9 s en _ _ _ _ _ _ _ B).
intros X Y;exact(proj1(Yxt s en bs tx anchor fence first hp hp Frame X Y)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact Tables|].
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj(Lift sender A) (Lift recipient(or_intror B)))))).
Qed.
End QcOX.

Module QcOY.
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
Import ListNotations.
Import Qc0N Qc06 QBY Qc0H QY QU QyR QaJ QZ Qap QaF QbM QAe QJ QaV Qac Qbz QcOV Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiDV(start d t s last:S)ev(rec:word 64)child cr sp fp rv lower:
reached QG.entry_call start YA d ->
evaluate(YA,d)=(None,t) ->lower<=clock t ->
reached YA d YfE s ->
evaluate(YfE,s)=(Some(panSem.Return rv),last) ->Yl t=Yl last ->
YiDM d s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
Yj t cr 48=panSem.Word sp ->Yj t cr 56=panSem.Word fp ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
YhON t child cr ->YhOf start d t ev lower.
Proof.
intros Root Run Time Visit Call Exit(b&w&Rb&Rw&Fbw&W&Names)Fr Gap
(p&Ptr&Base&Len&Fit)Fp Sm Fm Cur S48 S56 Upper Ready _ r Cr.
rewrite Cur in Cr;injection Cr as<-.
unfold Ya in Sm,Fm.
rewrite Names in Sm,Fm by auto.
rewrite Fm in W;rewrite W in Fbw;rewrite Fp in Ptr;injection Ptr as<-.
assert(Cut:forall q y,reached YA d q y ->clock t<=clock y).
{ intros q y Hit;pose proof(YaO _ _ _ _ Hit)as L;rewrite Run in L.
destruct(evaluate(q,y))as[o v]eqn:E;exact(N.le_trans _ _ _ L(evaluate_clock _ _ _ _ E)). }
split.
- exists(nonce_tail false),b,YfE,s,last,rv.
pose proof(YaO _ _ _ _ Visit)as TL;rewrite Run,Call in TL.
refine(conj(or_intror eq_refl)(conj Rb(conj(N.le_trans _ _ _ Time(Cut _ _ Rb))
(conj(or_intror eq_refl)(conj Visit(conj Call(conj(N.le_trans _ _ _ Time TL)(conj(f_equal globals Exit:globals t=globals last)_)))))))).
assert(Mark:Yaa(memory t)cr 56=fp)by(change(theWord(Yj t cr 56)=fp);now rewrite S56).
rewrite Mark;split;[exact Fbw|split;[exact Fp|]].
assert(Fields:forall i,i<=40 ->Yaa(memory t)ev i=Yaa(memory s)ev i).
{ intros i Bound;unfold Yaa;rewrite Upper;[reflexivity|].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YhO1;rewrite !Fields by lia;auto.
- split.
+refine(YhOe start d t t cr _ _ _(reached_root _ _)Run eq_refl _).
exists sp,fp;split;[exact S48|split;[exact S56|]].
exists YhO,w,YfzJ;refine(conj(Yn _ _ _ _ _ _ Root Rw)(conj _(conj(Cut _ _ Rw)(conj Sm Fm)))).
split;reflexivity.
+intros c A;pose proof(proj1(proj1 Ready))as B;unfold YF in A,B;rewrite B in A;now injection A as<-.
Qed.
End QcOY.

Module QcOZ.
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
Import ListNotations.
Import QQP Qc0s QbfN QbfM QY QT Qah Qa3 QU QcOX QgA Qh7 QcA QcZ QaJ QZ QaiI QbF Qap QjU Qbh QaF QbM Qaj QbI Qkb QQ QbT QiU Qgp QxW QoQ Qab Qai QAe QJ QoA QcOW QiT Qkg Qaa QN QG Qd8 Qxm Qad Qav Qhh QcOY Qc0H Qc0N Qac Qag Qy3 QcNS QcNP QcNQ QC7 QcNR Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiDW track watch input ctxt s0 k lower(d t:S)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)YA d ->
mapped d ->YH ev ->w2n rec+104<=w2n ev ->
YD QG.entry_call(set_clock k s0)lower ->
YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->
evaluate(YA,d)=(None,t) ->YiDR track watch d t ev rec ->
(track=true ->Yj t ev 112=Yj d ev 112) /\
(forall anchor,watch=Some anchor ->Yj t anchor 32=Yj d anchor 32) /\
YhOf(set_clock k s0)d t ev lower/\Yeb d t ev rec/\
(exists caller,reached YA d YfE caller/\qbb d ev rec caller/\Yiq caller ev/\
(forall i,i<280 ->Yj t ev i=Yj caller ev i)) /\
YiAe d t/\exists child cr msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\
YiQ t cr ev rec(n2w 2)msg/\Yad t child.
Proof.
intros D Root Md Fr0 Gap0 U Pairs Time Run
(msg&s&last&rv&Tracked&Slot&Visit& (Cs&Ev&Old&Cm&_) &Origin&Tagged&Launch&Arena&Q&Fits&Call&Exit&
en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed&
sp&child&cr&mark&mark2&entry&final&out&Sp&Le& -> &Fr&End&Cur&W1&W2&
LocalStart&Men&Gentry&Keep&Link&Cell48&Cell56&Body&Final).
pose proof(path_mapped _ _ _ _ Md Visit)as Ms.
pose proof(path_mapped _ _ _ _ Md Ro)as Me.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&top&_&
_&_&_&Name&_&_&_&_&_&_&Size&Sc&_).
unfold Ya in Name;rewrite Cm in Name;injection Name as<-.
rewrite Sp in Sc;injection Sc as ->.
destruct Arena as(hp&fp&st& (Hp&Fp&St) &Ord).
rewrite Sp in St;injection St as<-.
pose proof Ord as(_&Limit&Floor&Low&_).
pose proof(f_equal globals F:globals en=globals s)as Gen.
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen;auto).
pose proof P as(_&Fe&Se).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt top);lia).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite Gen).
assert(Cont:Yqb en)by(exists rec;now rewrite Gen).
assert(Em:Ybh en).
{ destruct Q as((((_&_&Emp&_) &_) &_) &_);unfold Ybh;rewrite Gen;exact Emp. }
pose proof(YGi en opened ev msg fp msg _(ValWord child)Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
pose proof(YGM en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YTp en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)
as(cc&cr0& [= <-] &Act&Cur0&Bottom&Gap&Placed&_).
rewrite Cur in Cur0;injection Cur0 as<-.
destruct(YS1 en opened ev(n2w 2)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)
as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YUN en opened ev(n2w 2)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[reflexivity|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal memory F:memory en=memory s);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj s msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }

assert(Registered:forall key,List.In key Yx5 ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
{ intros key In.
pose proof(proj1(forallb_forall _ _)opening_registered key In)as Qr;apply andb_true_iff in Qr as[C H].
rewrite Gentry,(Yap key _ C(Yh guestFn_frame_open,en) (proj1 Me)H _ _ Open);exact(f_equal(fun g=>FLOOKUP g key)Gen). }
assert(TableFrame:table_heap_frame s entry hp hp).
{ constructor.
*exact Hp.
*unfold Yo;rewrite Gentry;exact Ho.
*exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
*exact(conj(N.le_refl _)Limit).
*exact(Registered _(or_intror(or_introl eq_refl))).
*exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
*now rewrite(proj2 Men),(proj2 Ms).
*rewrite(reached_byte_order _ _ _ _ LocalStart),(reached_byte_order _ _ _ _ Visit);reflexivity.
*intros a Small;rewrite Keep,(Heap a ltac:(lia)),(f_equal memory F:memory en=memory s);[reflexivity|].
intros(i&I& ->);rewrite Yq in Small by lia;lia. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal")).
{ assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(YbG _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen;reflexivity. }
pose proof(YiDU s entry msg hp TableFrame Journal(fun i I=>Fields i ltac:(lia))Cm Launch)as Seeds.
destruct Seeds as(Rows&key&Seed).
assert(Paid:Yyq entry child cr msg).
{ split;[exact Rows|]. split.
2:{ destruct(YfTK en opened ev(n2w 2)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)
as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Ytv opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV2 en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)
as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygjv input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl)
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Paid Body)as(Ef&CurF&Watch&_&Pointer).
assert(Upper:forall a,w2n rec<=w2n a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal fst Final:memory t=memory final),Watch;[apply HighCell;lia|].
split;[right;lia|intro Bad;subst a;rewrite Yq in H by lia;lia]. }
pose proof(proj1(proj2 Fr0))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
{ intro Yes;unfold Yj;rewrite Upper by(rewrite Off by lia;lia);exact(Slot Yes). }
assert(Posted:forall anchor,Yvu s anchor ->
(exists bs tx fence first,Ycb t bs tx anchor fence first key) /\Yj t anchor 32=Yj s anchor 32).
{ intros anchor AtLaunch.
pose proof(YiAU s msg anchor Cm AtLaunch)as StartRows.
pose proof(YiAR s entry msg anchor hp TableFrame Journal(fun i I=>Fields i ltac:(lia))StartRows)as RowsAtEntry.
pose proof(YiAS input ctxt s0 k lower d t entry final child cr msg key out anchor
D U Pairs Root Run Time LocalStart Ev' Cur' Fr Bottom Gap Ptr
(proj1(proj2 Paid)) (proj2(proj2 Paid))RowsAtEntry(proj1 Seed)Body Final)as(Key&WordKeep).
split;[exact Key|exact(eq_trans WordKeep(YiAT s entry msg anchor hp TableFrame StartRows))]. }
split.
{ intros anchor Pick;destruct(Tracked anchor Pick)as(Row&Saved).
exact(eq_trans(proj2(Posted anchor Row))Saved). }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YhOQ input ctxt s0 k lower en opened entry final ev(n2w 2)msg fp msg _ child cr out
D Init(Yn _ _ _ _ _ _ Root Ro)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))
Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Gentry Keep
(Yn _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr(or_intror Paid)U Pairs(N.le_trans _ _ _ Time Cl)Body)as Bank.
unfold Ya in W1,W2;rewrite L in W1,W2.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&saved&
_&_&_&_&_&_&_&_&_&Mk&_&_&Fm).
unfold Ya in Mk;rewrite W2 in Mk;injection Mk as<-.
refine(YiDV _ d t s last ev rec child cr mark mark2 rv lower Root Run Time Visit Call Exit Origin Fr0 Gap0
(proj2 Q)Fm W1 W2 _ _ _ Upper(YhOP final t child cr Final Bank)).
- rewrite(f_equal snd Final:globals t=globals final);exact CurF.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4B child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell48.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4B child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell56. }
split.
{ intros a H;rewrite Upper;[exact(proj2(proj1 Q)a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia]. }
split.
{ exists s;refine(conj Visit(conj Q(conj Fits _)));intros i I;apply Upper;rewrite Off by lia;lia. }
split.
{ exists child,cr,msg,key.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4B child cr cr 16 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj1(proj2(proj2 Link))). }
split.
{ change(Yj t child 112=panSem.Word msg).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
assert(High:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yq by lia;lia).
split.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(Y4B child cr cr 40 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj2(proj2(proj2 Link))).
- split.
+unfold Yj;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact(proj1 Seed)|].
split;[now right|intro Bad;rewrite Bad,Yq in High by lia;lia].
+split;[exact High|].
intros anchor Site.
exact(proj1(Posted anchor(Tagged anchor Site))). }
exists child,cr,msg.
split;[unfold YF;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y4B child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold YiQ;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia.
- destruct(YdbJ en opened ev(n2w 2)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)
as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(YiL opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold YmJ in I;apply Above;rewrite Yq by lia;lia. }
pose proof(Yn _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yen final t child Final _).
assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(proj2(proj2(YhPP input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
End QcOZ.

Module QcOa.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLJ QbJ QkP QbbT QME QUv Qhh Qya QN7 Qef Qb6 QeE QT QU QcLY Qke QcMg QcN7 QcN4 QcMc QcMl Qb3A Qan QaJ QZ Qap QaF Qu4 QgL Quo QQ QbT Qa8 Qbm Qab QA1 Q5v Qai QJ QcNR Qaa QN QdF QG Qad Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Local Opaque evaluate Yi dispatcher guestAst.

Import extra.

Import ListNotations.

Definition YiDX msg(d s:S):=exists bs pl rows n bo arr tx log builder fence first ca sender ev sp,
w2n YG<=w2n bs/\YdR s bs pl rows n bo arr tx log builder msg fence first/\
Ycb s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\
Yaj bs tx/\YH ev/\YF s ev/\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).

Lemma YiDY msg(d s t:S)ev:
YiDX msg d s ->YF s ev ->gas_step s t ev ->YY8 s t ->YiDX msg d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YF in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Y7J s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBE s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YRA s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+unfold YF;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ylm bs tx msg fence first s t sender Pass Key).

+pose proof(proj1 I)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct I as(R&Reads&Fields&Links).
refine(Yr0 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yo;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
Lemma YiDZ msg input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YiDX msg d s ->
QJ.entry_call s(strlit "is_account_alive")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
YiDX msg d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4a input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post&Pass&Scratch).
pose proof(Yb9 en z bs tx msg fence first ca Pass
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(Yfo z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb9 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YF z ev);unfold YF.
rewrite(Y5r en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ylm bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya1 z q _ _ _ _ _ eq_refl X(Pass X(Ya1 s en _ _ _ _ _ eq_refl X R))).
- refine(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yi9W input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr
(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
Lemma YiDa msg input ctxt s0 k lower(d s z:S)b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->YiDX msg d s ->
QJ.entry_call s(strlit "account_deployable")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
exists child,YHE(set_var(strlit "deployable")val(set_locals(locals s)z))child msg.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&
Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya1 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8g input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb9 s en bs tx msg fence first ca Enter Created)
(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9Q input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr(Yb9 s en bs tx msg fence first ca Enter Created)
(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yel s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:QkP.YeP s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya1 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yel z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YRA s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ylm bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Theorem YiDb msg input ctxt s0 k lower(a u en t:S)branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB en ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped en ->reached YbB en branch t ->(branch=gc_col \/branch=YcR) ->
(forall w s,reached YbB en YgH w ->evaluate(YtF,w)=(None,s) ->YiDX msg a s) ->
exists child,YHE t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8b en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite Yga4,Yga8 in E,Path.
destruct(Qb3A.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YQ _ _ _ _ Warm Mw)as Ms.
destruct(Ye5v _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiDZ msg input ctxt s0 k lower a s z b ls rt v D U P
(Yn _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&
_&_&_&_&_&_&Active&_).
destruct(Yi8p ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiDY msg a q x ev Post Active Gas Names)as X.
unfold YFW in PathX,Reach.
destruct(Ye5v _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3A.YUS _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiDa msg input ctxt s0 k lower a x last p l ty val D U P
(Yn _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
Qed.
End QcOa.

Module QcOb.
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

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qjl QbJ QYG QUv Qhh QXq QbdQ QbfV Qef Qb6 Qka QY QT QU Qke QcLx Q6A QL3 QcN9 QcLv QcMd QcMW QyR QcLf QcMX QcLg Qly Qjd Qan QcA QaJ QZ Qap QSs QFs QaF Qaj Qu4 QgL Qkb Quo Qsz QQ QbT Qa8 Qab QA1 QZs QVg Q5v Qai Qbn QJ Qac Qag QcNR QcOa Qbz Qaa QN QdF QG Qad Qbp QtX Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate Yi guestAst.

Definition YiDc msg(a s:S)ev:=exists bs pl rows n bo arr tx log builder fence first ca,
YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
Yj s ev 168=Yj s msg 152/\YjK s msg 152/\
Ya s(strlit "contract_address")ca/\Ycb s bs tx msg fence first ca/\
YdR s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yaj bs tx/\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\
Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\
Ybu s bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Lemma YiDd msg(a s t:S)ev:mapped s ->YiDc msg a s ev ->
evaluate(YtF,s)=(None,t) ->YiDX msg a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&
Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y6S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names&KeyT&It&Move).
destruct(Yi4n s t ev(Yaa(memory s)ev 168)ca M K Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Run)
as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
pose proof(Yi9g s t ev bs pl rows n bo arr tx log builder msg fence first ca
M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(conj(Ylm bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YF;rewrite(f_equal globals Exit:globals t=globals fin),
(YV4 en fin _(proj1 Me)Call _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(YV4 en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.

Theorem YiDe input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped h ->YJm a h ev bs tx msg fence first ->reached YbB h YgH w ->
Yi4p w ev/\
(forall ca,Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->
YjK h msg 152 ->YiDc msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Ix))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Yn _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(Yfo x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ylm bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya1 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi61 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(Yfo z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi4q w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:YjK w msg 152).
{ apply(Y4k z w msg Frame);apply Linked;apply(Y4k x c msg eq_refl).
refine(Yi5j h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(YsV c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YF x ev);unfold YF;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi8H Yi8J warming_closed YbB warming_spine h w YgH(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YelV(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Yb9 z w bs tx msg fence first ca(Ya1 z w _ _ _ _ _ Frame)
(Yb9 c z bs tx msg fence first ca Move
(Yb9 x c bs tx msg fence first ca(Ya1 x c _ _ _ _ _ eq_refl)
(YRA h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YKC c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ylm bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya1 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yo x hp);unfold Yo;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Yr0 h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yel z w _ _ _ _ _ _ _ _ _ _ _ _
(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi3i input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(YYJ input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(YIF input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.

Definition YiDf(a u:S)msg:=
forall(second:bool)e h ev rec w last,
reached YA a(Yff second)e ->Yl e=Yl a ->
reached(Yff second)e YcR h ->qbb a ev rec h ->
reached YcR h YhO w ->
evaluate(YcR,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->
Yl u=Yl last ->
forall en,reached(Yff second)e YbB en ->reached YbB en YcR h ->
exists owner bs tx fence first ca,YJm a en owner bs tx msg fence first/\
Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152.

Theorem YiDg input ctxt s0 k lower(a u:S)msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->evaluate(YA,a)=(None,u) ->lower<=clock u ->
YiDf a u msg ->YiAc a u msg.
Proof.
intros D start U P Site Run Low Sender second e h ev rec w last handler Handler Ea AtH Ih Sc Rlast Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
change(reached(Yff second)e YcR h)in AtH.
destruct(Yi8c second e h(proj1 Me)AtH)as(en&Entry&Path).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(Yn _ _ _ _ _ _ Handler Entry)as Gc.
destruct(Sender second e h ev rec w last Handler Ea AtH Ih Sc Rlast Final en Entry Path)
as(owner&bs&tx&fence&first&ca&Tables&Addr&K&Link).
assert(Warm:forall b s,reached YbB en YgH b ->evaluate(YtF,b)=(None,s) ->YiDX msg a s).
{ intros b s Hit Body.
pose proof(proj2(YiDe input ctxt s0 k lower a u en b owner bs tx msg fence first
D U P Site Gc Run Low Men Tables Hit)ca Addr K Link)as Index.
exact(YiDd msg a b s owner(path_mapped _ _ _ _ Men Hit)Index Body). }
destruct(YiDb msg input ctxt s0 k lower a u en h YcR D U P Site Gc Run Low Men Path
(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1(proj1(proj1 Ih))))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact Contract.
Qed.
End QcOb.

Module QcOc.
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
Import Qjl QbXc QHK QbhE QT QU Qan Qaj Qm5 QgL QQ QbT Qab Qai QJ Qnx Qaa Qbj QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition YiDh {F}(s:state 64 F)bs tx key:=
YcL bs key \/
(Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key).

Theorem YiDi input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
forall key,YiDh s bs tx key ->Ya s(strlit "addr")key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
YGf bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yd5 s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YoN s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(YfZ s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YgRn input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Tx Bl Ka(proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(YGf bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(YgRi bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y1M bs pl rows n bo arr tx log builder msg fence first s u v A
(YgRi bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y1M bs pl rows n bo arr tx log builder msg fence first s u v A
(YgRj bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(Y1M bs pl rows n bo arr tx log builder msg fence first s en last A
(Ygp5 input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit At)U P Opt ltac:(lia)Sponge key
(YnC s en tx 8 20 key Fr TxKey)
(YnC s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
End QcOc.

Module QcOd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbXc Qxg QbNb Qef QPx QxQ Qb8 QY QT QU Qnk Qb3 Qan QaJ Qap QaF Qf5 QbM QgL QaU Qrk Qsz QG8 QQ Qab Q0U Q7X QZs Qai Qao QJ Qac QcOc Qnx Qaa QaI QN QG Qam QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiDj input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
w2n YG<=w2n bs ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
(YiDh x bs tx key \/Yd5 x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(Yim x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct Query as[Query|K].
2:{ destruct(YfZ en bs tx key(proj2(proj2 Ien))
(YCC x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(proj1(proj2(YgRn input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Tx Bl Arg(proj1 Ien)))). }
assert(Q:YiDh en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YnC x en _ _ _ _ eq_refl Tx)(YnC x en _ _ _ _ eq_refl Bl)). }
destruct(YiDi input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien)as(_&Kept&_).
exact Kept.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(YhN(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.

Lemma YiDk input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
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
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5X op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiDj input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.

Lemma YiDl input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7w input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YrZ a u e x z YbX _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiDk input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P(Yn _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)).
Qed.
End QcOd.

Module QcOe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj QbfD Qef QT QcLu QcLt QcM3 Qan QaJ Qap Qcb QXU Qbq Qsz QQ Qa8 Qab QA1 QcNy QZs Q5v Qai QJ QcOH QcOF QS8 QcOd Qaa QN QG QtX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiDm input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
QcM3.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:Yhyu e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
refine(YiCj msg 32 start e pre e d ev rec r(or_intror(Yhyw e msg Msg))C Root M Fr Gap _
(YiCh e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiC0 input ctxt s0 k lower a u e e ev rec Yjh(Yh guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5g start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(YrZ a u e x z Yjh(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5f start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YBE e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YKf 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ylm bs tx msg fence first e x addr Pass))
as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgjJ e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
exact(YiDj input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcOe.

Module QcOf.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qef QY QcNE QcNB QcLv Qau Qb3 Qly Qan QaJ Qap QbM Qaj QwN QgL QbEJ QbEK Qcb Quo QpW QQ Qab Qai QJ Qac Qag QcNR QcOb Qaa QN QdF QG Qee QlF QaW Qav QJj Qke Q6A Qhh QU Qbq QcOe QcOF QtX.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Lemma YiDn input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y8 a ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->
YjK a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
forall d e,reached YA a(Yff d)e ->Yl e=Yl a ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(Yff d)e YbB en ->
YJm a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.

pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQv input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(Yn _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yel a e bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(YiDm input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
intros en AtG.
pose proof(Yi9t input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9n input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE
(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y4k a e msg Ea Init))))].
Qed.

Lemma YiDo input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y8 a ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->
YjK a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
YiAc a u msg.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
refine(YiDg input ctxt s0 k lower a u msg D U P Site Body Low _).
intros d e h owner r w last Handler Ea AtH Ih Sc Rlast Final en AtG Hit.
destruct(proj2(YiDn input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links d e Handler Ea)en AtG)as(Seed&ca&Rest).
exists ev,bs,tx,fence,first,ca;exact(conj Seed Rest).
Qed.
End QcOf.

Module QcOg.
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
Import Qhh QBd QU Qke Q6A QyR Qb3 Qly QaJ QaF QQ Qab Qai QJ QcNR QcOa QC7 QcOb Qaa QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiDp input ctxt s0 k lower(a u en h w t:S)ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
reached YbB en YcR h ->Yay h ev rec ->
reached YcR h YhO w ->evaluate(YcR,h)=(r,t) ->YqE r ->
Yvu w msg.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached YbB en YgH w ->YiDc msg a w ev).
{ intros w0 At;exact(proj2(YiDe input ctxt s0 k lower a u en w0 ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbB en branch h ->(branch=gc_col \/branch=YcR) ->
exists child,YHE h child msg).
{ intros branch h0 At Kind;refine(YiDb msg input ctxt s0 k lower a u en h0 branch
D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(YiDd msg a w0 s ev(path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH(or_intror eq_refl))as(child&Packet).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1 Stack))as Active.
unfold YF in Named,Active;rewrite Active in Named;injection Named as<-.
exact(YiAa msg input ctxt s0 k lower a u h w t ev rec r D U P Site
(Yn _ _ _ _ _ _ R AtH)Body Low Packet Stack Sc Run Flow).
Qed.
End QcOg.

Module QcOh.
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
Import QbJ Qbg QUv Qhh Qb6 QbhE QY QT QU Qke QcLd QcLh QcLg Qnk QaJ Qap Qbr Quo Qsz QQ Qab Qai QjV Qao QJ QcOK QcOb QhT Qfd Qnx Qjh Qaa QXy QN Qa2 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YiDq msg(a s:S)ev:
YiDc msg a s ev ->Yi4s s ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&
Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
do 9(split;[assumption|]). exists sp,sender;exact(conj Sp(conj Low(conj Name Read))).
Qed.

Lemma YiDr msg input ctxt s0 k lower(a u s o:S)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->YiDc msg a s ev ->
YN site(strlit "is_account_alive")args ->
Yhx(before_mark gc_m2 YgH)s(YZG msg 32 s o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi4h input ctxt s0 k lower a u s o ev rec gc_m2 YgH site args
D U P Site R DRun Low M Fr Gap Here(Yi4x s ev M(YiDq msg a s ev Seed))
x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgA _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct(YiDd msg a s w ev M Seed Warm)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfo w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
destruct(Yk3 en bs tx msg fence first ca Cx(proj2(proj2 Index)))as(Tx&Bl).
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
cbn[Yh body guestFn_is_account_alive]in V,Body.
destruct(YeN _ _ _ _ _ _ _ _ _ _ V Body)
as(values&b&l&ty&val&mid&last&Eval&Lk&AtB&Read&Tail&Post&Frame&ClockEq).
cbn[extra.OPT_MMAP eval]in Eval;assert(Ka:Ya en(strlit "addr")ca)by exact Addr;rewrite Ka in Eval;injection Eval as<-.
assert(Fo:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
assert(C:panSem.code en=Yi)by exact(proj1 Mx).
unfold lookup_code in Lk;rewrite C,Fo in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Read with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(evaluate_clock _ _ _ _ Post)as Ct;cbn[set_var set_locals clock]in Ct.
assert(Tm:lower<=clock mid).
{ lia. }
pose proof(Ygp5 input ctxt s0 k y mid val lower bs pl rows n bo arr tx log builder msg fence first
D AtB U P Read Tm Floor ca(YnC en y _ _ _ _ eq_refl Tx)
(YnC en y _ _ _ _ eq_refl Bl)eq_refl
(YQ2 en y _ _ _ _ _ _ _ _ _ _ _ _(proj1 Index)eq_refl eq_refl eq_refl))as G.
lazymatch type of Post with evaluate(?q,?st)=_=>set(tail:=q)in Post;set(sx:=st)in Post end.
pose proof(YQ _ _ _ _ Read Mx)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check sx last _(proj1 My)Post)as Data.
unfold Yj;rewrite(f_equal memory Frame:memory z=memory last),(f_equal fst Data:memory last=memory mid).
exact(proj1(proj2 G)).
Qed.
End QcOh.

Module QcOi.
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
Import QzX Qqa QY QT Qke Q8J QcLO QyR QcLQ Qkd Qau QaJ Qap Qbr Qaj QaU Qkb QQ Qe8 Qab Qai QfW Qao QJ QcOO QcOM QcOK QhT Qaa QN Qa2 QG QnE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiDs msg input ctxt s0 k lower(a u h o:S)ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
w2n(msg+n2w 32)%w+8<=scratchStart ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(YZG msg 32 h o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Below Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi48 input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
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
rewrite<-Fits;unfold Yj;apply Outside;left;lia.
Qed.

Theorem YiDt msg input ctxt s0 k lower(a u en o t:S)ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
YiCx msg 32 en o ev rec ->
(forall h,reached YbB en YcR h ->forall site args,YN site(strlit "increment_nonce")args ->
Yhx(before_mark Ysg YcR)h(YZG msg 32 h o ev rec)site(strlit "increment_nonce")args) ->
qbb o ev rec en ->evaluate(YbB,en)=(r,t) ->Yaf r ->
YZG msg 32 en o ev rec t \/YiD6 msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Below Writers Inc Init Run Flow.
refine(creation_launch_cell msg 32 en o t ev rec r Me Fr Gap(or_intror Below)
(YiD0 msg 32 en o ev rec Me Fr Gap(or_intror Below)t r Writers Init Run Flow)_ Flow).
intros h At site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc h At site args Here).
- exact(YiDs msg input ctxt s0 k lower a u h o ev rec Ysg YcR site args D U P Site
(Yn _ _ _ _ _ _ R At)Body Low Below Fr Gap Here).
Qed.
End QcOi.

Module QcOj.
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
Import QbJ QbbT QUv Qhh Qb6 QT Qke QcLc QcMg QcLr QcLq QcLh QcLg QaJ Qap Qbr Quo Qsz QQ QbT Qe8 Qab Qai QjV Qao QJ QcOh QcOa QcOK QcOb QhT Qjh Qaa QN Qa2 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YiDu msg input ctxt s0 k lower(a u s o:S)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->YiDc msg a s ev ->
YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)s(YZG msg 32 s o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi4f input ctxt s0 k lower a u s o ev rec gc_m2 YgH site args
D U P Site R DRun Low M Fr Gap Here(Yi5U input ctxt s0 k lower a u s ev D U P Site R DRun Low M(YiDq msg a s ev Seed))
x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(YiDZ msg input ctxt s0 k lower a w fin b l ty val D U P
(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)
(YiDd msg a s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
pose proof Post as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&f0&i0&ca0&sender0&child&sp0&_&_&_&_&_&_&Active&_).
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T child q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiDY msg a q x child Post Active G Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&owner&sp&
Floor&Ix&Created&K&Order&Owner&Ev&Sp&SpLow&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Ya1 x en bs tx msg fence first eq_refl)as Enter.
exact(proj1(Yi8f input ctxt s0 k en z owner sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U P Body Lz Ev Sp SpLow Floor Order Addr(Yb9 x en bs tx msg fence first ca Enter Created)
(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))).
Qed.
End QcOj.

Module QcOk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbJ QYG QbfV Qef QT Qke QcLL QcMW QcMa QcMY QaJ Qbr Qsz QQ Qab QA1 Q5v Qai Qao QJ QcOK QcOd QhT Qaa QN Qa2 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma YiDv input ctxt s0 k lower(a u h o:S)ev rec bs tx msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
YN site(strlit "get_account")args ->
Yhx(before_mark gc_m1 YbB)h(YZG msg 32 h o ev rec)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Gap
(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&_)
Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split.
{ refine(Yi3x input ctxt s0 k lower a u h o ev rec gc_m1 YbB site args
Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
rewrite<-Slot.
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8F h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YrZ a u h x z gc_m1 YbB site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
exact(YiDj input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P(Yn _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix
(or_introl(Ywd bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcOk.

Module QcOl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbJ QY QT Qke QcLg QZ Qbr Qsz QQ Qbn QjV Qao QcOK QcOb QhT Qjh QXy QN Qaq Qas Qa2 QbmE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.
Lemma creation_warm_word a(s o:S)ev rec site args msg:
mapped s ->w2n rec+104<=w2n ev ->YiDc msg a s ev ->
YN site(strlit "warm_address")args ->
Yhx(before_mark gc_m2 YgH)s(YZG msg 32 s o ev rec)site(strlit "warm_address")args.
Proof.
intros M Gap(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&
Fe&Ev&Link&Tr&K&Key&I&_)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4r s o ev rec site args M Fe Gap
(Yi4q s ev bs pl rows n bo arr tx log builder msg fence first(proj1 I)Link)
Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])YVz)s site x)in Route.
assert(E:x=s).
{ destruct(YeD _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeQF _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18 en z ex(proj1 M)Body). }
pose proof(YQ2 s en _ _ _ _ _ _ _ _ _ _ _ _(proj1 I)eq_refl eq_refl eq_refl)as RM.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yj s msg 152=Word(Yx peer))in Slot.
assert(S168:Yj en ev 168=Word(Yx peer))by exact(eq_trans Link Slot).
assert(Member:List.In peer((old++fresh)++(peer::peers)))by(apply in_or_app;right;now left).
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Lo&Span&Top).
assert(Away:Yav(fun c len=>c=fence/\len=w2n first-w2n fence)peer).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ Member)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(Ygye en z ev hp peer addr rv fence(w2n first-w2n fence)M Ev
(conj(Ycf en ev 168 M Fe ltac:(lia)eq_refl)S168)Addr(proj1(proj1 Gr _ Member))Hp Lim Body
Lo Span Top(proj1(Yfg _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcOl.

Module QcOm.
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
Import Qhh QU Qke Q8J Q6A QyR QcMY Qly QaJ Qbr QaU Qkb QQ Qab Qai Qao QJ QcNR QcOh QcOi QcOj QcOO QcOk QcOl QcOa QcOK QS8 QcOb QhT Qaa QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiDw(en o:S)ev rec msg:=
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcR/\root=before_mark Ysg YcR) ->
reached YbB en branch h ->(exists child,YHE h child msg) ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx root h(YZG msg 32 h o ev rec)site(strlit "increment_nonce")args.

Theorem YiDx input ctxt s0 k lower(a u en o t:S)ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
YiDw en o ev rec msg ->
qbb o ev rec en ->evaluate(YbB,en)=(r,t) ->Yaf r ->
YZG msg 32 en o ev rec t \/YiD6 msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Nonce Init Run Flow.
pose proof Seed as(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y5C en ev bs tx msg fence first).
{ exists pl,rows,n,bo,arr,log,builder,sp;do 10(split;[assumption|]);exact Aa. }
assert(Root:Yhyu en msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Idx)Floor). }
assert(Ready:forall w,reached YbB en YgH w ->YiDc msg a w ev).
{ intros w At;exact(proj2(YiDe input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbB en branch h ->(branch=gc_col \/branch=YcR) ->
exists child,YHE h child msg).
{ intros branch h At Kind;refine(YiDb msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDd msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
refine(YiDt msg input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low M Fr Gap
(Yhyw en msg Root)_ _ Init Run Flow).
2:{ intros h At;exact(Nonce YcR h _(or_intror(conj eq_refl eq_refl))At(Contract _ _ At(or_intror eq_refl))). }
split;[|split].
- intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
exact(YiDv input ctxt s0 k lower a u en o ev rec bs tx msg fence first site args D U P Site R Body Low M Gap Sender Here).
- intros h At site f args Name Here;unfold YO4 in Name;apply bool_decide_spec in Name;subst f.
exact(Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At(Contract _ _ At(or_introl eq_refl))site args Here).
- intros w At site f args Name Here.
pose proof(path_mapped _ _ _ _ M At)as Mw.
pose proof(Yn _ _ _ _ _ _ R At)as Rw.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(creation_warm_word a w o ev rec site args msg Mw Gap(Ready w At)Here).
+apply bool_decide_spec in A;subst f.
exact(YiDr msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
+apply bool_decide_spec in B;subst f.
exact(YiDu msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
Qed.
End QcOm.

Module QcOn.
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
Import QbJ QYG Qhh Qef Qb6 QY QT Qke QEF QcLM QcMh QQA QyR QaJ QZ Qap Qsu Qsz QQ QbT Qe8 Qab Qai QJ QcNR QcOm Qaa QN Qaq QdF Qa2 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YiDy input ctxt s0 k lower(a u en o:S)ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->YiDw en o ev rec msg.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At(child&Packet)
site args Here x p ls rt r z Route(Bank&Slot)Enter Body Fl.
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
all:destruct(YiAY h x child msg Packet Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&
Owner&Active&Tables&Sender&Key&J&Floor&_);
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
exact(Yb9 x c _ _ _ _ _ _(Qb6.Ya1 x c _ _ _ _ _ eq_refl)Created));
split.
all:try solve[refine(Yi43 input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Ypa o x c ev rec eq_refl Bank));
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender;
exact(conj Tc(conj Addr(conj Kc(conj J Floor))))].
all:rewrite<-Slot;unfold Yj;
refine(proj1(Yi9H input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time)_ _);
destruct(proj1 Tables)as(hp&_&_&_&_&_&_&_&_&_&Fit&_);
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcOn.

Module QcOo.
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
Import QJj QZ1 Qhh QY QU Qke Q6A QVy QyR Qly QaJ Qap QDW QaU QQ1 Qbq Qkb Qsu QQ Qbm Qab Qai QJ Qac QcOn QcOm QcOK QcOF QS8 Qaa QN QG QkM QtX.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Definition YiDz d(e t:S)ev rec msg(r:option(result 64)):=
exists en h z w last v mid,
reached(Yff d)e YbB en/\reached YbB en YcR h/\
qbb e ev rec h/\Yl t=Yl z/\evaluate(YcR,h)=(mid,z) /\
reached YcR h YhO w/\YZG msg 32 e e ev rec w/\
evaluate(YhO,w)=(v,last) /\Yl t=Yl last/\
((v=None/\mid=Some(panSem.Return(ValWord(n2w 1))) /\exists val,r=Some(panSem.Return val)) \/
(v=r/\mid=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).

Theorem YiE0 input ctxt s0 k lower(a u e t:S)d ev rec r bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(Yff d)e YbB en ->
YJm a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152) ->
evaluate(Yff d,e)=(r,t) ->Yaf r ->
Yj t msg 32=Yj e msg 32 \/YiDz d e t ev rec msg r.
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Below Setup Sender Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YQb e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;exact(proj2(Setup t _ Early eq_refl)). }
set(en:=set_locals ls(dec_clock caller))in*.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Saved).
assert(Q:qbb e ev rec en)by exact(Ypa e pre en ev rec(eq_sym Data)(conj Banks Buffer)).
assert(Msg:Yj en msg 32=Yj e msg 32).
{ unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory en);exact Saved. }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
pose proof(fun result=>YiDx input ctxt s0 k lower a u en e mid ev rec result bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link
(YiDy input ctxt s0 k lower a u en e ev rec msg D U P Site Rh Body Low Men Fe Gap)Q)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(_&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;unfold Yj;rewrite(f_equal memory Back:memory t=memory mid);exact(eq_trans Ptr Msg).
+right;exists en,h,z,v,last,res,(Some(Exception(strlit "EvmErr")err)).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Back Zframe)(conj Rest(conj Reach
(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Back Exit)_))))))))).
destruct Cases as[(_&Bad)|(E&_)];[discriminate Bad|right;split;[exact E|split;[reflexivity|exists err;reflexivity]]].
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QVy.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;pose proof(YgV e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YQ _ _ _ _ Call Men).
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(YT9 post ev rec _ Fe Gap(proj1 Bp)Below)as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(YfAn _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact(eq_trans Ptr Msg).
+destruct Cases as[(-> &Eq)|(_&err&Bad)];[|discriminate Bad].
injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y1Z post w _ Hs Tail)as(ret& ->).
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QDW.started_skip post w ret Hs Tail);exact F. }
right;exists en,h,z,v,last,None,(Some(panSem.Return(ValWord(n2w 1)))).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach
(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Final Exit)_))))))))).
left;split;[reflexivity|split;[reflexivity|exists ret;reflexivity]].
Qed.
End QcOo.

Module QcOp.
Import SourceSemantics Parameters SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh Qbeg QkY QY QT QU QIG QcLV QyR Qan QaJ Qap Qaj Qkb Qsu QQ Qe8 QFn Qab Qai QJ Qac Qag Qaa QN QdF QG QC7 QcLW Qaq QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiE1 msg input ctxt s0 k lower(a u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a Yge s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
Yi4U s msg ->Ya s(strlit "kind")(n2w 2) ->
(forall m,Ya s(strlit "cm")m ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m)) ->
evaluate(Yge,s)=(None,z) ->Yj z msg 32=Yj s msg 32.
Proof.
intros D start U P Root Rd Body Cut M
(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Kind Sp Pre.
pose proof(proj1(YiAW bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Rd Body Cut M T J Floor Cm Cell K Kind(Sp m Cm)Pre))as Words.
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound&_).
pose proof(w2n_lt hp);unfold Yj;apply Words;unfold YB;rewrite Yq by lia;lia.
Qed.

Lemma YiE2 msg input ctxt s0 k lower(a u w last:S)ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped w ->
Yvu w msg ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
Yj last msg 32=Yj w msg 32.
Proof.
intros D start U P Root Rd Body Cut Mw
(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&
T&J&Floor&Cm&Cell&K&_&_&_&_&_&Sp&_)Run.
assert(Seed:Yi4U w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4V msg w last ex(proj1 Mw)Seed Run)as(s&z& (Ready&Kind&Name) &At&Frame&Pre&Data).
assert(Sp0:forall x,Ya s(strlit "cm")x ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord x)).
{ intros x H;unfold Ya in H;rewrite Name,Cm in H;injection H as<-.
rewrite(f_equal globals Frame:globals s=globals w);exact Sp. }
pose proof(YiE1 msg input ctxt s0 k lower a u s z D U P Root(Yn _ _ _ _ _ _ Rd At)
Body Cut(path_mapped _ _ _ _ Mw At)Ready Kind Sp0 Pre)as Saved.
unfold Yj in Saved|-*;rewrite(f_equal fst Data:memory last=memory z),Saved,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
End QcOp.

Module QcOq.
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
Import QJj Qhh QY QT QU Qke QbEV Q6A QyR QeZ Qb3 Qly QaJ Qap Qf5 Qaj Qbq Qkb QQ Qbm Qab Qai QaE QJ Qac Qag QcOg QcOQ QcOo QwE QcOp QcOK QcOF QS8 Qiu Qaa QN QG Qat Qgy QtX.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Definition YiE3 d(e t:S)ev rec msg:=
exists h z w last,reached(Yff d)e YcR h/\qbb e ev rec h/\Yl t=Yl z/\
evaluate(YcR,h)=(Some(panSem.Return(ValWord(n2w 1))),z) /\reached YcR h YhO w/\
YZG msg 32 e e ev rec w/\evaluate(YhO,w)=(None,last) /\Yl t=Yl last.

Lemma YiE4 input ctxt s0 k lower(a u:S)op ev rec bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->
w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall(d:bool)e,op=(if d then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec/\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(Yff d)e YbB en ->
YJm a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152) /\
(YiE3 d e u ev rec msg ->Yj u msg 32=Yj a msg 32)) ->
Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Below Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Yff d)by(rewrite Kind;destruct d;reflexivity).
pose proof(YiO YA a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 a(n2w op))=Yi)by exact(proj1 M).
destruct(YT9 a ev rec _ Fe Gap Sx Below)as(_&Hand&_).
destruct(YaN YI YA a)as(kk&W).
destruct(Yhj a u(n2w op)kk(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfZr _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&Normal).
assert(Back:Yl(set_locals(locals a)z)=Yl t')by exact HEnd.
destruct(YiE0 input ctxt s0 k lower a _ h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH)Fe Gap Below Setup Sender HRun Logic.I)
as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw&Start&Test&End&Cases)].
+unfold Yj in Eq|-*;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t'),Eq,
(f_equal(@memory 64 _)En:memory h=memory a);reflexivity.
+destruct Cases as[(-> & -> &_)|(_&_&err&Bad)];[|discriminate Bad].
apply Normal;exists b,y,w,last.
exact(conj(Yn _ _ _ _ _ _ Path At)(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(YfZs _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiDH input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)
as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&_).
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yj z msg 32=Yj a msg 32).
{ change(Yj(Yl z)msg 32=Yj(Yl a)msg 32);change(Yl h=Yl a)in En;rewrite HEnd,<-En.
destruct(YiE0 input ctxt s0 k lower a u h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
Mh Fe Gap Below Setup Sender HRun eq_refl)
as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw& (Bank&Saved) &Test&End&Cases)].
- exact Eq.
- destruct Cases as[(_&_&val&Bad)|(-> & -> &_)];[discriminate Bad|].
destruct(Sender en Path)as(Seed&ca&Arg&Key&Link).
pose proof(Yn _ _ _ _ _ _ AtH Path)as R.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ R At)Bw)as Visit.
pose proof(YiDp input ctxt s0 k lower a u en b w y ev rec _ bs tx msg fence first ca
D U P Root R Call Low(path_mapped _ _ _ _ Mh Path)Gap Seed Arg Key Link At(proj1(proj1 Bh))Bw Hit
(or_intror(ex_intro _ exn eq_refl)))as Rows.
rewrite End;exact(eq_trans(YiE2 msg input ctxt s0 k lower a u w last exn
D U P Root Visit Call Low(path_mapped _ _ _ _ M Visit)Rows Test)Saved). }
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yer t' z ev rec MGz St)as Sz.
pose proof(YQ _(Ya0 a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOq.

Module QcOr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjj BBCopy Qac Qdg QY Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QO5 QcO QbB Qa4 QQ QbT QaL Qjo Qab Qai QaE QJ Qaa QN QAu QG Qat Qav.
Import QcOP QcOR QwE Qk0 QC7 QcNR QcN1 QyR QcLQ QcOV QcOW QcOZ QtX Qkb Qid Qb8 QcA Qan QgL Qef QcOf QcOq QS8 QcMx QaI Qly Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma YiE5 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YAv start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->
w2n rec+104<=w2n ev ->Y8 a ->
forall bs pl rows n bo arr tx log builder msg fence first,
YlU bs pl rows n bo arr tx log builder msg fence first a ->
YdR a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->Ybg a ev msg ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena
bs pl rows n bo arr tx log builder msg fence first Active Ix Target Links Journal Floor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).

pose proof(YiDF input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
destruct(Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)
as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&Ix0&_&_&_&Fields&Rows).
pose proof(proj1 Ix0)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof(proj1 Ix)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
fold a in Ts0;rewrite Ts in Ts0;injection Ts0 as<-.
assert(Link:Yj a ev 168=Yj a msg 152).
{ rewrite !Ybp,(proj1 Links);reflexivity. }
pose proof(Yi92 a ev rec msg bs pl rows n bo arr tx log builder msg fence first Active Ex Link)as Init.
assert(Root:Yhyu a msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Ix)Floor)).
refine(YiE4 input ctxt s0 k lower a u(w2n op)ev rec bs tx msg fence first D U P Site Body Low Lop Fa Fr Gap Ex
(Yhyw a msg Root)_).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(Yn _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
destruct(YiDn input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows d e Handler Ea)as(Setup&Sender).
split;[exact Setup|split;[exact Sender|]].
intros(h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yj e msg 32=Yj a msg 32)by(unfold Yj;now rewrite Mem).
pose proof(Yn _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiAc a u anchor ->Yvu w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiAb anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Contract:YiAc a u msg).
{ exact(YiDo input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows). }
assert(Start:YiDC false(Some msg)a u ev rec).
{ exists w,mid;split.
{ intros other Eq;injection Eq as<-;exact(conj(Row msg Contract)(eq_trans Slot Ptr)). }
split;[intro Bad;discriminate Bad|].
refine(conj(Yn _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(Yn _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiDP false(Some msg)input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiDS false(Some msg)a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(proj2(YiDW false(Some msg)input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume))msg eq_refl).
Qed.
End QcOr.

Module QcOs.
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
Import Qxg QeE QT Qah Qb3 QSs QQ Qai Qcz QJ Qag QN QkE QG Qav.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition YiE6(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")|_=>false end.

Lemma YiE7(start s:S)lower:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_get_account)s ->lower<=clock s ->Y8 s.
Proof.
intros M B U P Site Time.
refine(YkR YiE6 start s(Yh guestFn_get_account)lower
_ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.

Lemma YiE8 {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(YeA op,h)=(None,pre) ->
FLOOKUP(globals pre)(strlit "journal")=FLOOKUP(globals h)(strlit "journal").
Proof.
intros Op M Run.
refine(Yap _ _(proj2(proj1 journal_globals_fixed)) (YeA op,h) (proj1 M)_ _ _ Run).
destruct Op as[->| ->];vm_compute;reflexivity.
Qed.

Local Opaque evaluate guestAst Yi.

Lemma YiE9(s t pre:S)ev rec rv:
mapped s ->Y8 s ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->
Yy pre=Yy t ->Yay pre ev rec ->w2n rec+104<=w2n ev ->
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n ev.
Proof.
intros M(hp&fp&sp& (_&_&Sp) &_)Run Data Ex Gap.
destruct(YeV pre ev rec Ex)as(p0&Ptr&_&Cap).
rewrite(f_equal snd Data:globals pre=globals t)in Ptr.
pose proof(YKC s t sp rv M Sp Run)as Eq.
change(FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp))in Eq.
rewrite Eq in Ptr;injection Ptr as<-.
exists sp;split;[exact Sp|lia].
Qed.
End QcOs.

Module QcOt.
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
Import Qbg Qxg QPx QjP QT QbIl Qsz QaN QQ QbT Qa7b Qab Qao QJ Qag QN Qam.
Open Scope N_scope.
Import ListNotations.

Lemma YiEA op:(op=241 \/op=242) ->
exists sh args tail,prefix_target sender_site[] (YeA op)=
Some(DecCall(strlit "sender")sh(strlit "get_account")args tail) /\
arithmetic_read_only(arithmetic_reader 12)tail=true.
Proof.
intros[->| ->];match goal with|- context[prefix_target sender_site nil(YeA ?op)] =>
let t:=eval vm_compute in(prefix_target sender_site nil(YeA op))in
lazymatch t with Some(DecCall _ ?sh _ ?args ?tail) =>exists sh,args,tail;split;vm_compute;reflexivity end end.
Qed.
Local Opaque evaluate guestAst Yi.

Lemma YiEB {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(YeA op,h)=(None,pre) ->
exists site x args ls rt rv z,
reached(YeA op)h site x/\sender_site site=true/\YN site(strlit "get_account")args/\
QJ.entry_call x(strlit "get_account")args(Yh guestFn_get_account)ls rt/\
evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\
Yy pre=Yy z/\memaddrs pre=memaddrs z/\be pre=be z/\clock pre<=clock z.
Proof.
intros Op M Run.
destruct(YiEA op Op)as(sh&args&tail&Target&Read).
destruct(YbAT _ _ _ _ Target _ _ _ _(reached_root _ h)Run)as(x&last&Path&At&_&Whole).
destruct(YjO _ _ _ _ _ Path _ _ Whole)as(fin&Back&Frame).
rewrite Run in Back;injection Back as<-.
destruct(YflU _ _ _ _ _ _ _ Whole)as(b&ls&rt&rv&z&next&Entry&Call&Edge&Tail&Exit).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Entry as(vs&_&Lookup&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))as Mt.
pose proof(Ydk _(YbQ 12)_ Read _ _ _(proj1 Mt)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
pose proof(reached_child _ _ _ _ _ _ At(YNe x(DecCall(strlit "sender")sh(strlit "get_account")args tail) (strlit "get_account")args _ ls rt(conj eq_refl eq_refl)Entry))as Hit.
exists(DecCall(strlit "sender")sh(strlit "get_account")args tail),x,args,ls,rt,rv,z;refine(conj At(conj eq_refl(conj(conj eq_refl eq_refl)(conj Entry(conj Call _))))).
subst last.
refine(conj(eq_trans(f_equal(@Yy F)Frame)Data)(conj(eq_trans(f_equal(@memaddrs 64 F)Frame)D)
(conj(eq_trans(f_equal(@be 64 F)Frame)B)_))).
exact(Ya6 _ _ _ _ _ _ _ _ Hit Run Call).
Qed.
End QcOt.

Module QcOu.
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
Import Qjl Qef QT QU QcLx Qan Qap QgL Qa8 QcMI QZs QVg Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiEC input ctxt s0 k lower(s t:S)ev bs pl rows n bo arr tx log builder msg fence first addr ret sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YH ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->
YYk s t ev bs tx msg fence first/\YdR t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site U P Run Time Fr Sp Cap Floor Arg Key Ix Order.
assert(Phase:YGd true s tx addr).
{ destruct(Ywd bs tx msg fence first s addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(YfZ s bs tx addr(proj2(proj2 Ix))(Yi5V s bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

assert(High:forall q,w2n ev+280<=w2n q ->memory t q=memory s q).
{ intros q H;destruct Fr as(Lo&_);change(scratchStart<=w2n ev)in Lo.
exact(YIF input ctxt s0 k s t ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D Site(proj1 Ix)addr Phase Arg Sp ltac:(lia)ltac:(lia)U P Run Time). }
destruct(Yi61 input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret
D Site U P Ix Arg Key Floor Order Run Time)as(Move&Post&Cells&_).
refine(conj(conj(conj(Cells 32 ltac:(lia))High)_)Post).
intros owns R;exists owns;exact(conj(Move owns R)(fun _ _ X=>X)).
Qed.
End QcOu.

Module QcOv.
Import QcOJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg Qxg QxQ QyK QY QT QZ Qap QbU Qf5 QT3 QD5 Qbq QqH QbNF QRo QpW Qyx QQ QjE QeF Qab Q3O Qao QJ Qbw QcOF QN QG Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Definition YiED op:=if(op=?241)%N then YNc else cc_bnd.

Lemma YiEE base off(start e y o:state 64 HostMemory.HostMemory)op ev rec r:
(op=241 \/op=242) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh(Yaz op))e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YN site f args ->
YcE(YeA op)e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(YeA op,e)=(r,y) ->YaW r ->
launch_cell o ev rec base off y.
Proof.
intros Op Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yj3 Ypt(effect_function(YiED op)5)(YeA op)=true)
by(destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked]).
refine(YiCb base off start e y o _ ev rec r YbX _ Check Cs Root M Fe Gap Loc _ _ Ie Run Flow).
{ intros site f args _ W;exact(Writers site f args(or_introl W)). }
intros site f args B FalseBase Here.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/
op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YNc f=true)in B||change(cc_bnd f=true)in B;
unfold YNc,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;
repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
-
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_is_zero")Az _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
-
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_lt")Al _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].

- exact(Writers site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
- exact(Writers site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
- intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(Yfz7 _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YGl(set_locals ls(dec_clock x))z ev _ YbNy r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I;apply(YiCm ev base off i Fe Loc);cbn in I;intuition lia.
Qed.
End QcOv.

Module QcOw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qef QPx QxQ Qb8 QY QT Qb3 QaJ Qap QbU QaF Qf5 QbM Qbq Qrk QRo QpW QQ QjE Q0U QcNx QcM8 QcMA Q7X QcNy QZs Qai Qao QJ Qbw Qac Qag QcNv QcOv Qaa QaI QN QG Qd8 QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QcOF QVp QaU.
Definition YiEF {F}(e:state 64 F)op ev rec base off site f args:=
forall x p ls rt r z,reached(YeA op)e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z base off=Yj x base off.

Lemma YiEG(e o:S)op ev rec base off site f args:
YH ev ->
((base=ev/\off=112) \/(o=e/\YiEF e op ev rec base off site f args)) ->
YiBp(YeA op)e o ev rec site f args ->
YcE(YeA op)e(launch_cell o ev rec base off)site f args.
Proof.
intros Fr[(-> & ->)|(-> &WordKeep)]W.
- exact(YiBr _ _ _ _ _ _ _ _ Fr W).
- intros x p ls rt r z At(Ix&Slot)Enter Body Fl.
exact(conj(proj1(W x p ls rt r z At Ix Enter Body Fl))
(eq_trans(WordKeep x p ls rt r z At Ix Enter Body Fl)Slot)).
Qed.

Lemma YiEH(o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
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
((base=ev/\off=112) \/(o=e/\YiEF e op ev rec base off site f args)) ->
YcE(YeA op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply YiEG;[exact Fr|exact Mode|]. exact(YiBy input ctxt s0 k lower a u e o ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>Yi6l input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply YiEG;[exact Fr|exact Mode|]. exact(YiC0 input ctxt s0 k lower a u e o ev rec YbX _ site args D U P Site Rl Body Low Fr Gap Here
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
- destruct Mode as[(-> & ->)|(-> &WordKeep)].
+exact(YiBx o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+intros x p ls rt r z At(Ix&Slot)Enter Run Fl.
exact(conj(Yi6a input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl)
(eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply YiEG;[exact Fr|exact Mode|].
exact(YiBu o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.

Lemma YiEI base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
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
evaluate(YeA op,e)=(r,pre) ->YaW r ->
YQD ev base off ->
(forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YN site f args ->
(base=ev/\off=112) \/YiEF e op ev rec base off site f args) ->
rjbL e ev rec pre/\Yj pre base off=Yj a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yy e=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Fe).
pose proof(Yer a e ev rec Data Ex)as Se.
pose proof(Yen a e ev Data Pb)as Be.
assert(Ae:Y8 e)by(unfold Y8,YaL in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yj e base off=Yj a base off)by(unfold Yj;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite<-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YiEE base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(Yn _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(YiEH e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.

Lemma YiEJ input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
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
evaluate(YeA op,e)=(r,pre) ->YaW r ->
rjbL e ev rec pre/\Yj pre ev 112=Yj a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(YiEI ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow
(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QcOw.

Module QcOx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qef QxQ Qb8 QT Qau Qb3 QaJ Qap QaF Qf5 QbM Qaj QgL Quo Qrk Qsz QQ Qab Q0U QcMI QcOs Q7X QcMJ QZs QcOt QcOu Qai QJ Qac QcOw Qaa QaI QN QG QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiEK input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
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
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
evaluate(YeA op,e)=(None,pre) ->
YYk a pre ev bs tx msg fence first/\
YdR pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YiEB op e pre Op Me Prefix)as(site&x&args&ls&rt&rv&z&At&Yes&Here&En&Run&Data&Dom&Byte&_).
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7w input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YrZ a u e x z YbX _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz&Rp).
pose proof(Yn _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5X op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt
Op Me Fr Ev At Yes Here En Ix
(YKf op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a x addr Reg Key)))
as(addr&Key&Arg).
set(c:=set_locals ls(dec_clock x))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YiE7 start c lower M(Yae _ _ _ D)U P Hit
(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(YiEJ input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack&_) &_) &_).
destruct(YiE9 c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp&Sp&Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Ylm bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YiEC input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp
D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(Yfo x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass&Tz).
split.
- exact(YHi a x pre ev bs tx msg fence first(conj Keep Reg)
(YHi x c pre ev bs tx msg fence first Enter
(YHi c z pre ev bs tx msg fence first Pass(Yi7N z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(Yim z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YiE8 op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End QcOx.

Module QOO.
Import QdF QgL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qef Qb8 QT Qb3 Qan QaJ Qap Qf5 QbM Qaj Qrk QQ Qab QZs QcOx Qai QJ Qac QbfC Qaa QaI QN QG QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiEL input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
Ybu pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgjH h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YiEK input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells&Reg) & (R&_&Reads) &Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b&p&r&n' &bo' &ar&tx' &lg&tag&m&f&j&R' &_&Order&Linked).
assert(Tables:Ybu pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct R' as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts' &_).
rewrite Ts in Ts';injection Ts' as<-.
exact(conj R(conj Reads(conj Order Linked))). }
destruct(YKf 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first a pre addr Reg Key))
as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QOO.

Module QcOy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 Qd4.
Import Qbg QmC QqS PlacedSites Qui Qrw Qsy Qgl QeV QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss Qe8 Qon QsM QsQ QsU Qum Qh2 Qhw Qr5 Qtb.
Import QmZ SiteEm QrI Qax.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition stmark(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _|panLang.Store32 _ _=>true|_=>false end.
Definition YiEM:=map strlit["alloc";"heap_release";"trap_with"].
Definition sf(f:funname):bool:=memb f YiEM.
End QcOy.

Module QcOz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Import panSem.
Import QiA Qoa QcH Qe2 QOQ Q75 QdP QG QhT QpP Qbh.
Import Qxw QRM QQz QGX QMu QPh QEz Qbw Qbq QaU QaF QbF QU QN QT Qaf Qab QQ Qoy QdB QaC QkU QY QaJ ProtectedGlobal QP1 QoA Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ Qa2 Q6n Qaa Q8R Qpt QjB QaP Q5R QzP.
Import lemmas.
Import QT QN QU Qbm QdQ Qi3 Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW.
Import extra.
Import QbAX Q78 Q9e Qnf Qh7 QMu QhT QRb Qqx Qox Qd9.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW Qrw Qqg QcD QbK QQ5 Q29 QwB QrI QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ QtB Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import QaG Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD Qbz QcA Qc0 Qxx ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT QBF Qbi Qde Qcn QrV Qau.



Import Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQl QbQn Q29 QAY QuU Qnm Qab Qae QaJ QZ Qdn QbC QbB Qcm Qa4 Qaj QpG Qqc Qah Qce QkB Qaa QaL QbP QbY QQa QyA Qba QaJs Qjv QaF Qbn Qai QlQ QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU Qap QxI Qam QxO Qgu Qag QQ QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QjB QCI QadJ QaU Qji QbI QaX Qbe Qay QY Qdh Qac Qak Qcx QaD QbL QeZ Qd1 QnV Qjo Qc4 QiN Qep QJ QN QG Qps Qy8 Qb4 Qat QaE QT Qaf QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe.
Import ffi.
Import QY6 QlH QqE Qwe Qkw QBF QaMd QbQo QN5 QWN Qbi QqA QyU QjB Qzu Qcx QHh QwW QtB Qj6 QcO Qcm QbQW Qrw Qbei.
Import Qaf ProtectedGlobal.
Import Qig QbD Qdt QcK QY QsK QoV QcZ QkY QaK Qt6 Qe5 QiS Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ.
Import QNk Qll Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qt7 QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP QD8 QeV QVz QaAM Qa9U QxS Qa57 Qtw QcD Qgw QdL QaAS QIu QI8 QVu Qk4 QbQV Qa0 Q0m QL6 Qbej Qbek QwT.
Import QmZ SiteEm QrI Qax.
Import QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qag.

Import QaU Qce Qah Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QbY Qo0 Qex Qbc QakD Qa1 QbLS QvX Q6I QcX QjK Qac Qel QdZ QDz Qa2 Qrj Qxx Qm0 QRa QP6 Qa6G Qli QlY QaN QaD QJ Qh6 QS5 Qdl QU QlM Qh1 QN QT QaZ Qay QaP Qc5 Q5L QcS QdU Qaw Qx3.
Import Qci Qbel EndsPush QcOy QOe QbQZ QbQY QbQU Qa6J Qbu QAY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition fd_if:=match Yd4 with Seq a _=>a|_=>panLang.Skip end.
Definition YiEN:=match Yd4 with Seq _ b=>b|_=>panLang.Skip end.
Definition YiEO:=match fd_if with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YiEP:=match fd_if with If _ a _=>a|_=>panLang.Skip end.
Definition fd_msg:=match fd_if with If _ _ b=>b|_=>panLang.Skip end.
Definition YiEQ:=match fd_msg with Seq a _=>a|_=>panLang.Skip end.
Example fd_shapes:Yd4=Seq fd_if YiEN/\fd_if=If YiEO YiEP fd_msg/\fd_msg=Seq YiEQ Yr9.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example fd_ends:ends_push YiEP=true/\ends_push YiEQ=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Definition sfm(f:funname):bool:=memb f[strlit "min"].
Example sfm_table:forallb(YaG stmark sfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiER {F}(x z:state 64 F)args p ls rt r a:code x=Yi ->
QJ.entry_call x(strlit "min")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->memory z a=memory x a.
Proof.
intros C En Run;pose proof(entry_body x _ _ p ls rt C En)as ->.
pose proof(Yeq _ _ sfm_table _ _ _ _ _ _ C En eq_refl)as Xb.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
assert(Sep:YeW(bodyof(strlit "min"))(set_locals ls(dec_clock x))a).
{ split.
- intros e value s dst v R;pose proof(YaT stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N.
- intros e value s dst R;pose proof(YaT stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N. }
exact(YgR _ _ a Ce Sep(bodyof(strlit "min"),set_locals ls(dec_clock x))(reached_root _ _)ltac:(vm_compute;reflexivity)r z Run).
Qed.

 
Lemma YiES(fin m w:state 64 HostMemory.HostMemory)child rec parent prev:
YEK fin child rec parent prev ->
lreach(Yh guestFn_finish_child)fin Yr9 m ->evaluate(Yr9,m)=(None,w) ->
memory w(parent+n2w 16)%w=memory m(parent+n2w 16)%w.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)P E.
pose proof(path_mapped _ _ _ _ H1(Yac _ _ _ _ P))as Mm.
rewrite cc_eq in E,P.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock m=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock m)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
set(c:=set_var(strlit "actual")val(set_locals(locals m)z))in*.
destruct(evaluate(_,c))as[r' last]eqn:Body in E;injection E as -> <-.
assert(En:QJ.entry_call m(strlit "min")[Var Local(strlit "out_size");YkV 128]b ls rt)by exact(ex_intro _ vs(conj A(conj L Ck))).
assert(Kc:memory c(parent+n2w 16)%w=memory m(parent+n2w 16)%w)by exact(YiER m z _ b ls rt _ _(proj1 Mm)En Run).
pose proof(lrs _ _ _ _ _ _ P(l_cont _ _ _ _ _ m b ls rt val z En Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)])))as Pc.
change(memory last(parent+n2w 16)%w=memory m(parent+n2w 16)%w);rewrite<-Kc.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(eval c _)as[[[g]| | ]|]eqn:G;try discriminate Body.
pose proof(lrs _ _ _ _ _ _ Pc(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,Body.
- destruct(YgiQ c last _ _ Body)as(vs2&b2&ls2&rt2&v2&u2&A2&L2&Ck2&Run2& ->).
assert(Cc:code c=Yi)by(unfold c;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mm))).
assert(En2:QJ.entry_call c(strlit "memcpy")_ b2 ls2 rt2)by exact(ex_intro _ vs2(conj A2(conj L2 Ck2))).
destruct(Yg8z c _ b2 ls2 rt2 Cc En2)as(d&src&n&Av).
destruct(Yg91 fin c copy_call _ rec parent prev fp H1 H3 H4 H7 H25 H26 H27 H28 H29 H9 H30 Pb ltac:(split;reflexivity)d src n Av)as(Bd&Nb&Db).
change(memory u2(parent+n2w 16)%w=memory c(parent+n2w 16)%w).
apply(Yg8p c u2 _ b2 ls2 rt2 _ prev prev d src n Cc En2 Av Nb Db Run2).
destruct H7 as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia.
- rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;reflexivity.
Qed.

 
Theorem YiET(fin ds w:state 64 HostMemory.HostMemory)child rec parent prev:
YEK fin child rec parent prev ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8) ->
lreach(Yh guestFn_finish_child)fin fd_if ds ->evaluate(fd_if,ds)=(None,w) ->
exists sp cap,Yj fin parent 16=panSem.Word sp/\Yj fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\
Yj w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr P E.
destruct(YgiR fin child rec parent prev EF Cr)as(sp&cap&S&C&Room&Site).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
destruct fd_shapes as(_&Fi&Fm).
rewrite Fi in P,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval ds YiEO)as[[[g]| | ]|]eqn:G;try discriminate E.
pose proof(lrs _ _ _ _ _ _ P(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,E.
- exact(YgiN _ fin parent sp Site(YiEP,ds)Pb(proj1 fd_ends)w E).
- rewrite Fm in Pb,E.
destruct(Ya4 _ _ _ _ E)as(m1&Ea&Ec).
pose proof(YgiN _ fin parent sp Site(YiEQ,ds)(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))(proj2 fd_ends)m1 Ea)as Hm.
pose proof(lrs _ _ _ _ _ _ Pb(l_seqr _ _ _ _ Ea))as Pc.
unfold Yj in*;rewrite(YiES fin m1 w child rec parent prev EF Pc Ec);exact Hm.
Qed.
End QcOz.

Module QcP0.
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
Import QNk Qll QFo QvU QQ Qav Qae.
Import Parameters.
Import Qdy QjW QV7.

Import Qxp QLT QvX Qr4.
Definition YiEU:prog 64:=Seq(Call(Some(None,None))(strlit "pc_add")[Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition YiEV:=Y1P(strlit "scratch_release")(Yb5N(local_mark(strlit "child_mark"))).
Definition YiEW:=Y1P(strlit "frame_mem_release")(Yb5N(local_mark(strlit "child_mem_mark"))).
Example finish_arena_code:Yi0=Seq YiEV(Seq YiEW YiEU).
Proof. reflexivity. Qed.
End QcP0.

Module QcP1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QbJ QaF QJ Qaf QN QT QP1 QoA Qap QZ QbU QQ ProtectedGlobal Qah Qe8 QdW QcR Qbg Qag QeA Qeu QfF QiA QvN Qnf QRb Qdv Qce Qa2 Qao Qaa Qbw QbX QlW QaU QY Qxp.
Import panSem.
Import QiA Qoa QcH Qe2 QOQ Q75 QdP QG QhT QpP Qbh.
Import Qxw QRM QQz QGX QMu QPh QEz Qbw Qbq QaU QaF QbF QU QN QT Qaf Qab QQ Qoy QdB QaC QkU QY QaJ ProtectedGlobal QP1 QoA Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ Qa2 Q6n Qaa Q8R Qpt QjB QaP Q5R QzP.
Import lemmas.
Import QT QN QU Qbm QdQ Qi3 Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import alist.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW.
Import extra.
Import QbAX Q78 Q9e Qnf Qh7 QMu QhT QRb Qqx Qox Qd9.

Import QbQS QQF Qzj QPh Qxp QAA.


Import QOe QSR Qa2 QC0 Qel QDz QdZ Qpt QjB Qrj Qxx Qm0 QyU QBj QY QpO Qap QaF Qao Qd4 Qeo QQ Qcg QbF Qad QN QT QJ Qpe QU Qab Qaa QcX Qbz Qd8 Qac Qag Qdv Qah Qay QlW Qrw Qqg QcD QbK QQ5 Q29 QwB QrI QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QaC QJI QBM QFG QKp QFg QBn QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qci Qmy Qar QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QaA QbG Qcl Qbs Qbj QaR Qb9 Qcp QLV QJG Qbo QfV QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QaH QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw QkU Qxw QRM Q7x QSD QQz Qbw QcR QdP Qe2 QOQ QtB Qbp Qhz QGi QBl QkD Q5G Qkr Qgl Qeo QGX QdL QbU Qbm QdQ Qi3 Qjq.


Import QaG Qgv Qll Qa3 QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f QeX Qx0 QakU QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL QdZ Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 QvX QpO Qa2 QbQD Qbz QcA Qc0 Qxx ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH Qr7 Qax QQe QdO QQI QhE QAR.

Import QDO Qeu QfF QdT QBF Qbi Qde Qcn QrV Qau.



Import Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQl QbQn Q29 QAY QuU Qnm Qab Qae QaJ QZ Qdn QbC QbB Qcm Qa4 Qaj QpG Qqc Qah Qce QkB Qaa QaL QbP QbY QQa QyA Qba QaJs Qjv QaF Qbn Qai QlQ QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QdU Qap QxI Qam QxO Qgu Qag QQ QEW QOa QbF.

Import Qpt QcZ Qbu QbX Qrg QDk Qkn QSx QjB QCI QadJ QaU Qji QbI QaX Qbe Qay QY Qdh Qac Qak Qcx QaD QbL QeZ Qd1 QnV Qjo Qc4 QiN Qep QJ QN QG Qps Qy8 Qb4 Qat QaE QT Qaf QoR QLZ Qa0 QaY Qix QNZ QmT Qh0 QhB QIe.
Import ffi.
Import QY6 QlH QqE Qwe Qkw QBF QaMd QbQo QN5 QWN Qbi QyU Qzu QHh QwW QtB Qj6 QcO Qcm QbQW Qrw Qbei.

Import QbD QsK QoV Qt6 QiS Qzt QeY Qvk.
Import MessageFields.
Import QNk Qll Qnu QVi QdG Qdh Qt7 QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP QD8 QeV QVz QaAM Qa9U QxS Qa57 Qtw QcD Qgw QdL QaAS QIu QI8 QVu Qk4 QbQV Q0m QL6 Qbej Qbek QwT.
Import QmZ SiteEm QrI.
Import QdO Qbl Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB.

Import QaU Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU Qc0 Qjv Qbn QbY Qo0 Qex Qbc QakD QbLS Q6I QcX Qac Qel QdZ QDz Qrj Qxx QRa QP6 Qa6G Qli QlY QaN Qh6 QS5 QlM Qh1 Qc5 Q5L QcS QdU Qx3.
Import Qci Qbel EndsPush QcOy QOe QbQZ QbQY QbQU Qa6J QAY.
Import Qpr Qa3 QkY Qgu QbZ Qmp Qd9 Qah Qaf QAm Qwg Qyl.
Import Qaa Quh QlI Qdv QoO Qox QqJ Qyq QDM Qda Qnc QbF QrR Qcs Qax QAD QEB QDN QER Qgp QD3 QcA Qdt QcH ProtectedGlobal QAH.
Import Qmi Qmr Qkh QkS QcK QT QN Qk2 QqA QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg QLz QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY Qim Qhq Qig QaP QfU Qap QcZ Qce QCI Qpe Qph Qbu QbX Qrg QJ Qay Qcx Qm0 Q57 Qag QbQl QB3 QjB QbQm Qk8 Qa2 QbQn QSx Qpt QkB QZ QFo QvU.

Import Qav Qae Qdy QjW QV7.

Import Qxp QLT QvX Qr4 QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN Qit QZP QaD Qhm Qqb.

Import QN QT Qg1 Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Qa0X Q8i Qa0Z QZ QfR QbL Qa0K Qa6 Qwl Qag QcD Qa0M Q3M QU5 Qa0e Qa0g QfU Qa0J QoV Qa0N Qa0O QaK QaG QaZ Qav Qim Qe5 Qaw.
Import GasLimit.
Import Qak QD1 Qat QaE QiZ Qah QlN QdG Qpt QB3 QcA Qbz QcOz QL0 QcP0 QxS Qce QQ5 Qxp QvX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition cr_ev:=match YLo with Seq a _=>a|_=>panLang.Skip end.
Definition cr_cur:=match YLo with Seq _(Seq b _)=>b|_=>panLang.Skip end.
Example cr_shape:YLo=Seq cr_ev(Seq cr_cur Yd4) /\cr_ev=Assign Global(strlit "ev")(Var Local(strlit "parent")) /\
exists e,cr_cur=Assign Global(strlit "cur_cont")e.
Proof. vm_compute;split;[reflexivity|split;[reflexivity|eexists;reflexivity]]. Qed.
Example fh_checks:no_return cr_ev=true/\no_return cr_cur=true/\no_return fd_if=true/\keeps_key(strlit "ev")YmA fd_if=true/\YiEN=Yi0.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YiEX {F}(w t:state 64 F)rv parent:
code w=Yi ->FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent) ->
evaluate(YiEN,w)=(Some(panSem.Return rv),t) ->memory t(parent+n2w 16)%w=memory w(parent+n2w 16)%w.
Proof.
intros C Ev E.
destruct fh_checks as(_&_&_&_&Tl);rewrite Tl,finish_arena_code in E.
destruct(Ydq _ _ _ _ _(Ymh YiEV eq_refl)E)as(u&S&Next).
destruct(Ydq _ _ _ _ _(Ymh YiEW eq_refl)Next)as(v&Fc&Tail).
destruct(Yb5L(strlit "scratch_release")(strlit "scratch_ptr")(Yb5N(local_mark(strlit "child_mark")))w u ltac:(vm_compute;reflexivity)C S)as(m1&_&G1&M1&_).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C).
destruct(Yb5L(strlit "frame_mem_release")(strlit "frame_mem_ptr")(Yb5N(local_mark(strlit "child_mem_mark")))u v ltac:(vm_compute;reflexivity)Cu Fc)as(m2&_&G2&M2&_).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Fc)Cu).
unfold YiEU in Tail.
destruct(Yql _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&value&z&Ar&Lr&Cr&Er).
assert(Lp:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lr;rewrite Cv,Lp in Lr;destruct(_&&_)%bool in Lr;[injection Lr as<- _ _|discriminate Lr].
assert(Evv:FLOOKUP(globals(set_locals ls(dec_clock v)))(strlit "ev")=Some(ValWord parent)).
{ change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord parent));rewrite G2,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|].
rewrite G1,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Ev]. }
destruct(YaT1 _ z parent value 16 ltac:(vm_compute;reflexivity)ltac:(discriminate)Evv Cr)as(Mz&_).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;[injection Er as _<-|discriminate Er].
cbn[memory set_locals empty_locals];rewrite Mz;change(memory v(parent+n2w 16)%w=memory w(parent+n2w 16)%w);rewrite M2,M1;reflexivity.
Qed.

 
Theorem YiEY(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:
YEK fin child rec parent prev ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8) ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
exists sp cap,Yj fin parent 16=panSem.Word sp/\Yj fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\
Yj t parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr Run.
pose proof EF as(rd' &cp' &hp' &ew' &b' &sp' &cap' &fp' &_&M&_&Cur&_&G0&_).
destruct(Yg9t fin t rv rec parent Cur G0 Run)
as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylt(strlit "parent")Ycr eq_refl _ _ _ Pre I);exact Hp).
destruct cr_shape as(Sh&Sev& (e8&Scur)).
destruct fh_checks as(Nev&Ncur&Nif&Kif&_).
rewrite Sh in Rest,Pmid.
destruct(Ydq cr_ev _ mid _ _(fun a b x Bad=>no_return_sound(cr_ev,a)Nev _ _ Bad x eq_refl)Rest)as(a1&A1&R1).
destruct(Ydq cr_cur _ a1 _ _(fun a b x Bad=>no_return_sound(cr_cur,a)Ncur _ _ Bad x eq_refl)R1)as(ds&A2&R2).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Pmid(l_seqr _ _ _ _ A1))(l_seqr _ _ _ _ A2))as Pds.
assert(Cds:code ds=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cm)).
rewrite Sev in A1;destruct(Yfti _ _ _ _ A1)as((v1&V1&G1) &_).
cbn[eval]in V1;unfold Ya in Pm;rewrite Pm in V1;injection V1 as<-.
rewrite Scur in A2;destruct(Yfti _ _ _ _ A2)as(_&K2).
assert(Evds:FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent))by(rewrite K2 by(intro X;vm_compute in X;discriminate X);exact G1).
rewrite(proj1 fd_shapes)in R2,Pds.
destruct(Ydq fd_if YiEN ds _ _(fun a b x Bad=>no_return_sound(fd_if,a)Nif _ _ Bad x eq_refl)R2)as(w&Ei&Et).
destruct(YiET fin ds w child rec parent prev EF Cr(lrs _ _ _ _ _ _ Pds(l_seql _ _ _))Ei)as(sp&cap&S&C&Room&Hw).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
assert(Cw:code w=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Ei)Cds).
assert(Evw:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))
by(rewrite(Yap _ _(proj1 active_writer_table)(fd_if,ds)Cds Kif None w Ei);exact Evds).
unfold Yj in*;rewrite Mt,(YiEX w u rv parent Cw Evw Et);exact Hw.
Qed.
End QcP1.

Module QyF.
Import QaO QZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QuU Qnm Qix Qcx Qd1 QlQ QG QaY QJ Qab QQ QN QT QaX QY Qae Qac QbC QbB Qa4 Qbe QaF QbI Qaj Qqc Qah Qce QkB Qaa QaL Qap Qa2 Qad Qpt QjB Qd4 Qda QmT Qa0 Qpk QmO Qzj QwB Qm0 QbH QIg QbM Qk8 QbQg Qy0 QPV QEX QwT Quj QCt QbRE Qacw QlB Qpj Qw6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import asm.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Lemma YiEZ input ctxt s0 k lower head pre site fin a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->lower+1<=clock pre ->
reached QG.entry_call start driver head ->QbB.driver_prefix head pre ->Yao Yar pre=true ->
reached QG.entry_call start YV(dec_clock pre) ->
follows_route Yv3 YV(dec_clock pre)Yl0 site ->
child_run Yl0 site Qcx.finish_body fin ->
w2n Yz<=w2n a ->memory fin a=memory(dec_clock pre)a.
Proof.
intros D start(Live&Restore&_)Late H P On At Route Edge High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
assert(Fin:Yl fin=Yl site)by(inversion Edge;reflexivity).
destruct(classic(YYu(dec_clock pre)))as[Same|Dirty].
- pose proof(YdEj _ site fin(proj1 Mi)Route Fin Same)as E.
change(memory(Yl fin)a=memory(Yl(dec_clock pre))a);rewrite E;reflexivity.
- destruct(YdEi _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact Mi).
change(memory(Yl fin)a=memory(Yl(dec_clock pre))a);rewrite Fin,End,<-Mid.
change(memory ep a=memory mid a).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
+pose proof(YdzB mid ep(proj1 Mm)Zero Run)as Eq.
change(memory(Yl ep)a=memory(Yl mid)a);now rewrite Eq.
+destruct(YeE input ctxt s0 k QG.entry_call YV(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child&Ev).
pose proof(YdzC _ _ _ Route Step)as AtMid.
assert(F:YF fin child).
{ unfold YF;change(FLOOKUP(globals(Yl fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yap _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yl mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ At(YdO _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YCG mid child)by exact(YTm(dec_clock pre)mid child
(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
exact(proj1(proj2(YgOg mid ep child Mm S(Yf4B _ _ child Mid
(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))a High).
Qed.
Theorem Y0j input ctxt s0 k lower head(x:state 64 HostMemory.HostMemory)ep en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->lower+1<=clock x ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
reached QG.entry_call start YV(dec_clock x) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
(forall a,w2n Yz<=w2n a ->memory en a=memory(dec_clock x)a) /\
(forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)key=FLOOKUP(globals(dec_clock x))key).
Proof.
intros D start Layout Late H Pre On Iter Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_child _ _ _ _ _ _(YdO _ _ _ _ _ Route)Edge)as Visit.
split.
- intros a Hi;exact(YiEZ input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Hi).
- intros key Key;destruct Key as[<-|[<-|[<-|[<-|[]]]]].
+exact(Ye0J _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ye0J _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ye0J _ _(strlit "cur_cont")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ye04 _ _(strlit "ev")ltac:(left;reflexivity)(proj1 Mx)Visit).
Qed.
Theorem YiEa input ctxt s0 k lower head(x en ep:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->lower+1<=clock x ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
reached QG.entry_call start YV(dec_clock x) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached QG.entry_call start Qcx.finish_body en ->
scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
(((forall a,parent_watch parent prev a ->Yd7(w2n a)(globals(dec_clock x))))) ->
((FLOOKUP(globals(dec_clock x))(strlit "ev")=Some(ValWord child))) ->
((FLOOKUP(globals(dec_clock x))(strlit "cur_cont")=Some(ValWord rec))) ->
((memory(dec_clock x)rec=Word parent)) ->
((Yj(dec_clock x)rec 0=panSem.Word parent)) ->
((YH child)) ->
((YH parent)) ->
((w2n child+280<=w2n prev)) ->
((w2n prev+104<=w2n parent)) ->
((scratchStart<=w2n prev)) ->
((Ygq(dec_clock x)parent)) ->
((Yj(dec_clock x)parent 144=panSem.Word rd)) ->
((Yj(dec_clock x)parent 216=panSem.Word cp)) ->
(((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev))) ->
((Yj(dec_clock x)parent 8=panSem.Word base)) ->
((Yj(dec_clock x)parent 16=panSem.Word sp)) ->
((Yj(dec_clock x)parent 232=panSem.Word cap)) ->
((w2n sp<w2n cap)) ->
((w2n cap<=1024)) ->
((w2n base+32*w2n cap<=w2n parent)) ->
(((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base))) ->
((holds(suspended_output parent rec)(memory(dec_clock x)))) ->
((Yad(dec_clock x)parent)) ->
((FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp))) ->
((w2n fp<=w2n prev)) ->
(((forall ds a,lreach(Yh guestFn_finish_child)en Yd4 ds ->memory ds=memory en ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) ->
(((forall sn mid,lreach(Yh guestFn_finish_child)en Ycr sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16))) ->
(((forall ds v a,lreach(Yh guestFn_finish_child)en Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) ->
((YpF en child)) ->
(((forall sn mid,lreach(Yh guestFn_finish_child)en Ycr sn ->Yl sn=Yl en ->
evaluate(Ycr,sn)=(None,mid) ->YpF mid child))) ->
(((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydd x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
YiX(set_locals ls(dec_clock x))parent(Yy8 parent prev) /\YuL x(Yy8 parent prev)))) ->
YEK en child rec parent prev.
Proof.
intros D start Layout Late H Pre On Iter Route Edge Ven Rlo Rhi X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X18 X19 X20 X21 X22 X23 X24 X26 X27 X28 X29 X32 X33 X35 X36 X37 X38.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct(Y0j input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
assert(Pk:forall off,off<280 ->memory en(parent+n2w off)%w=memory(dec_clock x)(parent+n2w off)%w)by(intros off O;exact(Yg9w(dec_clock x)en parent rec Hi X7 Rlo Rhi off O)).
assert(R0:memory en(rec+n2w 0)%w=memory(dec_clock x)(rec+n2w 0)%w)by exact(Yg9x(dec_clock x)en rec Hi Rlo Rhi 0 ltac:(lia)).
assert(E0:((forall a,parent_watch parent prev a ->Yd7(w2n a)(globals en))))by(intros a A;eapply YgA1;[exact Keys|exact(X0 a A)]).
assert(E2:(FLOOKUP(globals en)(strlit "ev")=Some(ValWord child)))by(rewrite(Keys(strlit "ev"))by(cbn;tauto);exact X2).
assert(E3:(FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact X3).
assert(E28:(FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp)))by(rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact X28).
assert(E4:(memory en rec=Word parent))by(pose proof R0 as R;rewrite(proj1 WORD_ADD_0)in R;rewrite R;exact X4).
assert(E5:(Yj en rec 0=panSem.Word parent))by(unfold Yj in*;rewrite R0;exact X5).
assert(E12:(Yj en parent 144=panSem.Word rd))by(unfold Yj in*;rewrite Pk by lia;exact X12).
assert(E13:(Yj en parent 216=panSem.Word cp))by(unfold Yj in*;rewrite Pk by lia;exact X13).
assert(E18:(Yj en parent 8=panSem.Word base))by(unfold Yj in*;rewrite Pk by lia;exact X18).
assert(E19:(Yj en parent 16=panSem.Word sp))by(unfold Yj in*;rewrite Pk by lia;exact X19).
assert(E20:(Yj en parent 232=panSem.Word cap))by(unfold Yj in*;rewrite Pk by lia;exact X20).
assert(E11:(Ygq en parent))by exact(Yg9y(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X11).
assert(E26:(holds(suspended_output parent rec)(memory en)))by exact(YgA0(dec_clock x)en parent rec Hi X7 Rlo Rhi X26).
assert(E27:(Yad en parent))by exact(Yg9z(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X27).
exact(YgBH input ctxt s0 k en child rec parent prev rd cp base sp cap fp D Ven E0 Men E2 E3 E4 E5 X6 X7 X8 X9 X10 E11 E12 E13 X14 E18 E19 E20 X21 X22 X23 X24 E26 E27 E28 X29 X32 X33 X35 X36 X37 X38).
Qed.
Theorem YiEb input ctxt s0 k lower(fin:state 64 HostMemory.HostMemory)child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->lower<=clock fin ->reached QG.entry_call start Qcx.finish_body fin ->
YF fin child ->YH child ->YpF fin child.
Proof.
intros D start Layout Late Hit Ev Fc.
destruct(proj1(YgOh input ctxt s0 k lower fin child D Layout Hit Late Ev))as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yz,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdCl _ _ _ AR)(conj(YdCl _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yz)with scratchStart;destruct Fc as(L&_);lia.
Qed.
End QyF.

Module Qq9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qaa.
Import QdB Qf4 Qak Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 Qd4.
Import Qbg Qui Qgl QeV QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qon QsM QsQ QsU Qum Qh2 Qr5 Qtb.
Import QmZ SiteEm QrI Qs0 Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qhw Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3 QhP Qbc QhY Qsy Qss Qe8 QaU Qs8 Qae Qav Qaw QbJ QsE QcH Qbx QqL.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import SourceSemantics.
Import asm.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu QI8 QVu Qk4 QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QbD QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QJI QBM QFG QKp QFg QBn QhE QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy QgD.
Import QNp QIV QMO QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QbG Qcl Qbs Qbj Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw Q7x QSD.

Import QtB QGi QBl Qgl QkD Qkr Q5G QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa Qe2 QOQ Q75 QdP QhT QpP.
Import Qxw QRM QQz QGX QEz Qoy QdB QaC QkU ProtectedGlobal Qar QaH.
Import QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP Qa3 Qi3 Qjq.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qrc Qig QeY QrF QsU Qc0 QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QqL Qbu QdZ Qsc.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx Qd9.

Import QbQS QQF QPh Qxp Qkr Qgl QGX.



Import QSR QDz QBj Qd4 Qeo QbF Qd8 Qac Qqg QcD QbK QQ5 QdL.


Import QaG Qay Qa0 Qat QaE Qgv Qll Qa3 QaP QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f Qpe QeX Qx0 QakU Qy8 QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 Qpt QvX QU QpO QaF QZ Qap Qbn QY Qa2 QbQD QJ QQ QT QN Qaa Qab Qbz QcA Qc0 Qxx ProtectedGlobal.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8 QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi QlQ Qde Qcn QrV Qaj Qau Qai.


Import QbI Qak Qae Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQl QbQn QkB Q29 Qcx QAY.
Import ffi.
Import QT QN Qaa QJ QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qap QiN QbY Qbi Qba QaP Qak QaG QqA QY QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 Qah Q0m QaD Qa2 Qa0.
Open Scope N_scope.

Lemma YiEc(P:Prop){d:Decision P}:P ->bool_decide P=false ->False.
Proof. intros H E;rewrite(proj2(bool_decide_spec P)H)in E;discriminate E. Qed.

 
Lemma YiEd {F} p(s:state 64 F)q u:lchild p s q u ->
forall rp zp rq zq,evaluate(p,s)=(rp,zp) ->evaluate(q,u)=(rq,zq) ->clock zp<=clock zq.
Proof.
intros C rp zp rq zq Ep Eq;destruct C.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
destruct(bool_decide _)eqn:B in Ep;[|exfalso;refine(YiEc _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(evaluate(p,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite<-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _<-;apply N.eq_le_incl;reflexivity.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,Eq in Ep.
destruct rq;[injection Ep as _<-;apply N.le_refl|exact(evaluate_clock _ _ _ _ Ep)].
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,H,Eq in Ep.
injection Ep as _<-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
cbv beta iota delta[ValWord]in Ep.
destruct(negb(bool_decide(w=n2w 0)))in Ep,Eq;rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,Eq in Ep.
destruct rq as[r0|];[destruct r0|];try(injection Ep as _<-;apply N.le_refl);exact(evaluate_clock _ _ _ _ Ep).
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H2 in Ep.
destruct H3 as[-> | ->];rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- destruct H as(vs&A&L&Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(tag=tag))eqn:B in Ep;[|exfalso;refine(YiEc _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
rewrite H1 in Ep;rewrite H3 in Ep.
destruct(bool_decide(shape_of exn=sh))eqn:B2 in Ep;[|exfalso;refine(YiEc _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep;rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- destruct H as(vs&A&L&Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(shape_of val=sh))eqn:B1 in Ep;[|exfalso;refine(YiEc _ _ B1);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(bool_decide(shape_of val=rt))eqn:B2 in Ep;[|exfalso;refine(YiEc _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep.
destruct(evaluate(q,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite<-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _<-;apply N.eq_le_incl;reflexivity.
Qed.

 
Theorem YiEe {F} root(s:state 64 F)q u:lreach root s q u ->
forall r z rq zq,evaluate(root,s)=(r,z) ->evaluate(q,u)=(rq,zq) ->clock z<=clock zq.
Proof.
intros R;induction R as[|p0 s0 q0 u0 R IH C];intros r0 z rq zq Er Eq.
- rewrite Er in Eq;injection Eq as _<-;apply N.le_refl.
- destruct(evaluate(p0,s0))as[rp zp]eqn:Ep.
pose proof(IH r0 z rp zp Er eq_refl)as A1.
pose proof(YiEd _ _ _ _ C _ _ _ _ Ep Eq)as A2.
lia.
Qed.
End Qq9.

Module Qu6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.

Import lemmas.
Import asm.
Import QOe QwB QQ5 QQF Qa2 QC0 Qel QDz QdZ Qpt QjB QvX Qrj Qxx Qm0 QyU QBj QpO QaF Qao Qd4 Qeo Qcg QbF QJ Qpe Qab Qaa QcX Qbz Qd8 QSR QhE QAs Q93 QDO QS2 QLD Qcp Qas Qkk Qsk Qwk QU Qaw Qat QaE QwI QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QW9 QV3 QW0 QfL Qb2 Ql2 QabT QRZ Qaq QfK QXI Qabe Qabf QpK QeP Qbj QUT QB1 Qabh QZe Qbz QjI Qacw Qk8 QkB QhE QT QN QU Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qaa.
Import QdB Qf4 Qak Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 Qd4.
Import Qbg Qui Qgl QeV QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qon QsM QsQ QsU Qum Qh2 Qr5 Qtb.
Import QmZ SiteEm QrI Qs0 Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qhw Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3 QhP Qbc QhY Qsy Qss Qe8 QaU Qs8 Qae Qav Qaw QbJ QsE QcH Qbx QqL.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ Qaf Qbu ProtectedGlobal.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt QcK QY Qbm QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ QeZ Qa2j QaAO QaAN Q8V QaAP Qjv QD8 QeV QVz QaAM Qa9U Qbn QxS Qa57 Qtw QcD Qgw Qc0 QdL QaAS QIu QI8 QVu Qk4 QiA QE9 Ql3 QiY Qax QfO Qcq QaS QHY Qbv QbX.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac QkF QaA.
Import QcW Qbp QQ Qah ProtectedGlobal Qad Qae Qaa QdB Qlu QeZ QbF.
Import Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf.
Import Qeo Qkf Qbq Qag Qj7 QkW Qd4 QiV Qbg QmC QqS PlacedSites.
Import Qui Qrw Qsy Qgl QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qss.
Import Qe8 Qon SiteEm QsM QsQ QsU Qum Qh2 Qhw.
Import Qr5 Qtb QmZ QrI Qs0 Qsq Qiq Qkh QkS Qmr Qdv Qs1.
Import QoO HandlerFam3 QsG CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3.
Import QqL QhP Qbc QhY Qs8 Qav Qaw QbJ QsE QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii Qrc Qig QrF Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 Qti Ql4 QaZ QaB QdZ Qsc QlW QyN QyS Qoa QEO QBy QbO QFj Qdx QcG QbN QG QcY Qcs Qft QHz QDR QG4 QHm Qxz Qdn QHt QHX Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qan QaT Qaj QaM Qck Qa9 Qva Qbl QrV Qt1 QbI Qcb Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB QC8 Qeq QEj Qai Qq2 QjD QfW Qdu QfC QEd QmA QbH QDC QfF Qfo QbE QgN QaI QgV Qxo QwF QDm QcU QlE QG7 QE8 QHf Qrg Qay QsS QyZ QC3 Qh8 QD4 QEx QGM QbD QdU Qdt Qgw QcK QsK QoV QaP QcZ Qpr QkY Qgu QbZ Qmp Qd9 Qce QAm Qwg Qyl Quh Qyq QDM Qnc QrR Qr4 QAD QEB QDN QER Qgp QD3 QcA QvU.
Import QAH QB3 QEC QF4 Qkq QGo LowCells QGr QGs QF5 QF8 QiU.
Import Qbz QFE QGF QFy Qi1 QAW QG3 Qau Qdi QeB QHH QHA QGC QGG Qpx QmI QzX QHW QHV Qc1 QeR Qbs Qb1 Qcl Qar Qaz QgZ Qbo Qfd Qkd QaV QgB QGH QES Qcw Qu3 Qem Qhv Qca Qbk Qby QrW Qrr QAx QBS Qs7 Qqd QDG QEZ Qez Qsr Qsd Qd7 QdV Qdf Qh5 Qe9 QAa Qeb QCU QiL Quw QBV QnR Qbt Qaq QiM QaW Qbd QaQ Qbb QCr Qwk QCQ Qas QaH Qb2 QHF Qgo QfD Qg5 QgX QaN Qco Qf2 QbC Qdb Qfs Qf1 QaY Qa7 QcT Qey QbQ Qd2 QdS QeK QcC Qek Qdm Qc8 QcE Qfz QeL Qfq Qf6 QdR Qf9 QcS QeD Qg8 Qgi Qg2 QgQ Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS Qhp Qhr Qhf Qhn QhC Qhx Qhy Qge Qfg QhD Qht QcQ Qg4 QdJ QhG Qho Qg3 QgR QgU Qbr Qch Qea QhJ Qb0 Qhk Qgt QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qfx Qfe Qes Qf3 QaC QbA Qdc Qdz Qa5 QfL QhZ QfZ Qgm QcF Qkc QfQ Qcv Qdy Qf7 Qgg Qj0 QgK QlK QdE QuS QbL QHG QnS QG9 Qv2 Qh3.
Import panProps.
Import words alignment.
Import QHE QIh QIx QIa QJq QJX QIO QJw QCw QJy QJY QJz QJ9 Qnd QKk Quu QJx QJW QJ3 Qmi QJi QJh QJV QiT Qjh Qiw QbK Qkg Qcz QH9 QeS QnF Qim Qdo Qgh QaD QlM Qh6 Qj9 Qna QiQ Qnj Qh1 QnC QlY Qk9 Qli Qei QbW Qip QeJ Qhu Qm3 Qk7 QoE Qnb QaK QfR Qdl QnD QaG QpE Qp9 Qa0 QdY QcX Qn3 Ql8 Qjm Qfu Qo5 QoZ Qoj QpY QpX QqI Qp0 Qp6 Qp2 QjG Qqq Qpg QmB Qfw Qp5 Qpi Qjr QnG Qot QpZ Qo1 QlX QoD Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qj2 QjX QmN Qla Qlm QpJ QyX Qph QjW Qw0 QxT QfM Qbe Qyu QxD QyY QzN QAr QIm QIt QxO QID QkQ QIv QI4 QJ4 QjV Qi2 QJE QKi Qkn Qb7 QdO QcP QgH Qfa Qc5 QcI QlR Qba Qfk Qhq Qm2 Qoz QoJ QiS Qdd QmJ QkH Qfl Qqw Qpy QAo QpM QpH QqF QiB QvI Qud Qvg Qeu Qe6 QuJ QrA QKA QKt QJP QzV QzL QKa QKj Qos QI6 QIy Qp8 QKb QqO Qjp Qgq Qyi Qul Qpc QKB Qpn.
Import Parameters SourceSemantics.
Import option.
Import QJF Qt9 QIY Qci QH2 QHO QHb QGn QzZ QHx Qtw Qow Qbi QFA QBt QA7 QHN QcD Qx3 QJD Qg1 QnN Qy7 Qnn QB0 QGg QJf QJK Qwf Qxq Qxa QE3 QIL Qey QdJ QqO Qa9 Qjp Qpn QKC Qjb QgT Qlf QgS QlC Qml Qmm Qi9 QfK QcN Qdj QdM Qjn Qgf QiO QhN QfB Qmj Qib QlV Qms QeT Qg0 Qku QlO Qmu Qmv Ql0 Qfj Qgb QdA Qec Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc Qio Qn9 QpT Qnq Qmn Qv6 QlA Qvy Qlb QrM QfV QAK Qub QDp QDD QDE QDL QDc QDd QKF Qrs QwS QcQ Qx8 Qxt QwX QuC QFU QKN.
Import QKu Qqh Qor QqD QlH QKl LinRel QEc QBe QDH QET LinDom.
Import QE2 QGc QKc QKU QA8 QxC QH4 Qos.
Import ZArith.
Import Qxu QgC QvP QFd QFe QCc QFV QGI QHn Qm6 Qvq QDt.
Import QdW QqB Qwz QAO QJr QIo RmdEffect ShaEffect.
Import QKV QKO QJv Qpn Qrs QwS QcQ Quu QBT QFq QE4 Qpl QJo QKm Qql QCl Qu2 QFv QrZ Qtf QFf QFw QJZ QHP QJM QFl QKn QJL QKo QFO QKH QIB QvN QHl QKG QzC QKs QJ1 QKW QtB QzP QKR QKX QJH QK7 QEI QLc QvB QKY Qt9 QiA Qoa Qki QcH Qa2 QdZ Qkq Qdj QoT QsT Ql6 Qm4 QdM Qad QaH Qlw QeX Qej Qec QY QdT Qqu Qa3 Qax Qbu Qdv.
Import Classical.

Import QAE QiZ QdI QbD QjV QlH.

Import Qcb Qpc Qan QrX QEy QKZ Qbd QGW QGa QAT Qb8 Qbv QIz Qa8 Qby QJI QBM QFG QKp QFg QBn Qay QhE QuD Qte Qzw Qun.
Import Qvz QB8 QnW FirstDirectRows QvB Qmy QgD.
Import QNp QIV QMO QaD QHy Qds QKh QJ2 QKz QiH QIN Qw2 QEE Qas QbG Qcl Qbs Qbj Qb9 Qcp QLV QJG Qbo QfV QaI QiX QFk QGV QD0 QeE Qa9 QAS QMw QwK QC6 QMK QzW QHk Qyw Qnw Qaq QMX QGp QOi Qbb QeP QjI QFX QK4 QFp QHU QpK.


Import QMz QOc Qbt QOC QOW QLH QJO QIE QzD QHZ QNN QPf QHI QOx Ql2 QML QgO Qpq QOy QPg QH3 Qth QOH QlP QoX Qkk QP0 QPm QO7 QO2 QtN Qd2 QaQ QcC QaW Qub QP5 QAZ QKv QsF Qd5 QQr QCF QED QDy QQy Qjh Qzu QNw Q7x QSD.

Import QtB QGi QBl Qgl QkD Qkr Q5G QdW QeA Qeu QfF QvN QRb Qce Qxp QiA Qoa Qe2 QOQ Q75 QdP QG QhT QpP.
Import Qxw QRM QQz QGX QEz QbF Qaf QQ Qoy QdB QaC QkU ProtectedGlobal QaA Qar QaH.
Import QP6 Qb5C Q94 QOX QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz QcX QaN QbDB Qci Q6n Q8R Qpt QjB QaP Q5R QzP QT QN QU Qa3 Qbm QdQ Qi3 Qap QZ QY QaF Qjq QaL QaJ QaX QJ Qac.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV QqJ Qox QhY Qsy Qss Qe8 Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaB QqL Qbu QdZ Qsc.
Import QIe Qd1 Qwb QoR Qaa QhB QmT Qa0 Qh0 Qep QLZ Qpk QwR Qak Q74 Qrb Qah Qe6 QaZ Qcx QaU QAM QmO QcJ QiI QaR Qbp Qad Qae QaV QbI Qb5A Q7s Q0K QPh QbU QbX Qhz Qnf QlW QcR QMu Q5Z Q9o QP1 QoA Qab Qao Qbw Qbq Qk1 Qbh.

Import QOz QbAW QbQR Q7T Q7y QAs QdW QbAX Q78 Q9e Qh7 QMu QhT QRb Qqx Qd9.

Import QbQS QQF QPh Qxp Qkr Qgl QGX.



Import QSR QDz QjB QBj Qd4 Qeo Qcg QbF Qd8 Qac Qqg QcD QbK QQ5 QdL.


Import QaG Qay Qa0 Qat QaE Qgv Qll Qa3 QaP QaK Qc7 Q9H Qog Ql6 QD1 Quy Q8f Qpe QeX Qx0 QakU Qy8 QyU QmG QaDM QcK QcX QC0 Q6I QTG QbE5 QbQV Qkw Qo2.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qav Qaw Qbx Qs4 QoS QnL Qr1 Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu QCw QqO QgC.
Import QvP QFd Qt9 QBe QDH QET LinDom LinRel QEc Qfo QzZ QFe.
Import QbQU QA8.
Import QOe QP6 Qpt QvX QU QpO QaF QZ Qap Qbn QY Qa2 QbQD QJ QQ QT QN Qao Qaa Qab Qbz QcA Qc0 Qxx Qah ProtectedGlobal Qce.
Import QaO QWp QIg QbM QbQW QbQX QbQY QbQZ QbQG QbQa QbQb QAA QwB QbQc QbQd QFZ Qrj QbJ QbQe QbQg Qm0 Qy0 QPV QbQh Qzj QbQT Qk8.

Import QbI Qak Qae Q8g QRn Qbh Qbq QOt QHJ Qad Q5u Q6J QbLy QbK4 QbQi QXJ QbQk Qda QaV QbQl QbQn QkB Q29 Qcx QAY.
Import ffi.
Import QT QN Qaa QJ QY6 QlH QqE Qwe Qkw QBF Qaf QaMd Qxx QbQo QN5 QWN QQ Qap QiN QbY Qbi Qba QaP Qak QaG QqA QY QyU QjB Qci Qzu Qcx QHh QwW QtB Qa1 Qah Q0m QaD Qa2 Qa0 Qq9 Qk8 QkB QhE Qacw.
Open Scope N_scope.

 
Lemma prefix_child {F}(e sn:state 64 F):lreach(Yh guestFn_finish_child)e Ycr sn ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qa2.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,Ycr<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfu3 _ _ _ NW Rl)as ->.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- exfalso;refine(Yfu1 _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

 
End Qu6.

Module QcP2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import QaF QJ QN QT Qap QZ QQ Qa2 Qaa QaU QY Qab Qac QG QbF QU QbI Qad Qae Qbz Qpt QjB QaL QaX Qd4 Qda Qbe Qcm Qa4 Qd1 QmT Qpk Qcx QmO Qzj QwB Qrj Qxx Qm0 QpO Qpe Q29 Qaj Qai QbH QaY QAY QvX QIg QbM Qk8 QbQg Qy0 QPV QbB Qix Qdh QkB QbQl QbQn Qeg Qc4 QiN QHh QL0 Quj QLS Qj6 QcO QwT QlB Qpj Qw6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Import QyF QL0 QwT QaO QZ Qu6 Qbe Qa4 QbH Qcx Qaa QwB.
Theorem YiEf input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev rd cp hp ew base sp cap fp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start Qcx.finish_body fin ->
(forall a,parent_watch parent prev a ->Yd7(w2n a)(globals fin)) ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->
YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
Ygq fin parent ->
Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(Yaa(memory fin)rec 80) ->scratchStart<=w2n(Yaa(memory fin)parent 24) /\
w2n(Yaa(memory fin)parent 24)+w2n(Yaa(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yd4 ds ->
memory ds=memory fin ->YF ds parent ->
(arm=Yjx \/arm=Yk0) ->evaluate(arm,ds)=(None,s) ->
lreach(Yh guestFn_finish_child)fin Yr9 s ->
eval s(YkV 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Yaa(memory fin)rec 80) ->
Yj s parent 24=Yj ds parent 24) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin Yd4 ds ->memory ds=memory fin ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(Yh guestFn_finish_child)fin Yd4 ds ->memory ds=memory fin ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin Yd4 ds ->
evaluate(YhR,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(Yh guestFn_finish_child)fin Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
YpF fin child ->
(forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
evaluate(Ycr,sn)=(None,mid) ->YpF mid child) ->
(forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydd x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
YiX(set_locals ls(dec_clock x))parent(Yy8 parent prev) /\YuL x(Yy8 parent prev)) ->
YLb fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Time Site Order Run M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
destruct(Yg9d fin t rv Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(Wmid:YLb fin mid parent prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K|NK].
- assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
split.
+intros a A;pose proof(proj1(Yg8r parent prev a FrP Gp A))as Up.
pose proof(Order a A)as Oa;rewrite<-Gsn in Oa.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Ev).
destruct(YgOl input ctxt s0 k lower fin sn mid child rec D Layout Site Ev Cur Rlo FrC
(Yac _ _ _ _ Psn)Fsn Child K Pre ltac:(lia))as(_&KeepMid&_).
rewrite(KeepMid a ltac:(lia)ltac:(right;lia)),Msn;reflexivity.
+exists ew;rewrite(Yg7x sn mid None Csn' Pre),Gsn;exact Emp.
- pose proof(YdEk sn mid NK Pre)as ->.
split;[intros a A;rewrite Msn;reflexivity|exists ew;rewrite Gsn;exact Emp]. }
pose proof(Yg9Z fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB)as SW.
destruct(SW mid _ u Pmid Wmid Rest Logic.I)as(Wu& (ew' &Eu)).
split;[intros a A;rewrite Mt;exact(Wu a A)|exists ew';rewrite Gt;exact Eu].
Qed.
Lemma YiEg input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start Qcx.finish_body fin ->
YEK fin child rec parent prev ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->YLb fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Low Reach(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Run.
exact(YiEf input ctxt s0 k lower fin t rv child rec parent prev rd cp hp ew base sp cap fp D Layout Rlo Rch U P Low Reach H0 Run H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38).
Qed.
Theorem YiEh input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->reached QG.entry_call start Qcx.finish_body fin ->mapped fin ->
YF fin child ->YH child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
Yj fin rec 0=panSem.Word parent ->Yj fin rec 8=panSem.Word prev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yd7(w2n(rec+n2w 8)%w)(globals fin) ->
evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev).
Proof.
intros D start Layout U P Low Reach M Act Fc Cur P0 P8 Rlo Rhi Ord Run.
destruct(Yg9t fin t rv rec parent Cur P0 Run)
as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ylt(strlit "rec")Ycr eq_refl _ _ _ Pre I);exact Hr).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ylt(strlit "parent")Ycr eq_refl _ _ _ Pre I);exact Hp).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct Fc as(FcL&FcH&FcA).
assert(Mid:Yj mid rec 8=panSem.Word prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K2|NK].
- assert(Ord':Yd7(w2n(rec+n2w 8)%w)(globals sn))by(rewrite Gsn;exact Ord).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Act).
destruct(YgOl input ctxt s0 k lower fin sn mid child rec D Layout Reach Act Cur Rlo
(conj FcL(conj FcH FcA))(Yac _ _ _ _ Psn)Fsn Child K2 Pre ltac:(lia))as(_&KeepMid&_).
assert(Off:w2n(rec+n2w 8)%w=w2n rec+8)by(apply Yq;lia).
unfold Yj;rewrite(KeepMid(rec+n2w 8)%w ltac:(lia)ltac:(left;lia)),Msn;exact P8.
- pose proof(YdEk sn mid NK Pre)as ->.
unfold Yj;rewrite Msn;exact P8. }
destruct(Yg9u mid u rec parent prev rv Cm Rm Pm Mid Rest)as(Ev&Cu).
rewrite Gt;exact(conj Ev Cu).
Qed.
Theorem YiEi input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->YbS(dec_clock x)y j ->lower<=clock y ->
YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
Yj(dec_clock x)rec 8=panSem.Word prev ->w2n rec+104<=w2n child ->Yd7(w2n(rec+n2w 8)%w)(globals(dec_clock x)) ->
(forall mid ep en r z,reached YV(dec_clock x)Ybv mid ->Yl mid=Yl(dec_clock x) ->
evaluate(YfU,Ya5(dec_clock x))=(None,mid) ->evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached QG.entry_call start Qcx.finish_body en ->Yl en=Yl ep ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
YEK en child rec parent prev/\Yg9l en/\
(forall sn mid,lreach(Yh guestFn_finish_child)en Ycr sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8)) ->
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\Ybh y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56)) /\YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Yaa(memory x)rec 48)) /\
exists en z rv,evaluate(Yh guestFn_finish_child,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z/\
YEK en child rec parent prev/\(forall sn mid,lreach(Yh guestFn_finish_child)en Ycr sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8) /\
(forall a,w2n Yz<=w2n a ->memory en a=memory(dec_clock x)a).
Proof.
intros D start Layout U P H Pre On Run Ony Step Low FrP Gp Sc Rlo Rhi P8x Rch Ord8 Shared.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Loop:reached QG.entry_call start Yca x)by exact(Yn _ _ _ _ _ _ H(Yck head x Pre)).
destruct(YeQ x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:YlM y)by(destruct(YeQ y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg9p(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&Out).
assert(Ven:reached QG.entry_call start Qcx.finish_body en)by exact(Yn _ _ _ _ _ _ Iter Visit).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct Out as[(rv&z&FRun&Fz&Cz)|(exn&z&Raised&_&Ck)];
[|exfalso;assert(Lz:lower<=clock z)by lia;destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before Raised eq_refl Lz)as(_&Room&_);
exact(Yg9m en z exn Men Room Raised)].
assert(Lz:lower<=clock z)by lia.
destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before FRun I Lz)as(EF&_&Cr8).
destruct(YiEg input ctxt s0 k lower en z rv child rec parent prev D Layout Rlo Rch U P Lz Ven EF FRun)as(Wz& (ew&Ez)).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))
by(destruct EF as(_&_&_&_&_&_&_&_&_&_&_&Cu&_);exact Cu).
destruct(Yg9v en z rec rv(proj1 Men)CurEn FRun)as(Fz3&Fz4).
assert(M56:memory en(rec+n2w 56)%w=memory(dec_clock x)(rec+n2w 56)%w).
{ apply(YiEZ input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yz)with scratchStart;lia. }
assert(M48:memory en(rec+n2w 48)%w=memory(dec_clock x)(rec+n2w 48)%w).
{ apply(YiEZ input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yz)with scratchStart;lia. }
assert(Rsp:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Yaa(memory x)rec 48))).
{ change(FLOOKUP(globals(Yl y))(strlit "scratch_ptr")=Some(ValWord(Yaa(memory x)rec 48)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord(Yaa(memory x)rec 48)));rewrite Fz4;unfold Yaa;rewrite M48;reflexivity. }
assert(R3:FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56))).
{ change(FLOOKUP(globals(Yl y))(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56)));rewrite Fz3;unfold Yaa;rewrite M56;reflexivity. }
assert(Hi:forall a,w2n Yz<=w2n a ->memory en a=memory(dec_clock x)a)
by(intros a Ha;exact(YiEZ input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Ha)).
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(P8en:Yj en rec 8=panSem.Word prev).
{ assert(H8:w2n Yz<=w2n(rec+n2w 8)%w)by(rewrite Yq by lia;change(w2n Yz)with scratchStart;lia).
unfold Yj;rewrite(Hi _ H8);exact P8x. }
assert(OrdEn:Yd7(w2n(rec+n2w 8)%w)(globals en)).
{ unfold Yd7;rewrite(Ye0J _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
rewrite(Ye0J _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit);exact Ord8. }
pose proof EF as(_&_&_&_&_&_&_&_&_&_&EvEn&_&_&G0en&FcEn&_).
destruct(YiEh input ctxt s0 k lower en z rv child rec parent prev D Layout U P Lz Ven Men EvEn FcEn CurEn G0en P8en Rlo Rch OrdEn FRun)as(Evz&Cuz).
assert(R5:YF y parent)by(unfold YF;change(FLOOKUP(globals(Yl y))(strlit "ev")=Some(ValWord parent));rewrite Fz;exact Evz).
assert(R6:FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev))by(change(FLOOKUP(globals(Yl y))(strlit "cur_cont")=Some(ValWord prev));rewrite Fz;exact Cuz).
split.
- intros a A;pose proof(proj1(Yg8r parent prev a FrP Gp A))as Up.
change(memory(Yl y)a=memory(dec_clock x)a);rewrite Fz;change(memory z a=memory(dec_clock x)a);rewrite(Wz a A).
apply(YiEZ input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge).
change(w2n Yz)with scratchStart;lia.
- split;[exists ew;change(FLOOKUP(globals(Yl y))(strlit "evm_empty")=Some(ValWord ew));rewrite Fz;exact Ez|split;[exact R3|split;[exact R5|split;[exact R6|split;[exact Rsp|exact(ex_intro _ en(ex_intro _ z(ex_intro _ rv(conj FRun(conj Fz(conj EF(conj Cr8 Hi)))))))]]]]].
Qed.
End QcP2.

Module QcP3.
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
Import lemmas.
Import asm.
Import alignment.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import ffi.
Import QG QT QN QQ Qap QY QaF QJ Qaf Qaa Qbe Qa4 Qac QU QbH Qcx QkB QjB Qaj Qai QwB Qa2 Qd4 Qad Qae Qacw Qk8 QbU Qda QbI QmO Qq9 Qbwa Qu6 QlB Qpj Qw6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import Qu6 Qaa QkB Qap.
Theorem YiEj input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,Ygi start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Qcx.finish_body fin ->
evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->
YF fin child ->YH child ->
forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
evaluate(Ycr,sn)=(None,mid) ->YpF mid child.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc sn mid Lsn Frame Run.
assert(Lmid:lower<=clock mid)by(pose proof(YiEe _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Lfin:lower<=clock fin)by(pose proof(evaluate_clock _ _ _ _ RunAll);lia).
pose proof(proj1(YgOh input ctxt s0 k lower fin child D Layout Hit Lfin Ev))as R.
pose proof(YTm fin sn child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
assert(NR:YCG mid child).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YdEk sn mid Other Run)].
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite(prefix_child fin sn Lsn);exact Ev).
exact(proj1(YgOl input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
(Yac _ _ _ _ Lsn)Frame Child Kind Run Lmid)). }
destruct NR as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yz,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdCl _ _ _ AR)(conj(YdCl _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yz)with scratchStart;destruct Fc as(L&_);lia.
Qed.
Theorem YiEk input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r(child parent prev:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,Ygi start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Qcx.finish_body fin ->
evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->
YF fin child ->YH child ->YH parent ->w2n child+280<=w2n parent ->Ygq fin parent ->
YqZ fin parent prev ->
forall sn mid,lreach(Yh guestFn_finish_child)fin Ycr sn ->Yl sn=Yl fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\
Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc Fp Gap Placed Room sn mid Lsn Frame Ch Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|
exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
pose proof(Yac _ _ _ _ Lsn)as Visit.
assert(Lmid:lower<=clock mid)by(pose proof(YiEe _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Frame;exact(YP _ _ C _ _ Hit)).
assert(Gsn:globals sn=globals fin)by exact(f_equal(@globals 64 _)Frame).
assert(Msn:memory sn=memory fin)by exact(f_equal(@memory 64 _)Frame).
pose proof Placed as(base&sp&cap&fp&top&C8&C16&C232&Le&Cap&Lb&Fit&Tp&Fpt&Lfp&Ord&Top).
pose proof Fp as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:parent_fields fin mid parent).
{ intros i I;pose proof(YfTU i I)as Small.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(YdEk sn mid Other Run);unfold Yj;rewrite Msn;reflexivity. }
assert(A:w2n(parent+n2w i)%w=w2n parent+i)by exact(QwB.frame_offset parent i Fp Small).
assert(O:Yd7(w2n(parent+n2w i)%w)(globals sn))by(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]).
assert(High:w2n Yz<=w2n(parent+n2w i)%w)by(change(w2n Yz)with scratchStart;lia).
assert(After:w2n child+280<=w2n(parent+n2w i)%w)by lia.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Ch;exact Ev).
destruct(YgOl input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
Visit Frame Child Kind Run Lmid)as(_&Keep&_).
unfold Yj;rewrite(Keep(parent+n2w i)%w ltac:(lia) (or_intror After)),Msn;reflexivity. }
destruct(YhIC sn mid(w2n parent)Csn ltac:(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]])Run)
as(fp' &sp' &Fp' &Sp' &Ord').
pose proof Fp' as Fm;rewrite(YhIB sn mid None Csn Run),Gsn,Fpt in Fp';injection Fp' as<-.
destruct Ord' as(O1&O2).
split.
{ exists base,sp,cap,fp,sp';rewrite(Fields 8 ltac:(cbn;tauto)),(Fields 16 ltac:(cbn;tauto)),(Fields 232 ltac:(cbn;tauto)).
refine(conj C8(conj C16(conj C232(conj Le(conj Cap(conj Lb(conj Fit(conj Sp'(conj Fm(conj Lfp(conj O1 O2))))))))))). }
split;[exact(YfTe fin mid parent prev Fields Room)|].
split;[exact(YhIE input ctxt s0 k fin sn mid D Hit Lsn Run)|].
split;[exact(Fields 16 ltac:(cbn;tauto))|split;[exact(Fields 232 ltac:(cbn;tauto))|exact(Fields 8 ltac:(cbn;tauto))]].
Qed.
End QcP3.

Module QcP4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import QaF QJ QT Qap QZ QQ Qa2 Qaa QaU QY Qab Qac QG QbF QbI Qad Qae Qbz Qpt QjB QaL QaX Qd4 Qda Qbe Qcm Qa4 Qd1 QmT Qpk Qcx QmO Qzj QwB Qm0 Qaj Qai QbH QcA QaY Qkn Qba QIg QbM Qk8 QbQg Qy0 QPV QbB Qix Qdh QkB QbP Qji Qc4 QiN Qj6 QcO QCt QaK8 Qb3 Qro QAf QwY Qqm Qeg Qdg QcP1 QL6 Qma QlB Qpj Qw6.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcP2 QyF QcP3 QwT QaO QZ Qu6 Qbe Qa4 QbH Qcx Qaa QwB.
Theorem YiEl input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start lower ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->YbS(dec_clock x)y j ->lower<=clock y ->
YbR start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) ->
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Yaa(memory x)rec 48)<=w2n prev) ->
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached YV(dec_clock x)Ybv mid ->Yl mid=Yl(dec_clock x) ->
evaluate(YfU,Ya5(dec_clock x))=(None,mid) ->evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached QG.entry_call start Qcx.finish_body en ->Yl en=Yl ep ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->
(((forall ds a,lreach(Yh guestFn_finish_child)en Yd4 ds ->memory ds=memory en ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(Yh guestFn_finish_child)en Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydd x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
YiX(set_locals ls(dec_clock x))parent(Yy8 parent prev) /\YuL x(Yy8 parent prev)))))) ->
exists child rec parent prev rest root stack fp,
Yay x child rec/\nested_frames root stack((child,rec)::(parent,prev)::rest) /\
spill_chain x child rec((child,rec)::(parent,prev)::rest) /\launch_chain start x root rec stack/\parked_banks(memory x)((parent,prev)::rest)=true/\
Yad x child/\FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory x)fp((child,rec)::(parent,prev)::rest)=true/\
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\Ybh y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Yaa(memory x)rec 56)) /\YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\Yuo y parent prev/\Ygq y parent.
Proof.
intros D start Layout U P H Pre On Run Ony Step Low Bx SO SM CB.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Loop:reached QG.entry_call start Yca x)by exact(Yn _ _ _ _ _ _ H(Yck head x Pre)).
destruct(YeQ x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:YlM y)by(destruct(YeQ y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg9p(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&_).
assert(Ven:reached QG.entry_call start Qcx.finish_body en)by exact(Yn _ _ _ _ _ _ Iter Visit).
destruct(Y0j input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YF in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YXZ start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yj x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)
by(apply Hi;rewrite Yq by exact Bd;change(w2n Yz)with scratchStart;lia).
unfold Yj in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yj in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg8u x child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&PlP&B&S&C&Rm&Lim&Stop&End&PBp&Fpl&Rlo' &Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached QG.entry_call start Qcx.finish_body en ->evaluate(Qcx.finish_body,en)=(r,z) ->lower<=clock z ->YpF en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0j input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YiEb input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached QG.entry_call start Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(r,z) ->lower<=clock z ->
forall sn mid,lreach(Yh guestFn_finish_child)en Ycr sn ->Yl sn=Yl en ->
evaluate(Ycr,sn)=(None,mid) ->YpF mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0j input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEj input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:Yd7(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_&_&_& (b9&sp9&c9&fp9&top9&_&_&_&_&_&_&_&T9&F9&_&Fo9&_)) & (bb9&cc9&top8&_&_&T8&Le8&_) &_).
rewrite T9 in T8;injection T8 as<-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yq by lia;lia]]. }
assert(R216:Yj x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached QG.entry_call start Qcx.finish_body en ->
evaluate(Qcx.finish_body,en)=(r,z) ->lower<=clock z ->
(forall sn mid,lreach(Yh guestFn_finish_child)en Ycr sn ->Yl sn=Yl en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(Ycr,sn)=(None,mid) ->
Ygq mid parent/\YqZ mid parent prev/\(exists hp,Yo mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0j input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEk input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(Yg9y(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yj;rewrite(Yg9w(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybp x parent 144)as R144.
destruct(YiEi input ctxt s0 k lower head x y j child rec parent prev D Layout U P H Pre On Run Ony Step Low Fp Gp Sc Rlo Rhi R8 Rhi1 Ord8
(fun mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz=>
match CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz with
conj Mg(conj CMg IC)=>
let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=YiEa input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(conj(YgiJ en child rec parent prev EF Cr2)Cr8)end))as(W&E&R3&R5&R6&Rsp& (en' &z' &rv' &FRun' &Fz' &EF' &Cr8' &Hi')).
destruct(YiEY en' z' rv' child rec parent prev EF' Cr8' FRun')as(sp0&cap0&S0&C0&Room0&Hz).
pose proof EF' as(_&_&_&_&_&sp1&cap1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&S1&C1&_&Lim1&_).
rewrite C0 in C1;injection C1 as<-.
assert(HBy:exists sp',Yj y parent 16=panSem.Word sp' /\w2n sp'<=w2n(Yaa(memory x)parent 232)).
{ exists(sp0+n2w 1)%w;split.
- unfold Yj;change(memory(Yl y)(parent+n2w 16)%w=panSem.Word(sp0+n2w 1)%w);rewrite Fz';exact Hz.
- assert(H232:w2n Yz<=w2n(parent+n2w 232)%w).
{ pose proof Fp as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;change(w2n Yz)with scratchStart;lia. }
assert(Cx:Yaa(memory x)parent 232=cap0).
{ unfold Yaa;change(theWord(memory(dec_clock x)(parent+n2w 232)%w)=cap0);rewrite<-(Hi' _ H232);unfold Yj in C0;rewrite C0;reflexivity. }
rewrite Cx,Yq by(assert(E1:1024<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(R9:Yuo y parent prev).
{ exists base,cap,(Yaa(memory x)rec 48).
split;[unfold Yj;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[unfold Yj;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[exact Rsp|split;[exact(SM rec prev Cr R8)|exact End]]. }
assert(R8p:Ygq y parent).
{ destruct HBy as(sp' &S' &Le').
destruct SW as[Z|SWc];[exfalso;exact(K Z)|].
unfold YYh,YcCh in SWc;rewrite !Bool.andb_true_iff,!N.leb_le in SWc.
destruct SWc as((_&_) & ((Lo56&Le56) &_)).
pose proof PlP as(b1&s1&c1&f1&t1&B1&_&_&_&_&Lb1&_).
rewrite B in B1;injection B1 as<-.
assert(Cx:Yaa(memory x)parent 232=cap)by(unfold Yaa;unfold Yj in C;rewrite C;reflexivity).
rewrite Cx in Le'.
pose proof(SM rec prev Cr R8)as Mp.
exists base,sp',cap,(Yaa(memory x)rec 56),(Yaa(memory x)rec 48).
split;[unfold Yj;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[exact S'|].
split;[unfold Yj;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[lia|split;[lia|split;[exact Lb1|split;[exact Stop|split;[exact Rsp|split;[exact R3|split;[lia|split;[lia|lia]]]]]]]]. }
exists child,rec,parent,prev,rest,root,stack,fp;repeat(split;[assumption|]);assumption.
Qed.
End QcP4.

Module QcP5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.


Import QJ QT Qap QQ Qa2 Qaa QaU QY Qac QG QbI Qad Qbz Qpt QaL QaX Qbe Qcm Qa4 Qd1 QmT Qpk Qcx QmO QwB Qm0 Qaj Qai QbH Qau QaY QIg QbQg Qy0 QPV QbB Qix Qdh QkB Qc4 QwY QgA Qeg Qdg QKE Qrv QlB Qpj Qw6.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcP4 QwT QaO QZ Qu6 Qbe Qa4 QbH Qcx Qaa QwB.
Theorem YiEm input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(lower+1) ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->YbS(dec_clock x)y j ->lower+1<=clock y ->
YbR start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Yaa(memory x)rec 48)<=w2n prev) /\
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached YV(dec_clock x)Ybv mid ->Yl mid=Yl(dec_clock x) ->
evaluate(YfU,Ya5(dec_clock x))=(None,mid) ->evaluate(Qd1.epilogue_call,mid)=(None,ep) ->
follows_route Yv3 YV(dec_clock x)Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run Yl0(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->
reached QG.entry_call start Qcx.finish_body en ->Yl en=Yl ep ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower+1<=clock z ->
(((forall ds a,lreach(Yh guestFn_finish_child)en Yd4 ds ->memory ds=memory en ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yo a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(Yh guestFn_finish_child)en Yd4 ds ->
evaluate(Ydd,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydd x ->
QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
YiX(set_locals ls(dec_clock x))parent(Yy8 parent prev) /\YuL x(Yy8 parent prev))))))) ->
Yg77 start(lower+1).
Proof.
intros D start Layout U P Res head x y j H Pre On Run Ony Low Bx _ Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEl input ctxt s0 k(lower+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(evaluate_clock _ _ _ _ Run)as Ck.
assert(Cy:clock y<=clock x)by(change(clock y<=clock(dec_clock x))in Ck;unfold dec_clock in Ck;cbn in Ck;lia).
assert(Lx:lower<=clock x)by lia.
assert(Obs:Yeb x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(R4:forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory x(parent+n2w i)%w).
{ intros i I;apply(W(parent+n2w i)%w);right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity]. }
exact(YgBI start x y lower child rec parent prev rest root stack fp M B U P Lx N Ch L Pk Fm Buf Cy Obs R3 R4 R5 R6 E R8 R9).
Qed.
End QcP5.

Module QPH.
Import QlB QcP4 QcP5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfA Qyn QkP Qi4 QfY Qdg QY QgA Qh7 QaJ Qc4 QaX Qbe Qb4 Qak QbY QbB Qa4 QaL Qjo Qai QaE Qcu QJ Qkt QcK7 Qso QN QG Qat Qi8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

 
Definition YiEn {F}(x:state 64 F):=
exists child top tail p r,YaK x child top tail/\List.In(p,r)tail/\Yj x r 16=panSem.Word(n2w 2).

Lemma YiEo input ctxt s0 k cut head x y j bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygi start(cut+1) ->YD QG.entry_call start(cut+1) ->
YC QG.entry_call start(cut+1) ->YvN start cut ->
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut+1<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->YbS(dec_clock x)y j ->
(YiEn x ->YeP x y bs tx msg fence first) ->
YbR start y/\Ynr bs tx msg fence first y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Keys Step Pass.
split;[exact(YiEm input ctxt s0 k cut D Layout U P Res head x y j H Pre On Run Ony Low Bx Cost Step)|].
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEl input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeb x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaK x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(classic(YiEn x))as[Yes|No].
- exact(Yi0M bs tx msg fence first start x y child rec parent prev rest Bx C R5 R6 Obs(Pass Yes)Keys).
- inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
assert(Ct:YaK y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T);injection T as<- <- <-.
exact(Ypy x y parent prev _ _ More(proj1(YpO _ _ _ _ _ Sub))Obs). }
apply(Yi0C bs tx msg fence first y parent prev rest Ct).
intros p r I Tag;exfalso;apply No.
exists child,rec,((parent,prev)::rest),p,r;split;[exact C|split;[exact I|]].
rewrite<-Tag;symmetry;apply Obs;exact(proj1(YpO _ _ _ _ _ Sub) (p,r)I 16 ltac:(cbn;tauto)).
Qed.

Definition YiEp {F}(start head:state 64 F)cut bs tx msg fence first:=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->YbS(dec_clock x)y j ->
(YiEn x ->YeP x y bs tx msg fence first) ->
YbR start y/\Ynr bs tx msg fence first y.

Definition YiEq {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
(YbS(dec_clock x)y j ->YiEn x ->YeP x y bs tx msg fence first) /\
(~YbS(dec_clock x)y j ->forall pc(b:word 8),
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
let a:=Ybm(Ya5(dec_clock x))pc in
~YeJ a b ->List.In(w2n b)Yfw ->~Ymr a(w2n b) ->
reached driver head YA a ->
forall u,evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
YbR start y/\Ynr bs tx msg fence first y).

Lemma YiEr {F}(start head:state 64 F)cut bs tx msg fence first Live:
YiEp start head cut bs tx msg fence first ->
YiEq start head cut bs tx msg fence first Live ->
Yi0h start head cut bs tx msg fence first Live.
Proof.
intros Cleanup Effects x y j Pre On Run Next Lx Ly Time W Bank Keys Cases.
destruct(Effects x y j Pre On Run Next Lx Ly Time W Bank Keys)as(Pop&Dispatch).
destruct(classic(YbS(dec_clock x)y j))as[C|NC].
- exact(Cleanup x y j Pre On Run Next Time W Bank Keys C(Pop C)).
- destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
exact(Dispatch NC pc b Pc Fetch No Writer Bad Site u Call End).
Qed.
End QPH.

Module Qrt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qe7 BBCall QbRM QtI QkP Qhh QY QbRG Qh7 QcZ QbY Qkb Qs2 QbP Qkt Qba Qi8.
Import QmE QcNS QaR QaF.
Open Scope N_scope.
Local Opaque evaluate.

 
Definition YiEs {F}(a u:state 64 F)bs tx msg fence first:=
forall ev rec tail child fresh m,
YaK a ev rec tail ->YaK u child fresh((ev,rec)::tail) ->
YiQ u fresh ev rec(n2w 2)m ->
exists key,Yj u m 32=panSem.Word key/\
w2n child+280<=w2n(m+n2w 32)%w/\Ycb u bs tx msg fence first key.

 
Definition YiEt {F}(a u:state 64 F)bs tx msg fence first:=
forall key,YiAd a u key ->Ycb u bs tx msg fence first key.

Lemma YiEu {F}(a u:state 64 F)bs tx msg fence first:
YiAe a u ->YiEt a u bs tx msg fence first ->
YiEs a u bs tx msg fence first.
Proof.
intros(c&r&cm&key&Act&Cur&_&_&Slot&Addr&Above&Trace)Hold
ev rec tail child fresh m Ca Cu Link.
pose proof Cu as(E&R&_);unfold YF in Act.
rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
rewrite(proj2(proj2(proj2 Link)))in Slot;injection Slot as<-.
exists key;split;[exact Addr|split;[exact Above|]].
exact(Hold key Trace).
Qed.

Lemma YiEv(start a u:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec tail root stack:
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
qbb a ev rec u \/YUk start a a u ev rec tail lower/\YiEs a u bs tx msg fence first ->
YeP a u bs tx msg fence first ->
Ynr bs tx msg fence first a ->Ynr bs tx msg fence first u.
Proof.
intros C Nest[((Out&Obs) &_)|((Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_) &New)]Pass Keys.
- pose proof(proj1 Out)as(E&R&_).
exact(Yi0E bs tx msg fence first a u ev rec tail root stack C Nest E R Obs Pass Keys).
- pose proof(proj1(YpO _ _ _ _ _ Nest))as Links.
pose proof(Ypy a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaK u child fresh((ev,rec)::tail))
by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
refine(Yi0G bs tx msg fence first a u ev rec tail root stack child fresh
C Nest Next Obs Pass _ Keys).
intros Tag pm Field.
pose proof Link as(_&_&T&Fld).
rewrite T in Tag;injection Tag as Eq;subst kind.
rewrite Fld in Field;injection Field as<-.
exact(New ev rec tail child fresh m C Next Link).
Qed.

Definition YiEw {F}(a u:state 64 F)(v:N):=
List.In v YnS/\
((v=244 \/v=250) ->exists z,YgBO a z v/\u=set_locals(locals a)z) /\
(v=242 ->exists z,YgBf a z/\u=set_locals(locals a)z) /\
(v=241 ->exists z,YgBj a z/\u=set_locals(locals a)z) /\
((v=240 \/v=245) ->exists z,Y5u a z v/\u=set_locals(locals a)z).
End Qrt.

Module Qe4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 BBCopy QLn QkP Qi4 QfY Qdg Qt4 Qvr Qj8 QaJ Qc4 QaX Qbe Qb4 Qak QjT QbB Qa4 QaL Qjo QaE Qcu QAt QJ Qkt QPH QN QAu Qat Qru QuP Qil Qjk.
Import Qrt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Lemma Yxq v:List.In v Yfw ->
v<>86/\v<>87/\~List.In v YfUX/\v<>81/\v<>82/\v<>83/\
v<>243/\v<>253/\~List.In v[55;57;62;94;82;83] /\v<>32.
Proof.
assert(Checked:forallb(fun x=>negb(existsb(N.eqb x)(YfUX++[86;87;81;82;83;243;253;55;57;62;94;32])))Yfw=true)
by(vm_compute;reflexivity).
intros I;pose proof(proj1(forallb_forall _ _)Checked v I)as N.
apply negb_true_iff in N.
assert(Not:~List.In v(YfUX++[86;87;81;82;83;243;253;55;57;62;94;32])).
{ intro Yes;apply Bool.diff_false_true;rewrite<-N;apply existsb_exists;exists v;split;[exact Yes|apply N.eqb_refl]. }
rewrite in_app_iff in Not;cbn[List.In]in Not|-*;intuition congruence.
Qed.

Lemma YBg {F}(x y:state 64 F)j pc(b:word 8):
let a:=Ybm(Ya5 x)pc in
eval x(Yba(strlit "ev")0)=Some pc ->eval a Yaq=Some(ValWord(w2w b)) ->
~YeJ a b ->List.In(w2n b)Yfw ->Yq5 x y j.
Proof.
intros a Pc Fetch No Writer.
destruct(Yxq _ Writer)as(J&Ji&Ar&LoadN&Wide&Narrow&_).
assert(Bad:YpZ(w2n b)=false).
{ destruct(YpZ _)eqn:E;[exfalso;apply No;left;exact(YfMg b E)|reflexivity]. }
assert(Code:forall v,v<256 ->eval a Yaq=Some(ValWord(n2w v)) ->w2n b=v).
{ intros v Small Fv;unfold w2w in Fetch;rewrite Fv in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as B;change(dimword 8)with 256 in B.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
assert(Other:forall(c:word 8),eval a Yaq=Some(ValWord(w2w c)) ->w2n b=w2n c).
{ intros c;apply Code;exact(w2n_lt c). }
split;[split;[split;[split|]|]|].
- right;split;[right;exists pc,b;tauto|].
intros(p&c&P&G&I);rewrite Pc in P;injection P as<-;apply Ar;now rewrite(Other c G).
- right;intros(p&P&G);rewrite Pc in P;injection P as<-;exact(LoadN(Code 81 ltac:(lia)G)).
- right;intros((p&P&G) &_);rewrite Pc in P;injection P as<-;exact(Narrow(Code 83 ltac:(lia)G)).
- right;intros((p&P&G) &_);rewrite Pc in P;injection P as<-;exact(Wide(Code 82 ltac:(lia)G)).
- right;intros(p&c&P&G&ev&E&Short);rewrite Pc in P;injection P as<-.
apply No;right;right;exists ev;split;[exact E|].
unfold w2w;rewrite(Other c G);exact Short.
Qed.

Import HostMemory.
Definition YNI {F}(a:state 64 F)(v:N):=v=71 \/v=255 \/v=93 \/v=84 \/v=85 \/
(v=49 \/v=63) \/v=59 \/ (v=60/\Yd8 a) \/ (List.In v YmX/\Yd8 a).
Definition YqB(start:state 64 HostMemory.HostMemory)lower:=
dispatch_ready 71 YiAq start lower/\
(forall byte,List.In byte YmX ->dispatch_ready byte YiBc start lower) /\
dispatch_ready 255 Yvt start lower/\
dispatch_ready 93 Yi24 start lower/\
dispatch_ready 84(Y1g start)start lower/\
dispatch_ready 85(YwT lower)start lower/\
YS0[60;59]start lower.

Definition YiEx {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
(YbS(dec_clock x)y j ->YiEn x ->YeP x y bs tx msg fence first) /\
(~YbS(dec_clock x)y j ->forall pc(b:word 8),
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
let a:=Ybm(Ya5(dec_clock x))pc in
~YeJ a b ->List.In(w2n b)Yfw ->~Ymr a(w2n b) ->
reached driver head YA a ->
forall u,evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
((YNI a(w2n b) \/List.In(w2n b)YnS) ->YeP a u bs tx msg fence first) /\
(~YNI a(w2n b) ->YbR start y ->
(YiEw a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiEt a u bs tx msg fence first) /\
(~List.In(w2n b)YnS ->Ynr bs tx msg fence first y))).
End Qe4.

Module QcP6.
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
Import asm.
Import QbXw QY Qk4 Qj8 Qb3 QZ Qap Q0y QaU QpW QQ Qe8 Qab QcOF QcOJ QN Qkl QbDM Qav Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YiEy {F} base0 off(s t:state 64 F)ev rec err:
mapped s ->YH ev ->YQD ev base0 off ->w2n rec+104<=w2n ev ->Y8 s ->child_arena s rec ->
Yay s ev rec ->
evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->Yj t base0 off=Yj s base0 off.
Proof.
intros M Fr Loc Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfSo s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Ydw s u ev rec).
{ apply(Yfyl s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
assert(Il:Yj last base0 off=Yj u base0 off).
{ destruct Cases as[->| ->].
- exact(YiCo base0 off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch eq_refl).
- assert(Gu:Y8 u)by(unfold Y8,YaL in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in*;rewrite Gl;exact Ar).
apply(proj2(YgSb u last rec err Mu Gu Au Branch));destruct Loc as[(-> & ->)|Low];[right|left;lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yj in Il|-*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),Il.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiCm ev base0 off _ Fr Loc);lia.
Qed.

Lemma YiEz {F} base0 off(s t o:state 64 F)ev rec r:
mapped s ->YH ev ->YQD ev base0 off ->w2n rec+104<=w2n ev ->rjbL o ev rec s ->
evaluate(Ybn,s)=(r,t) ->Yaf r ->
(r=Some(panSem.Return(ValWord(n2w 1))) ->Yj t base0 off=Yj s base0 off) ->
Yj t base0 off=Yj s base0 off.
Proof.
intros M Fe Loc Gap((Sen&_) &_&Aen)Run Fl Success.
destruct r as[[| | | |flag|tag err|evt]|];try contradiction Fl.
- destruct(classic(flag=ValWord(n2w 1)))as[->|Rej];[apply Success;reflexivity|].
exact(YiCp base0 off s t ev rec flag M Fe Loc Gap Sen Run Rej).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Ca:child_arena s rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(YiEy base0 off s t ev rec err M Fe Loc Gap Aen Ca Sen Run).
Qed.
End QcP6.

Module QcP7.
Import QaN QcOF.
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
Import QaB Qxg Q7r QbfK Qch QxQ QjP QY QT Qk4 QU Qb3 Qap Qf5 QDW QaU QCd QJd QD5 QQ1 Qbq QbNF Qkb QpW QaN QQ Qe8 Qbm Qab QcO0 QJ Qac Qag QcOK QWR QcP6 QN QkM QRT QcK.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiF0 base off(e t:S)ev rec op r:
(op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
(forall pre rr,evaluate(YeA op,e)=(rr,pre) ->YaW rr ->
rjbL e ev rec pre/\Yj pre base off=Yj e base off) ->
paid_ready e(Yaz op) ->
evaluate(Yh(Yaz op),e)=(r,t) ->Yaf r ->
(forall en mid,reached(Yh(Yaz op))e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->YzY en ->
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(YeA op,e)=(None,pre) ->
caller_path YbX tgt v(Yh(Yaz op))e ->
Yy pre=Yy v ->Yy en=Yy v ->YEh v en ->
Yj mid base off=Yj en base off) ->
Yj t base off=Yj e base off/\
(forall err,r=Some(Exception evm_tag err) ->Yay t ev rec).
Proof.
intros Op M Fe Gap Loc Prefix Ready Run Fl Success.
set(p:=Yh(Yaz op))in*.
assert(Cut:exists tgt reject pay,prefix_target YbX nil p=Some tgt/\
tgt=Seq(If Yzr reject pay)QDW.after_started/\
QcK.falls_through(If Yzr reject pay)=true/\
(reject=YyZ \/reject=YBw) /\(pay=cc_pay \/pay=YuT)).
{ unfold p;destruct Op as[->| ->].
- exists YRq,YBw,YuT;destruct call_cut as(C&Sh&Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YRr,YyZ,cc_pay;destruct cc_cut as(C&Sh&Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt&reject&pay&Cut0&Sh&FT&Kr&Kp).
assert(PathCase:evaluate(YeA op,e)=(r,t) \/
exists u last,caller_path YbX tgt u p e/\reached p e tgt u/\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(YgF _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YDo _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaW r)by(destruct r;exact Fl||contradiction).
destruct PathCase as[Early|(u&last&Path&Site&Bind)];[destruct(Prefix t r Early Flow)as((B&_) &Pointer);exact(conj Pointer(fun _ _=>proj1 B))|].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:Yj u base off=Yj e base off)by(unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot).
rewrite<-K;unfold Yj;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If Yzr reject pay,u)=(None,m) /\
evaluate(QDW.after_started,m)=(r,last)) \/
exists err,evaluate(If Yzr reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaD _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_&Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m&IfRun&TailRun)|(err&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:Yay m ev rec ->Yj m base off=Yj u base off ->
Yj last base off=Yj u base off/\ (forall err,r=Some(Exception evm_tag err) ->Yay t ev rec)).
{ intros St Same;split.
2:{ intros err _;apply(Yer last t ev rec(f_equal(@Yy HostMemory.HostMemory)Exit)).
exact(proj1(YMp m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)). }
rewrite<-Same;destruct(YiCX m ev rec base off Fe Gap St Loc)as(Cls&_&Words&Apart&_).
exact(YfAn _ m last ev rec 1 _ _ started_tail_checked Mm Fe Gap Words Apart Cls TailRun Flow). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
refine(Tail _(YiCs base off u m e ev rec _ None Kr Mu Fe Gap Loc Q IfRun Logic.I)).
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfz2 u m e ev rec Mu Fe Gap Q IfRun))).
*exact(proj1(proj1(YfzD u m e ev rec Mu Fe Gap Q IfRun))).
+destruct(Yg0K pay _ _ _ _ Kp(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
assert(Keep:Yj mid base off=Yj en base off).
{ apply(YiEz base off en mid e ev rec _ Men Fe Loc Gap Ien Call Logic.I).
intro One;rewrite One in Call;refine(Success en mid Inner Ien _ Call pre u tgt Exec Path Data MGen Addresses).
exact(Y2X _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data)). }
assert(Km:Yj m base off=Yj u base off).
{ unfold Yj in Keep|-*;now rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),Keep,(f_equal fst MGen:memory en=memory u). }
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
*assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y1Z m last _ Hs TailRun)as(v& ->).
split;[rewrite(QDW.started_skip m last v Hs TailRun);exact Km|intros err Bad;discriminate Bad].
*refine(Tail _ Km);apply(Yer mid m ev rec(f_equal(@Yy HostMemory.HostMemory)SFm)).
exact(proj1(proj2(Yfyq en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej))).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+split;[exact(YiCs base off u last e ev rec _ _ Kr Mu Fe Gap Loc(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl)|].
intros err0 _;apply(Yer last t ev rec(f_equal(@Yy HostMemory.HostMemory)Exit)).
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfz3 u last e ev rec err Mu Fe Gap Q IfThrow))).
*exact(proj1(proj1(YfzE u last e ev rec err Mu Fe Gap Q IfThrow))).
+assert(H:exists en mid,reached p e(Yh guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl last=Yl mid).
{ destruct Kp as[->| ->];[exact(YfZS _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YfZf _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en&mid&Inner&MGen&Throw&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(YiEz base off en mid e ev rec _(path_mapped _ _ _ _ M Inner)Fe Loc Gap Ien Throw eq_refl ltac:(intro Bad;discriminate Bad))as Keep.
split.
*unfold Yj in Keep;now rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),Keep,(f_equal fst MGen:memory en=memory u).
*intros err0 _;apply(Yer mid t ev rec(f_equal(@Yy HostMemory.HostMemory)(eq_trans Exit SF))).
destruct Ien as((Sen&_) &_&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(stkbase&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(proj1(Yfyy en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)).
Qed.

Definition YiF1(e t:S)ev rec op r Op M Fe Gap:=
YiF0 ev 112 e t ev rec op r Op M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcP7.

Module QcP8.
Import QaN QxQ Q7r QcOF Qxg QbfK Qbq QpW.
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
Import Qef Qb8 QY QT QU QeZ Qb3 QaJ Qap QcNL Qf5 QbM Qaj QaU QbES Qrk QQ QbT Qe8 Qbm Qab QcO0 Qai QaE QJ Qac Qag QcP7 QcOw QWR Qiu Qaa QaI QN QG Qat Qgy QiE Qav.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiF2 base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->paid_ready h(Yaz op)) ->
YQD ev base off ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre rr,evaluate(YeA op,h)=(rr,pre) ->YaW rr ->
rjbL h ev rec pre/\Yj pre base off=Yj a base off) ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall en mid,reached(Yh(Yaz op))h(Yh guestFn_generic_call)en ->
rjbL h ev rec en ->YzY en ->
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
forall pre v tgt,evaluate(YeA op,h)=(None,pre) ->
caller_path YbX tgt v(Yh(Yaz op))h ->
Yy pre=Yy v ->Yy en=Yy v ->YEh v en ->
Yj mid base off=Yj en base off) ->
Yj u base off=Yj a base off.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready Loc PreKeep Success.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Op:op=241 \/op=242 \/op=244 \/op=250)by tauto.
assert(HandlerCase:forall h t' r,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
evaluate(Yh(Yaz op),h)=(r,t') ->Yaf r ->
Yj t' base off=Yj a base off/\
(forall err,r=Some(Exception evm_tag err) ->Yay t' ev rec)).
{ intros h t' r AtH En Run Fl.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yj h base off=Yj a base off)by(unfold Yj;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
refine(YiF0 base off h t' ev rec op r Test Mh Fe Gap Loc _(Ready h AtH En)Run Fl _).
- intros pre rr Pre Flow;rewrite Slot.
exact(PreKeep h AtH En pre rr Pre Flow).
- exact(Success h AtH En). }
pose proof(YiO YA a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 a(n2w op))=Yi)by exact(proj1 M).
destruct(YiCX a ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(YaN YI YA a)as(kk&W).
destruct(Yhj a u(n2w op)kk(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfZY _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
pose proof(proj1(HandlerCase h t' _ AtH En HRun Logic.I))as Slot.
change(Yj z base off=Yj a base off).
unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Slot.
- destruct(YfZZ _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
destruct(HandlerCase h t' _ AtH En HRun eq_refl)as(Keep&St).
assert(Slot:Yj z base off=Yj a base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Keep. }
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yer t' z ev rec MGz(St exn eq_refl))as Sz.
pose proof(YQ _(Ya0 a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.

Lemma YiF3 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->paid_ready h(Yaz op)) ->
Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
refine(YiF2 ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready(or_introl(conj eq_refl eq_refl))_ _).
- intros h AtH En pre rr Pre Flow.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
exact(YiEJ input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Root AtH Call Low Test Mh En Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Pre Flow).
- intros h AtH En en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(Yn _ _ _ _ _ _ AtH Inner)as At.
destruct(YiAH input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Root At)(path_mapped _ _ _ _ M At)(proj2(proj2 Live))Fe Gap(proj1(proj1 Live))(or_intror Rows)U P
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Call ReturnG))ReturnG)
as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent.
Qed.
End QcP8.

Module QjM.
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
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import QeC QbRO Qjj QfA QtI QbRP QkN QcLX Qb5 QvQ QU QjC Qcc Qdq QaM Qev QeA Qcn QjS Qai QjJ Qer Qew QdK QJ QwL Qis Qcy QN QwO Qxl QG Qwo Qnh QlU Qam QbPI QCV QcM5 QbU Qao QT Qac QqV QbRL Qqk QVe QpW Qbw QaJ QEw QbRG Qaj QjE Qk5 QQ Qab Quq QbRR QcDy QcFy Q0n QZr QcNp QcNr QcNt QcLS QcNu Qsz.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import QwN QbEK QO5 Qfv Qid Qrk QaI Qb8 QiE QaL QbB Qa4 Qbe QaX Qdg QaE Qat Qb4 QAu Qc4 BBCopy Qak Qjo Qb3 Qap.
Import ListNotations.


Import QnI Q8U QPy QbRQ QcO Qpa.

Import QcM6.

Import QeC BBCall QbRM QfA BBCopy QtI QkN Qb5 Qdg QvQ QjC QbRG Qvr QaJ Qc4 QaX Qbe Qb4 Qak QeA QcJp QbB Qcn Qa4 QaL Qjo QjS Qai QaE QjJ Qer Qew QdK QwL Qis Qcy QwO Qxl QAu QG Qat Qwo Qnh Qu7 QuP Qil QcNk QlU QCV QtU Qav.
Import Qab QQ Qaj QN QJ QcNl QcKy QbNn Qac Qb3 Qap Qjk QjT QcNm QcJv Qe7 QbM Quk Qs2 QbY QbP Qkb Qau Qqk Qy3 QcNM QbT.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QbRM BBCall Qbr QxQ Qvh Q0U QVp.
Import Qvc QcM8 Qsz QcMA QPx QcMB QcMC QcMH Q7g Qxg Qf5 QaF QgL QVg QZs QbVz Qef QY Qgr Q7X QcMI QkP.

Import Qkz.
 
Import Qj8 QtU QcNx QcNy QcO0 QcO1 QbfK Qaa QcO2 QbfC QdF QaN Qka Qwn.

Definition YBk(start:state 64 HostMemory.HostMemory)lower:=
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,Yay a ev rec ->YH ev ->w2n rec+104<=w2n ev ->
exists bs pl rows n bo arr tx log builder msg fence first,
Yam a bs pl rows n bo arr tx log builder msg fence first/\
Ybg a ev msg/\YcB bs tx msg fence first x ev/\
(Yad a ev ->Y8(dec_clock x) ->
forall h pre,reached YA a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(Ya0 a(n2w(w2n op))) ->
evaluate(before_mark YbX(Yh(Yaz(w2n op))),h)=(None,pre) ->
lower<=clock pre ->
YYk x pre ev bs tx msg fence first/\
Ybu pre bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log)).

Lemma YiF4 start lower:
YBk start lower ->Yi80 start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap.
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.

Lemma YiF5 start lower:
mapped start ->YBk start lower ->YiC9 start lower.
Proof.
intros M All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb h AtH En pre v tgt Prefix Path Data.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
assert(Op:w2n op=241 \/w2n op=242)by(cbn[List.In]in I;intuition congruence).
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
assert(Low:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
rewrite Ey in Cut;change(lower<=clock u)in Cut.
destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Low)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mh.
refine(YX3 h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mh Fr _ Path Tables Journal _).
- destruct Op as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YKf 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x pre addr Reg Key))
as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QjM.

Module QcP9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhh Qxg QbNb Q7r QM1 Qef Qsk QxQ QY QT Qap QaF Qf5 Qm5 QaN QQ Qbm QJ Qag QcNK QmS QN QdF Qkl Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition YiF6 {F}(h pre:state 64 F)ev root:=
exists bs pl rows n bo arr tx log builder fence first,
sourceBase<=w2n bs/\Ybu pre bs pl rows n bo arr tx log builder root fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
exists pm addr,Yj h ev 112=panSem.Word pm/\Yg0D ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\Yj pre pm 32=panSem.Word addr/\
(YcL bs addr \/Ycb pre bs tx root fence first addr).

Lemma YiF7(h pre u en:S)ev op root tgt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->
evaluate(YeA op,h)=(None,pre) ->
caller_path YbX tgt u(Yh(Yaz op))h ->
reached(Yh(Yaz op))h Ybn en ->
Yy pre=Yy u ->Yy en=Yy u ->YEh u en ->
YiF6 h pre ev root ->YiAF en root.
Proof.
intros Op M Fr Ev Prefix Path Reach Data Same0 Args
(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&Tables&Log&Key).
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
destruct(YXM h pre u en ev _ tgt bs tx root fence first Kind M Fr Ev Path Data Args Key)
as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D&_&B&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;split;[exact Low|].
assert(Pass:forall addr,Ycv bs tx root fence first pre addr ->Ycv bs tx root fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yb9 pre en bs tx root fence first addr _ K).
intros owns R.
refine(YiS pre en bs tx root fence first owns R _ _ _ _).
- rewrite D;exact(YbD _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+rewrite D;exact(YbD _ _ _ _ Reach).
+rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
split;[exact Log|];exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))).
Qed.
End QcP9.

Module QcPA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid QbRQ Qjj BBCopy QbfC Qef Qdg Qka QY Qb3 QaJ Qc4 QaX Qbe Qap Qb4 Qak QaF QbM Qaj QaM QO5 QcO QbB Qa4 QQ QbT QaL Qjo Qab QZs Qkz Qai QaE QJ Qgr Qe4 QcP8 Qwn Qaa QN QjM QAu QG Qat QpI Qil QnI QtU Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Import QT QU Qac Qxg QbfK Qbq QpW Qf5 QcO0 Qef QcOF QcOw Qbm QS8 QaJ Qhh QdF Qm5 QbU QjE Qao Qb8 QiE QaI Qrk.
Definition YiF8 {F}(a:state 64 F) (op:N)ev rec root:=
forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall site f args,(Ydr YhW f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->YN site f args ->
YiEF h op ev rec root 32 site f args.
Definition YiF9 {F}(a:state 64 F) (op:N)root:=
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre rr,evaluate(YeA op,h)=(rr,pre) ->YaW rr ->
Yj pre root 32=Yj a root 32).
Import QcNL QcNK QcP9.
Definition YiFA {F}(a:state 64 F) (op:N)ev lower root:=
forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
YiF6 h pre ev root.

Definition YiFB {F}(a:state 64 F) (op:N)ev lower root:=
YiF9 a op root/\YiFA a op ev lower root.

Lemma YiFC input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Yhyu a msg ->YiF8 a op ev rec msg ->YiF9 a op msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Root Writers h AtH En pre rr Exec Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mh.
exact(proj2(YiEI msg 32 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Op Mh En Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec Flow
(or_intror(Yhyw a msg Root))
(fun site f args W Ne H=>or_intror(Writers h AtH En site f args W Ne H)))).
Qed.

Lemma YiFD input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YmD start lower ->YqB start lower ->YBk start lower ->
forall head x y j,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
Yq5(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\Yd8(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->y=YjJ(dec_clock x)u pc ->
eval a Yaq=Some(ValWord(w2w op)) ->
(w2n op=241 \/w2n op=242) ->
forall ev rec,Yay a ev rec ->Yad a ev ->YH ev ->
w2n rec+104<=w2n ev ->Y8 a ->
forall base off,((base=ev/\off=112) \/
(off=32/\Yhyu a base/\YiFB a(w2n op)ev lower base)) ->
Yj u base off=Yj a base off.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena base off Mode.
pose proof(YiBA _ _(YiBC _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YI5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
Lop ev rec Ex Fr Gap)
as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi7z a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(YpS bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcB bs tx msg fence first a ev)by exact(YfT bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached YA a(Yh(Yaz(w2n op)))h ->
Yl h=Yl(Ya0 a(n2w(w2n op))) ->paid_ready h(Yaz(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(YAY _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as Mhandler.
refine(YX3 h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YKf 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En
(Ycl a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells)
(fun pm addr Ptr Field Key=>Ylm bs tx msg fence first x pre addr Reg Key))
as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
destruct Mode as[(-> & ->)|(-> &Root&Pre&Success)].
- exact(YiF3 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready).
- refine(YiF2 base 32 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready(or_intror(Yhyw a base Root))_ _).
intros h AtH En pre rr Exec Flow.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))as MhSite.
exact(conj(proj1(YiEJ input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre rr
D U P Site AtH Body Low Lop MhSite En Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Exec Flow))
(Pre h AtH En pre rr Exec Flow)).
intros h AtH En en mid Inner Ien Rows Call pre v tgt Prefix CutPath Data MGen Args.
pose proof(Yn _ _ _ _ _ _ AtH Inner)as Path.
pose proof(Yn _ _ _ _ _ _ Site Path)as Visit.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ CutPath))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.

destruct(YAY _ _ _ _ _ CutPath)as(w&RunW&L).
unfold YeA in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia. }
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex))).
exact(proj1(generic_publication_records input ctxt s0 k lower en mid ev rec
D Visit(path_mapped _ _ _ _ M Visit) (proj2(proj2 Ien))Fr Gap(proj1(proj1 Ien))
(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Path Body Call))Call)
base Rows(YiF7 h pre v en ev(w2n op)base tgt Lop
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site AtH))Fr Ev Prefix CutPath Inner Data MGen Args
(Success h AtH En pre Prefix Time))).
Qed.
End QcPA.

Module QcPB.
Import QOO QdF QgL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg Qef Qb8 QT Qb3 Qan QaJ Qap Qf5 QbM Qaj Qrk QQ Qab QZs QcOx Qai QJ Qac QcPA Qaa QaI QN QG QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiFE input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached YA a(Yh(Yaz op))h ->
Yl h=Yl(Ya0 a(n2w op)) ->
forall pre,evaluate(YeA op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
YiFA a op ev lower msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
destruct(YiEL input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
exact(conj(N.le_trans _ _ _ Base(proj1 Lay))(conj Tables(conj Journal Key))).
Qed.
End QcPB.

Module QcPC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxg QPx QxQ Qb8 QY QT Qpa QU QPy Qb3 QaJ Qap QAX Qf5 QaU Qrk Qsz QQ Qab QcM9 QVp Qai Qao QJ Qac Qag QcOd Qaa QN QG Qam QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiFF input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
Yj fin msg 32=Yj v msg 32.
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
refine(YiDj input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key
D U Saved(Yn _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcPC.

Module QcPD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3s Qxg Qef QPx QxQ Qb8 QY QT Qpa Qkd Qnk QPy Qb3 QaJ QZ Qap QbU QAX Qf5 QbM QaU Quo Qrk QpW Qsz QQ QbT QjE Qab QcMN Q7W Q0U Qai Qaf Qao QJ Qac Qag QcPC QcOd Qaa QaI QN QkE QG Qam QPu QiE Qav Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiFG input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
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
forall x p ls rt res fin,reached(YeA 241)e site x ->rjbL e ev rec x ->
QJ.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yaf res ->
Yj fin msg 32=Yj x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Live Enter Run Fl.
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
destruct(YeV x ev rec(proj1(proj1 Live)))as(sp&Spen&SpLo&SpRec).
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yi7c input ctxt s0 k inner fin rv lower ev sp bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _ Order(proj1 Range)(proj2 Range)
Arg Ien Spen(proj1 Fe)ltac:(lia))as(_& (Keep&_) &_).
exact Keep.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.

Lemma YiFH input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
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
forall x p ls rt r z,reached(YeA op)e site x ->rjbL e ev rec x ->
QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YQM input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YQq f W Ne Nw);contradiction.
- intros x p ls rt r z At _ En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiDl input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiFF input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiFG input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcPD.

Module QcPE.
Import Qbq.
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
Import QY QT Qb3 Qap QbU QbM QDW QaU Q7S QRo QpW QaN QQ QjE Qbm Qab QoU Qao QJ Qbw Qag QcOF QWR Qk5 QN QG QkM Qav.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YiFI base off(start e t:S)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
(forall pre rr,evaluate(YdK(Yh f0),e)=(rr,pre) ->
YaW rr ->launch_cell e ev rec base off pre) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh f0,e)=(r,t) ->Yaf r ->
(forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->Yl7 en ->
evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->
Yj mid base off=Yj en base off) ->
Yj t base off=Yj e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc PrefixCells Sx Bf Ba Run Fl Generic.
assert(K:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
assert(Prefix:forall pre en:S,evaluate(YdK(Yh f0),e)=(None,pre) ->
Yy pre=Yy en ->launch_cell e ev rec base off en).
{ intros pre en Pre Data.
destruct(PrefixCells pre None Pre Logic.I)as(Ipre&Slot).
split;[exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory en);exact Slot. }
destruct r as[[| | | |ret|tag err|evt]|];try contradiction Fl.
- destruct(YfSm op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Call Logic.I).
destruct(classic(flag=ValWord(n2w 1)))as[Success|Rej].
+unfold Yj;now rewrite(f_equal(@memory 64 _) (One Success):memory t=memory mid).
+pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfyq en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_&Bm).
assert(Sp:Yay post ev rec)by exact(Yer mid post ev rec(f_equal(@Yy HostMemory.HostMemory)Fp)(proj1 Bm)).
destruct(YiCX post ev rec base off Fe Gap Sp Loc)as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Fp:memory post=memory mid).
exact(YfAn _ post fin ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Logic.I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfSn op _ e t err Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&Inner&Qg&Throw&End)].
+exact(proj2(PrefixCells t _ Early eq_refl)).
+destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Throw eq_refl).
unfold Yj;now rewrite(f_equal(@memory 64 _)End:memory t=memory mid).
Qed.

Theorem YiFJ base off(start e t:S)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(launch_cell e ev rec base off)site f args) ->
Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yh f0,e)=(r,t) ->Yaf r ->
(forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->
rjbL e ev rec en ->Yl7 en ->
evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->
Yj mid base off=Yj en base off) ->
Yj t base off=Yj e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Sx Bf Ba Run Fl Generic.
assert(Ie:launch_cell e ev rec base off e)by(exact(conj(conj(conj Sx(fun a _=>eq_refl))(conj Bf Ba))eq_refl)).
refine(YiFI base off start e t f0 ev rec r Kind Cs Root M Fe Gap Loc _ Sx Bf Ba Run Fl Generic).
intros pre rr Pre Flow.
exact(YiCc base off start e pre e f0 ev rec rr Kind Cs Root M Fe Gap Loc Writers Ie Pre Flow).
Qed.
End QcPE.

Module QcPF.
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
Import QY QT QU QbRG QeZ Qb3 QaJ Qap QbU QbM QaU QRo QpW QQ QjE Qbm QaE QoU QbEP Qao QJ Qbw Qac Qag QcNJ QcOF QcPE QWR Qk5 Qiu Qaa QN QG Qat Qd8 Qgy Qav.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YiFK base off(start s t:S)ev rec op:
(op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YQD ev base off ->
Yay s ev rec ->Yad s ev ->Y8 s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->
Yl e=Yl(Ya0 s(n2w op)) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached YA s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->
Yl e=Yl(Ya0 s(n2w op)) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(launch_cell e ev rec base off)site f args) ->
evaluate(YA,s)=(None,t) ->
(forall h en mid flag,reached YA s(Yh guestFn_generic_call)en ->
quiet_path s en ->Yy h=Yy s ->rjbL h ev rec en ->Yl7 en ->
evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yaf flag ->
Yj mid base off=Yj en base off) ->
Yj t base off=Yj s base off.
Proof.
intros Op Cs Root Fetch M Fe Gap Loc Sx Bf Ba WW WT Call Generic.
pose proof(YiO YA s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(Ya0 s(n2w op))=Yi)by exact(proj1 M).
destruct(YgBN op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yl h=Yl(Ya0 s(n2w op)) ->
Yy h=Yy s/\mapped h/\Yay h ev rec/\Yad h ev/\Y8 h).
{ intros h En.
assert(MGh:Yy h=Yy s)by exact(f_equal(@Yy HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yer s h ev rec MGh Sx)|split;[exact(Yen s h ev MGh Bf)|]]]].
unfold Y8,YaL in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct(YiCX s ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w op)k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(Yet8 _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yj t' base off=Yj h base off).
{ refine(YiFJ base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun Logic.I _).
intros en mid flag Inner;exact(Generic h en mid flag(Yn _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yj z base off=Yj s base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
exact Slot.
- destruct(YfZ9 _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yj t' base off=Yj h base off).
{ refine(YiFJ base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun eq_refl _).
intros en mid flag Inner;exact(Generic h en mid flag(Yn _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yj z base off=Yj s base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
destruct(Yfyz start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
assert(MGz:Yy z=Yy t')by exact(f_equal(@Yy HostMemory.HostMemory)HEnd).
pose proof(Yer t' z ev rec MGz St)as Sz.
pose proof(YQ _(Ya0 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Words _ Hand);exact Slot.
Qed.
End QcPF.
