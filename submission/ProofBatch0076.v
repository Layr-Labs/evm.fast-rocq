From Candidate Require Import ProofBatch0054 ProofBatch0051 ProofBatch0043 ProofBatch0023 ProofBatch0022 ProofBatch0006 ProofBatch0075 ProofBatch0009 ProofBatch0000 ProofBatch0018 ProofBatch0069 ProofBatch0012 ProofBatch0035 ProofBatch0004 ProofBatch0045 ProofBatch0038 ProofBatch0024 ProofBatch0047 ProofBatch0033 ProofBatch0013 ProofBatch0014 ProofBatch0005 ProofBatch0064 ProofBatch0042 ProofBatch0070 ProofBatch0001 ProofBatch0015 ProofBatch0073 ProofBatch0025 ProofBatch0026 ProofBatch0003 ProofBatch0059 ProofBatch0052 ProofBatch0060 ProofBatch0037 ProofBatch0055 ProofBatch0036 ProofBatch0034 ProofBatch0030 ProofBatch0016 ProofBatch0039 ProofBatch0067 ProofBatch0056 ProofBatch0068 ProofBatch0028 ProofBatch0007 ProofBatch0046 ProofBatch0053 ProofBatch0057 ProofBatch0061 ProofBatch0072 ProofBatch0044 ProofBatch0049 ProofBatch0031 ProofBatch0008 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0011 ProofBatch0032 ProofBatch0074 ProofBatch0062 ProofBatch0019 ProofBatch0027 ProofBatch0041 ProofBatch0058 ProofBatch0065 ProofBatch0063 ProofBatch0071 ProofBatch0050 ProofBatch0040.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qiu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QaA Qbx QbT QbL QcJ Qdr Qkg QwL QY QT Qah QU Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan QZ Qcw QdQ QcI Qdg Qct QaN Qhy Qdf QbY QaI QaM QQ Qat Q0o Qa9 Qd8 Qab QaC Qdp QvB Qn0 QaY QbN QJ QbI QfL Qa8 Qaa QN Qc7 Qe2 Qaq Qar QcG Qad Qa4 Qdk Qam QiK Qav Qq3 Qaod QD6 Qi3 Qaeo Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition YVh {F}(s:state 64 F)(lo tab:word 64)size stride:=
exists hp a,Yo s hp /\aligned 3 hp=true /\w2n hp<=w2n Yy /\Y2r s hp tab size stride a /\
Ynz lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(YcT a)stride.
Definition Yr7(lo tab:word 64)(b:word 64)(len:N):=b=lo /\len=w2n tab-w2n lo.
Definition setter_family:=Eval vm_compute in fwd_iter 30(map strlit["trap_with";"htab_set"]).
Definition setter_member f:=memb f setter_family.
Example setter_keys:YapN setter_member Yhc(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YeOr {F}(s:state 64 F)heap lo tab size stride:
YHO s heap tab size stride(Yvl(Yr7 lo tab)tab stride) ->Yo s heap ->aligned 3 heap=true ->
w2n heap<=w2n Yy ->YVh s lo tab size stride.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Next & Two & Half & Ak & An & Ao & End)H Al Lim.
exists heap,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Lim|split]]].
- unfold Y2r;cbn[array_keys array_nodes array_order array_half YcT];unfold YcT;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;split;[exact Ready|split;[exact Next|exact Two]]]]]]].
- exact(Sep lo _(conj eq_refl eq_refl)).
Qed.

Section Insert.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkQ size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,Yct kv size a ->YA lo(w2n tab-w2n lo)a.
Hypothesis State:YVh u lo tab size stride.

Theorem Ydcj:
YVh t lo tab size stride /\
(forall a,YA lo(w2n tab-w2n lo)a ->memory t a=memory u a) /\
(exists hu ht,Yo u hu /\Yo t ht /\w2n hu<=w2n ht) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k Yhc ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold YapN in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(Yao _ _ Cl(Yh guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Out).
pose proof(YgU u hp tab size stride a Contents Base Str8)as Segs.
assert(Hend:w2n tab<=w2n hp)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
assert(Owns:forall b len,Yr7 lo tab b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len(-> & ->);lia).
assert(Sep:forall ks ns ord cap,Ynz lo(w2n tab-w2n lo)tab ks ns ord cap stride ->
Yvl(Yr7 lo tab)tab stride ks ns ord cap)by(intros ks ns ord cap O b len(-> & ->);exact O).
assert(He:Yo e hp)by exact H.
destruct Contents as(Half & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Next & Two)]).
- destruct(YbZc e z tab hp size stride(Yr7 lo tab)kv(n2w 1)v
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a);
split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Sep _ _ _ _ Out)]]]]]]]])
Owns He Lim Me Ht Hk Hv Body)as(Hz & Own & Kept).
split;[exact(YeOr z hp lo tab size stride Own Hz Al Lim)|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,hp;split;[exact H|split;[exact Hz|lia]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
- destruct(YcpJ e z tab hp kv(n2w 1)v size stride lanes(Yr7 lo tab)
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;
split;[exact(Sep _ _ _ _ Out)|split;[exact Ready|split;[exact Next|split;[exact Two|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|exact End]]]]]]]])
Owns ltac:(intros c Q;exists lo,(w2n tab-w2n lo);split;[split;reflexivity|exact(Cover c Q)])
Fit He Al Lim Base Width Str Me Ht Hk Hv Body)as((stop & Hz & Alz & Span & Own) & Kept).
split;[exact(YeOr z stop lo tab size stride Own Hz Alz(proj2 Span))|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,stop;split;[exact H|split;[exact Hz|exact(proj1 Span)]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
Qed.
End Insert.

 
Lemma created_state {F}(s:state 64 F)lo tab stop size stride:Yyf s tab stop size stride ->w2n lo+24<=w2n tab ->
YVh s lo tab size stride.
Proof.
intros(H & Al & (Lo & Hi) & ks & ns & ord & half & Lay & Head & Empty & Half & Ak & An & Ao & End & _)Gap.
pose proof Lay as((R1 & R2 & R3) & K1 & K2 & _).
exists stop,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Hi|split]]].
- unfold Y2r;cbn[array_keys array_nodes array_order array_half];unfold YcT;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;split;[exact Lay|split;[exact Head|exact Empty]]]]]]].
- unfold Ynz,YS;cbn[array_keys array_nodes array_order];lia.
Qed.

 
Definition Ybmt {F}(lo tab:word 64)(s t:state 64 F):=
(forall a,YA lo(w2n tab-w2n lo)a ->memory t a=memory s a) /\
(exists hs ht,Yo s hs /\Yo t ht /\w2n hs<=w2n ht) /\
memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Lemma Yhny {F}lo tab(s u t:state 64 F):Ybmt lo tab s u ->Ybmt lo tab u t ->Ybmt lo tab s t.
Proof.
intros(M1 & (h1 & h2 & A1 & B1 & C1) & D1 & E1 & G1 & K1)(M2 & (h3 & h4 & A2 & B2 & C2) & D2 & E2 & G2 & K2).
split;[intros a I;rewrite(M2 a I);exact(M1 a I)|split;[|split;[congruence|split;[congruence|split;[congruence|intros k In;rewrite(K2 k In);exact(K1 k In)]]]]].
unfold Yo in *;rewrite B1 in A2;injection A2 as <-;exists h1,h4;split;[exact A1|split;[exact B2|lia]].
Qed.

Section Precompiles.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->Yct(base+n2w(j*20))%w 20 a ->YA lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.





End Precompiles.

 
Definition warm_body(x i:varname)(key:exp 64):prog 64:=
Seq(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)])(Assign Local i(increment i(n2w 1))).
Section WarmLoop.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkQ size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
 
Definition warm_frame(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,YA lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0 /\
FLOOKUP(globals s)YQS=FLOOKUP(globals s0)YQS.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frame s ->Ya s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frame s ->Ya s i(n2w j) ->j<bound ->
exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64 /\
forall a,Yct kv size a ->YA lo(w2n tab-w2n lo)a.






End WarmLoop.

Import alignment.
 
Lemma Y8E(lo tab kv:word 64)size:aligned 3 lo=true ->aligned 3 tab=true ->w2n lo<=w2n kv ->w2n kv+size<=w2n tab ->
forall a,Yct kv size a ->YA lo(w2n tab-w2n lo)a.
Proof.
intros Al At L R a(j & J & ->);unfold YA.
rewrite(Ynn kv size j)by(pose proof(w2n_lt tab);lia).
apply aligned_w2n in Al,At;change(N.pow 2 3)with 8 in Al,At.
pose proof(N.div_mod(w2n lo)8 ltac:(lia))as Dl;pose proof(N.div_mod(w2n tab)8 ltac:(lia))as Dt.
pose proof(N.div_mod(w2n kv+j)8 ltac:(lia))as Dk;pose proof(N.mod_lt(w2n kv+j)8 ltac:(lia))as Mk.
rewrite Al in Dl;rewrite At in Dt;lia.
Qed.

Local Abbreviation full:=(YdF false).
Definition Ye6d:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "aa");Var Local(strlit "sender");panLang.Const(n2w 1)].
Definition address_key:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Definition YcG3:exp 64:=Cmp Less(Var Local(strlit "i"))(Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)]).
Definition Yd8W:=While YcG3(warm_body(strlit "aa")(strlit "i")address_key).
Definition reset_index:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition Ya1Z:=Eval vm_compute in match YMM with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r)))))))=>r|_=>panLang.Skip end.
Example aa_cont_shape:YMM=Seq panLang.Skip(Seq Ye6d(Seq panLang.Skip(Seq reset_index(Seq warm_loop(Seq reset_index
(Seq Yd8W(Seq panLang.Skip Ya1Z))))))).
Proof. vm_compute;reflexivity. Qed.

Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma Yyr {F}root(st0:state 64 F)mk target(u:state 64 F)a b s:reached root st0(Seq a b)s ->caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid /\reached root st0 b mid.
Proof.
intros Q P Mk;destruct(path_seq mk target u a b s P Mk)as(mid & E & R).
exists mid;split;[exact E|split;[exact R|exact(reached_child _ _ _ _ _ _ Q(seq_right_run _ _ _ _ E))]].
Qed.

 
Section Level2.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h0.
Hypothesis Im:Yk8 bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YF<=w2n a.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation lo:=YF.
Variables(tab:word 64).
Hypothesis Tlo:w2n h0<=w2n tab.



End Level2.

Lemma YaEj i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Example warm_loop_body:warm_loop=While YcFf(warm_body(strlit "aa")(strlit "i")Yb6K).
Proof. vm_compute;reflexivity. Qed.
Example warm_bodies_bytes:ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")Yb6K)=true /\
ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")address_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma skip_run {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intros E;injection E as <-;reflexivity. Qed.



 
Lemma YbHi {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
Yo m h0 ->w2n h0<=w2n Yy ->Yk8 bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YF<=w2n a) ->
w2n YF+80<=w2n h0.
Proof.
intros H0 Lh Im(c0 & C0)Sp.
assert(R0:catalog_read_word m h0 bs pl rows n bo arr c0 bs)by(apply read_block;unfold YA;lia).
pose proof(Sp c0 _ C0 R0)as L0;pose proof(Ya4z bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R0)as B0.
pose proof(w2n_lt h0)as Th.
change(w2n Yy)with 2952790016 in Lh.
assert(W:w2n(n2w(w2n bs+72):word 64)=w2n bs+72)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(R1:catalog_read_word m h0 bs pl rows n bo arr c0(n2w(w2n bs+72)))by(apply read_block;unfold YA;rewrite W;lia).
pose proof(Ya4z bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R1)as B1;rewrite W in B1;lia.
Qed.

Lemma YaVf {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp Less e1 e2)=Some(ValWord(if word_lt a b then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
 
Lemma YbHl {F}(m:state 64 F)h0 bo arr pl rows n bs cells lo' tab'(u t:state 64 F):
Yo m h0 ->Yk8 bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo'<=w2n a) ->w2n h0<=w2n tab' ->
frozen bo arr pl rows n bs cells m h0 u ->mapped u ->be u=be m ->Ybmt lo' tab' u t ->mapped t ->
(exists ht,Yo t ht /\w2n ht<=w2n Yy) ->frozen bo arr pl rows n bs cells m h0 t.
Proof.
intros H0 Im Sp Tlo Pu Mu Bu(Keep & (hu & ht & Hu & Ht & Le) & Dom & Byte & Code & Keys)Mt(ht' & Ht' & Lim).
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu' & Hu' & Lo' & _) & _).
unfold Yo in Hu,Hu',Ht,Ht';rewrite Hu in Hu';injection Hu' as <-;rewrite Ht in Ht';injection Ht' as <-.
apply YN8;apply(YbrY m h0 bo arr pl rows n bs cells u t Cu Mt ltac:(rewrite Byte;exact Bu)).
- exists ht;split;[exact Ht|lia].
- intros c(cc & Hc & Rd);apply Keep;unfold YA.
pose proof(Sp cc c Hc Rd);pose proof(Ya4z bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd);lia.
- exact Keys.
Qed.
Lemma YaTc:aligned 3(n2w 88:word 64)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation lo:=(n2w 88:word 64).
 



 
Definition YcHg:=match Ya1Z with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition key_entry:exp 64:=Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 52)]].
Definition YcVu:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nkeys")).
Definition key_loop:=While YcVu(warm_body(strlit "ak")(strlit "i")key_entry).
Definition YVR:=Eval vm_compute in match YcHg with Seq _(Seq _(Seq _ r))=>r|_=>panLang.Skip end.
Example ak_node_shape:Ya1Z=DecCall(strlit "ak")One(strlit "htab_new")(YGh 52 8)YcHg.
Proof. vm_compute;reflexivity. Qed.
Example ak_cont_shape:YcHg=Seq reset_index(Seq key_loop(Seq panLang.Skip YVR)).
Proof. vm_compute;reflexivity. Qed.
Example key_body_bytes:ordinary_with_bytes(warm_body(strlit "ak")(strlit "i")key_entry)=true.
Proof. vm_compute;reflexivity. Qed.

 
Definition YEZ {F}(s:state 64 F)(lo tab:word 64)size stride(B:word 64):=
exists hp a,Yo s hp /\aligned 3 hp=true /\w2n hp<=w2n Yy /\Y2r s hp tab size stride a /\
Ynz lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(YcT a)stride /\
forall b len,YJE tab stride a b len ->w2n b+len<=w2n B.
Lemma YcCo {F}(s:state 64 F)lo tab size stride B:YVh s lo tab size stride ->sourceBase<=w2n tab ->8<=stride ->
Yo s B ->YEZ s lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out)Base Str Hb.
unfold Yo in H,Hb;rewrite H in Hb;injection Hb as <-.
exists hp,a;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact Ct|split;[exact Out|]]]]].
intros b len S;exact(proj2(proj2(YgU s hp tab size stride a Ct Base Str b len S))).
Qed.


Lemma YcCn {F}(s t:state 64 F)lo tab size stride lanes B:YEZ s lo tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->YkQ size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,Yo s hs ->exists ht,Yo t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n Yy) ->
(forall c,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->YEZ t lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(Yfr s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(YgU s hp tab size stride a Ct Base Str b n S)as(B88 & _ & _).
pose proof(End b n S);apply Keep;lia.
Qed.

 






 
Section InsertOwns.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(tab kv:word 64)(size stride lanes:N)(owns:word 64->N->Prop).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YkQ size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis State:exists hp a,Yo u hp /\aligned 3 hp=true /\w2n hp<=w2n Yy /\Y2r u hp tab size stride a /\
forall b len,owns b len ->Ynz b len tab(array_keys a)(array_nodes a)(array_order a)(YcT a)stride /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Hypothesis Cover:forall a,Yct kv size a ->exists b len,owns b len /\YA b len a.

Theorem Yfdp:
(exists stop new,Yo t stop /\Y2r t stop tab size stride new /\Ycar owns tab stride new) /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory u a) /\
(exists hu ht,Yo u hu /\Yo t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n Yy) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k Yhc ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold YapN in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(Yao _ _ Cl(Yh guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Ow).
assert(Owns:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)by(intros b len O;exact(proj2(Ow b len O))).
assert(Sep:Yvl owns tab stride(array_keys a)(array_nodes a)(array_order a)(YcT a))
by(intros b len O;exact(proj1(Ow b len O))).
assert(He:Yo e hp)by exact H.
destruct(YeBk e z hp tab size stride lanes a owns kv(n2w 1)v Contents Sep Owns Cover Fit He Al Lim Base Width Str Me Ht Hk Hv Body)
as(stop & new & Hz & Alz & Span & New & Apart & Kept).
split;[exists stop,new;exact(conj Hz(conj New Apart))|].
split;[exact Kept|split;[exists hp,stop;exact(conj H(conj Hz(conj Alz Span)))|]].
split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]].
Qed.

Theorem YlVF:
(forall b len a,owns b len ->YA b len a ->memory t a=memory u a) /\
(exists hu ht,Yo u hu /\Yo t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n Yy) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k Yhc ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof using All. exact(proj2 Yfdp). Qed.
End InsertOwns.

 
Lemma Ymq p n:aligned 3(Yaa p n)=true.
Proof. unfold Yaa;apply aligned_align. Qed.
Lemma Yae3 {F}(u t:state 64 F)args b ls rt v:code u=Yi ->
QJ.entry_call u(strlit "alloc")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->
exists p nb,Yo u p /\extra.OPT_MMAP(eval u)args=Some[ValWord nb] /\v=ValWord p /\memory t=memory u /\
memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) /\Yo t(Yaa p nb) /\
(w2n p<=w2n Yy ->w2n p+w2n nb<=w2n(Yaa p nb)) /\w2n(Yaa p nb)<=w2n Yy.
Proof.
intros C(vs & Av & L & _)Run.
pose proof L as L';rewrite C in L'.
destruct(YdY _ _ _ _ _ _ _ _ Yet L')as(nb & -> & Ln & ->).
destruct(YdK(set_locals ls(dec_clock u))t nb v C ltac:(unfold Ya;exact Ln)Run)as(p & Hp & Room & Lim & -> & Mem & Glob).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists p,nb;split;[exact Hp|split;[exact Av|split;[reflexivity|split;[exact Mem|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Run)|]]]]]]].
split;[intros k K;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]|].
split;[unfold Yo;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact Room|exact Lim].
Qed.
Lemma word_store {F}(u t:state 64 F)a e dst w:evaluate(panLang.Store a e,u)=(None,t) ->
eval u a=Some(ValWord dst) ->eval u e=Some(ValWord w) ->
(forall c,c<>dst ->memory t c=memory u c) /\memory t dst=panSem.Word w /\pred_set.IN dst(memaddrs u) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run A E;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,E in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)))as[In|];[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
split;[intros c Nc;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact In|repeat split].
Qed.

Definition YclT:=match YVR with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition Ycpa:=Eval vm_compute in match YclT with Seq a _=>a|_=>panLang.Skip end.
Definition YZe:=Eval vm_compute in match Ycpa with If _ a _=>a|_=>panLang.Skip end.
Definition YcKv:=Eval vm_compute in match Ycpa with If _ _ b=>b|_=>panLang.Skip end.
Definition recipient_guard:exp 64:=Cmp asm.Equal(panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 152)]))(panLang.Const(n2w 0)).
Definition YagC(off:N)(e:exp 64):prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])e.
Definition YiKw:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "aa");panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]);panLang.Const(n2w 1)].
Definition Ygc1:=Eval vm_compute in match YclT with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r))))))=>r|_=>panLang.Skip end.
Example empty_node_shape:YVR=DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YclT.
Proof. vm_compute;reflexivity. Qed.
Example empty_cont_shape:YclT=Seq Ycpa(Seq panLang.Skip(Seq(YagC 136(panLang.Const(n2w 1)))(Seq YiKw(Seq panLang.Skip
(Seq(YagC 152(Var Local(strlit "aa")))(Seq(YagC 160(Var Local(strlit "ak")))Ygc1)))))).
Proof. vm_compute;reflexivity. Qed.
Example if_piece_shape:Ycpa=If recipient_guard YZe YcKv.
Proof. vm_compute;reflexivity. Qed.
Example invoke_tail_marked:Yov Ygc1=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Ygke {F}(s:state 64 F)e a w:eval s e=Some(ValWord a) ->pred_set.IN a(memaddrs s) ->memory s a=panSem.Word w ->
eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros E D M;cbn[eval];rewrite E;cbn[mem_load mem_load_f is_wf_shape ValWord].
destruct(classical_dec(pred_set.IN a(memaddrs s)))as[_|N0];[rewrite M;reflexivity|contradiction].
Qed.
Example heap_not_catalog:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))Yhc=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YegB k:List.In k Yhc ->k<>strlit "heap_ptr".
Proof.
intros In E;subst k;pose proof heap_not_catalog as H.
assert(B:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))Yhc=true)
by(apply existsb_exists;exists(strlit "heap_ptr");split;[exact In|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
 
Lemma YaCk {F}(u t:state 64 F)off e mv:evaluate(YagC off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall v,eval u e=Some v ->exists w,v=ValWord w) ->
exists w,eval u e=Some(ValWord w) /\(forall c,c<>(mv+n2w off)%w ->memory t c=memory u c) /\memory t(mv+n2w off)%w=panSem.Word w /\
pred_set.IN(mv+n2w off)%w(memaddrs u) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run Lm Wd.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(Ybc u(strlit "m")mv(n2w off)Lm).
pose proof Run as Run';unfold YagC in Run';rewrite evaluate_eqn in Run';cbn[evaluate_body]in Run';rewrite A in Run'.
destruct(eval u e)as[v|]eqn:E;[|discriminate Run'].
destruct(Wd v eq_refl)as(w & ->).
exists w;split;[reflexivity|exact(word_store u t _ e _ w Run A E)].
Qed.

 
Fixpoint m_chain(l:list(N*exp 64)):prog 64:=match l with
|[]=>panLang.Skip |[(o,e)]=>YagC o e |(o,e)::r=>Seq(YagC o e)(m_chain r)end.
Definition word_exp(e:exp 64):=match e with panLang.Const _|panLang.Load One _|Var Local _=>true|_=>false end.
Definition YRk(k:N):exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w k)]).
Definition Ybcb:=[(32,YRk 152);(88,YRk 192);(96,YRk 200);(112,Var Local(strlit "empty"));(120,panLang.Const(n2w 0));(104,YRk 152)].
Definition Ya3t:=[(32,Var Local(strlit "ct"));(88,Var Local(strlit "empty"));(96,panLang.Const(n2w 0));(112,YRk 192);(120,YRk 200);(104,panLang.Const(n2w 0))].
Example call_branch_shape:YcKv=m_chain Ybcb.
Proof. vm_compute;reflexivity. Qed.
Definition creation_call:prog 64:=panLang.Call(Some(None,None))(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")].
Example creation_branch_shape:YZe=DecCall(strlit "sa")One(strlit "get_account")[Var Local(strlit "sender")]
(DecCall(strlit "ct")One(strlit "alloc")[panLang.Const(n2w 24)](Seq creation_call(m_chain Ya3t))).
Proof. vm_compute;reflexivity. Qed.

Lemma YeH9 {F}l(u t:state 64 F)mv:evaluate(m_chain l,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)l ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
(forall c,(forall o e,List.In(o,e)l ->c<>(mv+n2w o)%w) ->memory t c=memory u c) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
revert u;induction l as[|[o e]r IH];intros u Run Lm Wd.
- cbn[m_chain]in Run;apply skip_run in Run;subst t;repeat split;intros;reflexivity.
- destruct r as[|p r'].
+ cbn[m_chain]in Run;destruct(YaCk u t o e mv Run Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
split;[intros c N;apply K;exact(N o e(or_introl eq_refl))|exact(conj L(conj G(conj D(conj B C))))].
+ change(m_chain((o,e)::p::r'))with(Seq(YagC o e)(m_chain(p::r')))in Run.
destruct(Ya3 _ _ _ _ Run)as(x & E1 & E2).
destruct(YaCk u x o e mv E1 Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
destruct(IH x E2 ltac:(rewrite L;exact Lm)ltac:(intros o' e' In s v Ls;rewrite L in Ls;exact(Wd o' e'(or_intror In)s v Ls)))as(K' & L' & G' & D' & B' & C').
split;[intros c N;rewrite(K' c ltac:(intros o' e' In;exact(N o' e'(or_intror In))));apply K;exact(N o e(or_introl eq_refl))|].
split;[congruence|split;[congruence|split;[congruence|split;congruence]]].
Qed.
Lemma YjA5 {F}prefix off literal(u t:state 64 F)mv:
let stores:=prefix++[(off,panLang.Const literal)]in
evaluate(m_chain stores,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)stores ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
memory t(mv+n2w off)%w=panSem.Word literal.
Proof.
revert u;induction prefix as[|[o e]rest IH];intros u stores Run Name Wd.
- destruct(YaCk u t off(panLang.Const literal)mv Run Name(fun v E=>Wd _ _(or_introl eq_refl)u v eq_refl E))
as(w & E & _ & Put & _);cbn[eval]in E;injection E as <-;exact Put.
- assert(Shape:m_chain stores=Seq(YagC o e)(m_chain(rest++[(off,panLang.Const literal)])))by(destruct rest;reflexivity).
rewrite Shape in Run.
destruct(Ya3 _ _ _ _ Run)as(x & Put & Tail).
destruct(YaCk u x o e mv Put Name(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & _ & _ & _ & L & _).
apply(IH x Tail);[rewrite L;exact Name|].
intros o' e' In y v Ly E;apply(Wd o' e'(or_intror In)y v);[now rewrite <-L|exact E].
Qed.
 
Lemma YgmJ {F}e r(u t:state 64 F)mv:evaluate(m_chain((32,e)::r),u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e',List.In(o,e')((32,e)::r) ->forall(s:state 64 F)v,locals s=locals u ->eval s e'=Some v ->exists w,v=ValWord w) ->
(forall o e',List.In(o,e')r ->(mv+n2w 32)%w<>(mv+n2w o)%w) ->
exists w,eval u e=Some(ValWord w) /\memory t(mv+n2w 32)%w=panSem.Word w /\pred_set.IN(mv+n2w 32)%w(memaddrs u).
Proof.
intros Run Lm Wd Ne;destruct r as[|p r'].
- cbn[m_chain]in Run;destruct(YaCk u t 32 e mv Run Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & _).
exists w;exact(conj Ew(conj M D)).
- change(m_chain((32,e)::p::r'))with(Seq(YagC 32 e)(m_chain(p::r')))in Run.
destruct(Ya3 _ _ _ _ Run)as(x & E1 & E2).
destruct(YaCk u x 32 e mv E1 Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & L & _).
destruct(YeH9(p::r')x t mv E2 ltac:(rewrite L;exact Lm)
ltac:(intros o e' In s v Ls;rewrite L in Ls;exact(Wd o e'(or_intror In)s v Ls)))as(K & _).
exists w;split;[exact Ew|split;[rewrite(K _ Ne);exact M|exact D]].
Qed.

 
Lemma YbQN {F}(s t:state 64 F)tab size stride lanes B:YEZ s(n2w 88)tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->YkQ size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,Yo s hs ->exists ht,Yo t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n Yy) ->
(forall c,w2n tab<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->YEZ t(n2w 88)tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(Yfr s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(YgU s hp tab size stride a Ct Base Str b n S)as(B88 & N24 & _).
pose proof(End b n S)as Eb.
assert(Tb:w2n tab<=w2n b).
{ unfold Ynz,YS in Out;rewrite W88 in Out.
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
destruct Out as(O1 & O2 & O3 & O4);[lia|destruct O2;lia|destruct O3;lia|destruct O4;lia]. }
apply Keep;lia.
Qed.
Lemma YAl(mv:word 64)o:w2n mv+o<dimword 64 ->w2n(mv+n2w o)%w=w2n mv+o.
Proof. intros B;exact(Yq mv o B). Qed.

 
Lemma Yfy3 {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)r ev:
Yo m h0 ->Yk8 bo arr pl rows n bs cells m ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->eval s6(YRk 152)=Some(ValWord r) ->
evaluate(YcKv,s6)=(None,s7) ->
(forall field,(field<=24 \/ field=40 \/ field=48) ->Yj s7 mv field=Yj s6 mv field) /\(forall x,w2n x<w2n mv ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\locals s7=locals s6 /\globals s7=globals s6 /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->memory s7 c=memory s6 c) /\memory s7(mv+n2w 32)%w=panSem.Word r /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im M6 B6 P6 Lm Le Hm Mt Er Run;rewrite call_branch_shape in Run.
pose proof(w2n_lt tab)as Tt.
assert(Wd:forall o e,List.In(o,e)Ybcb ->forall(s:state 64 F)v,locals s=locals s6 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[Ybcb List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(Yhm s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Le in Ev;injection Ev as <-;eauto|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(YeH9 Ybcb s6 s7 mv Run Lm Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl Ybcb) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[Ybcb List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !YAl in E by lia;lia. }
destruct(YgmJ(YRk 152)(List.tl Ybcb)s6 s7 mv Run Lm Wd Ne)as(w & Ew & Mw & Dw).
rewrite Er in Ew;injection Ew as <-.
assert(Far:forall c,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)Ybcb ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[Ybcb List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite YAl in Out by lia;lia. }
pose proof(YIt bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as C6.
assert(M7:mapped s7)by(split;[rewrite C;exact(proj1 M6)|rewrite D;exact(proj2 M6)]).
assert(B7:be s7=be m)by(rewrite B;exact B6).
split.
{ intros field Small;unfold Yj;apply K;intros o e In E;cbn[Ybcb List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !YAl in E by lia;lia. }
split;[intros x X;apply K,Far;left;exact X|].
split;[apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H0 s6 s7 C6 M7 B7 G);
intros a A;apply K,Far;left;lia|].
split;[exact M7|split;[exact B7|split;[exact L|split;[exact G|split;[exact D|split;[|split;[exact Mw|exact Dw]]]]]]].
intros c Tc;apply K,Far;right;lia.
Qed.

Lemma YfuZ {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var k v(set_locals(locals s)z))=(None,last) /\t=YcP s last k.
Proof.
intros Run;destruct(Ya6F _ _ _ _ _ _ _ Run)as(u & last & Edge & Body & ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[eassumption|reflexivity]]].
Qed.
Lemma YbtR {F}(s t:state 64 F)k y:k<>y ->FLOOKUP(locals(YcP s t k))y=FLOOKUP(locals t)y.
Proof. intros N;unfold YcP;cbn[set_locals locals];rewrite Ya8p;destruct(decide(k=y));[contradiction|reflexivity]. Qed.
Definition YbET {F}(m:state 64 F)h0 bo arr pl rows n bs cells(u:state 64 F)(minimum:N):=
forall(t:state 64 F)b ls rt v,QJ.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->minimum<=clock t ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,Yo u hu ->aligned 3 hu=true ->w2n hu<=w2n Yy ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,Yo t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n Yy) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").

Definition creation_frame {F}(m:state 64 F)h0 bo arr pl rows n bs cells:=
forall(u t:state 64 F)b ls rt v,QJ.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,Yo u hu ->aligned 3 hu=true ->w2n hu<=w2n Yy ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,Yo t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n Yy) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").




 
Definition YaGo {F}(s:state 64 F)minimum(x:word 64):=
forall(t:state 64 F)b ls rt v,QJ.entry_call s(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->minimum<=clock t ->
forall hp,Yo s hp ->aligned 3 hp=true ->w2n hp<=w2n Yy ->w2n x+8<=w2n hp ->memory t x=memory s x.

Lemma YfJy {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)ev H6 st pad minimum:
Yo m h0 ->Yk8 bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YF<=w2n a) ->
YbET m h0 bo arr pl rows n bs cells s6 minimum ->minimum<=clock s7 ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->w2n YF<=w2n h0 ->
Yo s6 H6 ->aligned 3 H6=true ->w2n H6<=w2n Yy ->YbY s6 st pad YF ->
evaluate(YZe,s6)=(None,s7) ->
Yj s7 mv 104=panSem.Word(n2w 0) /\
(forall field,(field<=24 \/ field=40 \/ field=48) ->w2n mv+56<=w2n H6 ->Yj s7 mv field=Yj s6 mv field) /\
(forall x,w2n YF<=w2n x ->w2n x+8<=w2n h0 ->YaGo s6 minimum x ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\
(forall y,y<>strlit "sa" ->y<>strlit "ct" ->FLOOKUP(locals s7)y=FLOOKUP(locals s6)y) /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
(exists H7 ctv,Yo s7 H7 /\aligned 3 H7=true /\aligned 3 ctv=true /\w2n H6<=w2n ctv /\w2n ctv+24<=w2n H7 /\w2n H7<=w2n Yy /\
memory s7(mv+n2w 32)%w=panSem.Word ctv) /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im Sp GA Cut M6 B6 P6 Lm Le Hm Mt Fh Hs6 Al6 Li6 Lay Run.
pose proof(w2n_lt tab)as Tt.
assert(H6lo:w2n h0<=w2n H6).
{ pose proof(YIt bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as(_ & _ & (q & Q & Ql & _) & _).
unfold Yo in Q,Hs6;rewrite Hs6 in Q;injection Q as <-;exact Ql. }
rewrite creation_branch_shape in Run.
destruct(YfuZ _ _ _ _ _ s6 s7 Run)as(b1 & ls1 & rt1 & v1 & u1 & last & En1 & Ev1 & Inner & ->).
destruct(GA u1 b1 ls1 rt1 v1 En1 Ev1 ltac:(pose proof(evaluate_clock _ _ _ _ Inner)as Time;change(clock last<=clock u1)in Time;exact(N.le_trans _ _ _ Cut Time))M6 B6 P6 H6 Hs6 Al6 Li6)as(Pu1 & Ku1 & (h1 & Hh1 & Ah1 & Lo1 & Hi1) & Du1 & Bu1 & Ks1 & Kp1).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in *.
assert(Men:mapped en)by exact(YP _ _ _ _ Ev1(M6:mapped(set_locals ls1(dec_clock s6)))).
assert(Ben:be en=be m)by(unfold en;cbn[set_var set_locals be];rewrite Bu1;exact B6).
assert(Pen:frozen bo arr pl rows n bs cells m h0 en)by(apply(frozen_same bo arr pl rows n bs cells m h0 u1 en);[reflexivity|exact Pu1]).
assert(Hen:Yo en h1)by exact Hh1.
destruct(YfuZ _ _ _ _ _ en last Inner)as(b2 & ls2 & rt2 & v2 & u2 & last2 & En2 & Ev2 & Tail & ->).
destruct(Yae3 en u2 _ b2 ls2 rt2 v2(proj1 Men)En2 Ev2)as(p & nb & Hp & Av & -> & Mu2 & Du2 & Bu2 & Cu2 & Gu2 & Hn2 & Room & Lim2).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yo in Hp,Hen;rewrite Hen in Hp;injection Hp as <-.
set(en2:=set_var(strlit "ct")(ValWord h1)(set_locals(locals en)u2))in *.
assert(Men2:mapped en2)by(split;[exact(eq_trans Cu2(proj1 Men))|exact(eq_trans Du2(proj2 Men))]).
assert(Ben2:be en2=be m)by(unfold en2;cbn[set_var set_locals be];rewrite Bu2;exact Ben).
assert(Ghk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en2)k=FLOOKUP(globals en)k)by exact Gu2.
assert(He2:Yo en2(Yaa h1(n2w 24)))by exact Hn2.
assert(Pen2:frozen bo arr pl rows n bs cells m h0 en2).
{ pose proof(YIt bo arr pl rows n bs cells m h0 en Men Ben Pen)as Cen.
apply YN8;apply(YbrX bo arr pl rows n bs cells m h0 Im H0 en en2 h1 Cen Hen Men2 Ben2).
- exists(Yaa h1(n2w 24));split;[exact He2|split;[change(w2n Yy)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia|exact Lim2]].
- intros a _;unfold en2;cbn[set_var set_locals memory];rewrite Mu2;reflexivity.
- intros k In;exact(Ghk k(YegB k In)). }
destruct(Ya3 _ _ _ _ Tail)as(y1 & Ec & Es).
assert(Lct:FLOOKUP(locals en2)(strlit "ct")=Some(ValWord h1))
by(unfold en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lay2:YbY en2 st pad YF).
{ destruct Lay as(Ks & Kp & Rest);split;[|split;[|exact Rest]].
- rewrite(Ghk(strlit "keccak_st")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_st")=Some(ValWord st));rewrite Ks1;exact Ks.
- rewrite(Ghk(strlit "keccak_pad")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_pad")=Some(ValWord pad));rewrite Kp1;exact Kp. }
pose proof(Y0O _ _ _ _ _ Ec)as Ck.
destruct(YbI _ _ _ _ _ Ec Logic.I)as(vs3 & b3 & ls3 & rt3 & v3 & z3 & Args3 & L3 & Body3 & _ & Ey1).
assert(Ent3:QJ.entry_call en2(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")]b3 ls3 rt3)
by(exists vs3;exact(conj Args3(conj L3 Ck))).
assert(H2lim:w2n h1+24<=w2n(Yaa h1(n2w 24)))
by(change(w2n Yy)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia).
destruct(Yh8J en2 z3 _ b3 ls3 rt3 v3 st pad(Yaa h1(n2w 24))(fun a=>w2n YF<=w2n a /\w2n a+8<=w2n h1)
(proj1 Men2)Ent3 Lay2 He2 Lim2 ltac:(intros a(A & _);exact A)ltac:(intros a(_ & A);lia)
ltac:(intros vs o Av No;rewrite(Yc0e en2(strlit "ct")_ _ h1 vs o Lct Av No);
split;[change(w2n Yy)with 2952790016 in Hi1;change(dimword 64)with 18446744073709551616;lia|intros a(_ & A);exact A])
Body3)as(Kept3 & Hz3).
assert(Fn3:FLOOKUP Yi(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(Yh guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Men2)Fn3 L3)in Body3.
pose proof(YdfE Yd6l _ guestFn_compute_contract_address en2 z3 ls3 _(proj1 Men2)contract_keys Body3)as K3.
destruct(evaluate_invariants _ _ _ _ Body3)as(D3 & _ & B3 & _).
subst y1.
set(y1:=set_locals(locals en2)z3)in *.
assert(My1:mapped y1)by exact(YP _ _ _ _ Body3(Men2:mapped(set_locals ls3(dec_clock en2)))).
assert(By1:be y1=be m)by(unfold y1;cbn[set_locals be];rewrite B3;exact Ben2).
assert(Py1:frozen bo arr pl rows n bs cells m h0 y1).
{ pose proof(YIt bo arr pl rows n bs cells m h0 en2 Men2 Ben2 Pen2)as Ce2.
apply YN8;apply(YbrY m h0 bo arr pl rows n bs cells en2 y1 Ce2 My1 By1).
- exists(Yaa h1(n2w 24));split;[exact Hz3|].
pose proof Ce2 as(_ & _ & (q & Q & Ql & _) & _);unfold Yo in Q,He2;rewrite He2 in Q;injection Q as <-;split;[exact Ql|exact Lim2].
- intros a(c & Hc & Rd);unfold y1;cbn[set_locals memory];apply Kept3;split;[exact(Sp c a Hc Rd)|].
pose proof(Ya4z bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd);lia.
- exact K3. }
assert(Ly1:locals y1=locals en2)by reflexivity.
assert(Lmy:FLOOKUP(locals y1)(strlit "m")=Some(ValWord mv))
by(rewrite Ly1;unfold en2;rewrite YgK by discriminate;unfold en;cbn[set_locals locals];rewrite YgK by discriminate;exact Lm).
assert(Ley:FLOOKUP(locals y1)(strlit "empty")=Some(ValWord ev))
by(rewrite Ly1;unfold en2;rewrite YgK by discriminate;unfold en;cbn[set_locals locals];rewrite YgK by discriminate;exact Le).
assert(Wd:forall o e,List.In(o,e)Ya3t ->forall(s:state 64 F)v,locals s=locals y1 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[Ya3t List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(Yhm s _ v Ev)
|cbn[eval]in Ev;rewrite Ls,Ly1,Lct in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;rewrite Ls,Ley in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(YeH9 Ya3t y1 last2 mv Es Lmy Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl Ya3t) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[Ya3t List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !YAl in E by lia;lia. }
destruct(YgmJ(Var Local(strlit "ct"))(List.tl Ya3t)y1 last2 mv Es Lmy Wd Ne)as(w & Ew & Mw & Dw).
cbn[eval]in Ew;rewrite Ly1,Lct in Ew;injection Ew as <-.
assert(Far:forall c:word 64,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)Ya3t ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[Ya3t List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite YAl in Out by lia;lia. }
assert(Mlast:mapped last2)by(split;[rewrite C;exact(proj1 My1)|rewrite D;exact(proj2 My1)]).
assert(Blast:be last2=be m)by(rewrite B;exact By1).
assert(Plast:frozen bo arr pl rows n bs cells m h0 last2).
{ pose proof(YIt bo arr pl rows n bs cells m h0 y1 My1 By1 Py1)as Cy.
apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H0 y1 last2 Cy Mlast Blast G).
intros a A;apply K,Far;left;lia. }
assert(Dy:memaddrs y1=memaddrs s6)by(transitivity(memaddrs en2);[exact D3|transitivity(memaddrs en);[exact Du2|exact Du1]]).
split.
{ exact(YjA5(List.firstn 5 Ya3t)104(n2w 0)y1 last2 mv Es Lmy Wd). }
split.
{ intros field Small Fit;unfold Yj;cbn[YcP set_locals memory].
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply YAl;lia).
rewrite K by(intros o e In E;cbn[Ya3t List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !YAl in E by lia;lia).
unfold y1;cbn[set_locals memory];rewrite(Kept3(mv+n2w field)%w ltac:(split;lia)).
unfold en2;cbn[set_var set_locals memory];rewrite Mu2;apply Ku1;lia. }
split.
{ intros x Floor Below Lookup;cbn[YcP set_locals memory].
rewrite(K x(Far x ltac:(left;lia)));unfold y1;cbn[set_locals memory].
rewrite(Kept3 x ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2.
refine(Lookup u1 b1 ls1 rt1 v1 En1 Ev1 _ H6 Hs6 Al6 Li6 ltac:(lia));pose proof(evaluate_clock _ _ _ _ Inner)as Time;
change(clock last2<=clock u1)in Time;change(minimum<=clock last2)in Cut;lia. }
split;[apply(frozen_same bo arr pl rows n bs cells m h0 last2);[reflexivity|exact Plast]|].
split;[split;[exact(proj1 Mlast)|exact(proj2 Mlast)]|].
split;[exact Blast|].
split;[intros y Na Nc;rewrite(YbtR s6 _ _ y ltac:(intros E;exact(Na(eq_sym E))));
rewrite(YbtR en _ _ y ltac:(intros E;exact(Nc(eq_sym E))));rewrite L,Ly1;unfold en2;
rewrite YgK by(intros E;exact(Nc(eq_sym E)));unfold en;cbn[set_locals locals];rewrite YgK by(intros E;exact(Na(eq_sym E)));reflexivity|].
split;[cbn[YcP set_locals memaddrs];rewrite D;exact Dy|].
split;[intros c C1 C2;cbn[YcP set_locals memory];rewrite(K c(Far c ltac:(right;lia)));unfold y1;cbn[set_locals memory];
rewrite(Kept3 c ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2;unfold en;cbn[set_var set_locals memory];exact(Ku1 c ltac:(lia)C2)|].
split;[exists(Yaa h1(n2w 24)),h1;split;[unfold Yo;cbn[YcP set_locals globals];rewrite G;exact Hz3|]|rewrite<-Dy;exact Dw].
split;[exact(Ymq h1(n2w 24))|split;[exact Ah1|]];split;[lia|split;[lia|split;[exact Lim2|cbn[YcP set_locals memory];exact Mw]]].
Qed.





Lemma YfUN {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp asm.Equal e1 e2)=Some(ValWord(if bool_decide(a=b)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma YfzE {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->mk p=true ->u=s.
Proof. intros P M;destruct P;[reflexivity|congruence|congruence|congruence]. Qed.

 
Definition YaqF {F}(s:state 64 F) (msg fence:word 64):=
Yj s msg 104=panSem.Word(n2w 0) /\
exists(key lo hi hp:word 64)warm,Yj s msg 32=panSem.Word key /\Yo s hp /\
aligned 3 key=true /\w2n msg+176<=w2n key /\w2n fence<=w2n lo /\24<=w2n hi-w2n lo /\w2n hi<=w2n hp /\
Yb5 20(fun b len=>b=lo /\len=w2n hi-w2n lo)key /\
List.Forall2(YaP s msg)message_access_rows warm /\
(forall r,List.In r warm ->Yay s hp r /\
forall b len,YV r b len ->YS lo(w2n hi-w2n lo)b len).










Example memzero_heap_keys:YapN Yb0f[strlit "heap_ptr"](Yh guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma YdG8 {F}(s t:state 64 F)ret p:code s=Yi ->Yo s p ->
evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->Yo t(Yaa p(n2w 176)) /\ret=ValWord p.
Proof.
intros C Hp E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdK st u(n2w 176)val C eq_refl B)as(m & Hm & Space & Lim & -> & Mem & G)end.
unfold Yo in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(args & p2 & ls2 & rt2 & val2 & z & A2 & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as <-.
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,YX1 in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof memzero_heap_keys as K;unfold YapN in K;cbn[forallb]in K;rewrite Bool.andb_true_r in K;apply Bool.andb_true_iff in K as(Cl & Sf).
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yao _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
split;[|reflexivity].
unfold Yo;cbn[YcP empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yaa p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
 
Lemma YjA6 {F}(u t:state 64 F)off e mv:mapped u ->evaluate(YagC off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
w2n mv+off<dimword 64 ->
(forall c,w2n c<w2n mv ->memory t c=memory u c) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Mu Run Lm Fit.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(Ybc u(strlit "m")mv(n2w off)Lm).
unfold YagC in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e)as[v|];[|discriminate Run].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
assert(Fl:w2n mv<=w2n(mv+n2w off)%w)by(rewrite YAl by lia;lia).
split;[intros c Lc;exact(stores_above _ _ _ _(w2n mv)Fl W c Lc)|repeat split].
Qed.

Lemma Ydy9(p n:word 64):w2n p+w2n n+7<dimword 64 ->w2n p+w2n n<=w2n(Yaa p n).
Proof.
intros B;unfold Yaa;rewrite w2n_align;change(N.pow 2 3)with 8.
assert(W:w2n(p+(n+n2w 7))%w=w2n p+w2n n+7).
{ unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7.
rewrite(N.mod_small(w2n n+7))by lia;rewrite N.mod_small by lia;lia. }
rewrite W;pose proof(N.div_mod(w2n p+w2n n+7)8 ltac:(lia))as D;pose proof(N.mod_lt(w2n p+w2n n+7)8 ltac:(lia));lia.
Qed.

 
Definition YmV(p:prog 64):=match p with DecCall k _ f[]_=>bool_decide(k=strlit "m") && bool_decide(f=strlit "msg_new")|_=>false end.
Definition Ylo:=Eval vm_compute in match first_mark YmV(YdF false)with Some p=>p|None=>panLang.Skip end.
Definition Y1t:=match Ylo with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Fixpoint stores_of(p:prog 64):list(N*exp 64):=match p with
|Seq(panLang.Store(Op asm.Add[Var Local x;panLang.Const c])e)r=>if bool_decide(x=strlit "m")then(w2n c,e)::stores_of r else[]
|_=>[]end.
Fixpoint seq_stores(l:list(N*exp 64))(k:prog 64):prog 64:=match l with[]=>k|(o,e)::r=>Seq(YagC o e)(seq_stores r k)end.
Definition YaIE:=Eval vm_compute in stores_of Y1t.
Example msg_node_shape:Ylo=DecCall(strlit "m")One(strlit "msg_new")[]Y1t.
Proof. vm_compute;reflexivity. Qed.
Example msg_cont_shape:Y1t=seq_stores YaIE YtG.
Proof. vm_compute;reflexivity. Qed.
Example msg_store_offsets:forallb(fun x=>fst x<?176)YaIE=true.
Proof. vm_compute;reflexivity. Qed.
Example msg_sponge_keys:forallb(fun k=>keeps_key k Ycbt Ylo)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yg4K {F}l k root(st0 s:state 64 F)site mv:
caller_path Yov Ydd site(seq_stores l k)s ->reached root st0(seq_stores l k)s ->mapped s ->
FLOOKUP(locals s)(strlit "m")=Some(ValWord mv) ->(forall o e,List.In(o,e)l ->w2n mv+o<dimword 64) ->
exists t,caller_path Yov Ydd site k t /\reached root st0 k t /\
(forall c,w2n c<w2n mv ->memory t c=memory s c) /\locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
revert s;induction l as[|[o e]r IH];intros s P Q Ms Lm Fit.
- exists s;split;[exact P|split;[exact Q|repeat split]].
- cbn[seq_stores]in P,Q.
destruct(Yyr _ _ _ _ _ _ _ _ Q P eq_refl)as(x & E & P' & Q').
destruct(YjA6 s x o e mv Ms E Lm(Fit o e(or_introl eq_refl)))as(K & L & G & D & B & C).
destruct(IH x P' Q' ltac:(split;[rewrite C;exact(proj1 Ms)|rewrite D;exact(proj2 Ms)])ltac:(rewrite L;exact Lm)
ltac:(intros o' e' In;exact(Fit o' e'(or_intror In))))as(t & Pt & Qt & Kt & Lt & Gt & Dt & Bt & Ct).
exists t;split;[exact Pt|split;[exact Qt|split;[intros c Lc;rewrite(Kt c Lc);exact(K c Lc)|repeat split;congruence]]].
Qed.

 
Lemma Yfla {F}(m sn:state 64 F)h0 bo arr pl rows n bs cells site:
Yo m h0 ->Yk8 bo arr pl rows n bs cells m ->
mapped sn ->be sn=be m ->frozen bo arr pl rows n bs cells m h0 sn ->(forall hp,Yo sn hp ->aligned 3 hp=true) ->
(forall hp,Yo sn hp ->sourceBase<=w2n hp) ->
caller_path Yov Ydd site YtG sn ->
exists s1 tab stop,caller_path Yov Ydd site YMM s1 /\child_run YtG sn YMM s1 /\
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) /\Yyf s1 tab stop 20 24 /\Yo sn tab /\
frozen bo arr pl rows n bs cells m h0 s1 /\mapped s1 /\be s1=be m /\
(forall y,y<>strlit "aa" ->FLOOKUP(locals s1)y=FLOOKUP(locals sn)y) /\
(forall x,w2n x+8<=w2n tab ->memory s1 x=memory sn x).
Proof.
intros H0 Im Ms Bs Ps Al Base R.
pose proof(YIt bo arr pl rows n bs cells m h0 sn Ms Bs Ps)as Cs.
pose proof Cs as(_ & _ & (tab & Tab & Lo & Hi) & _).
rewrite aa_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & _);cbn[YGh extra.OPT_MMAP eval]in Args;injection Args as <-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 Ms),Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>
destruct(Y4k ent mid tab 20 24 32 _ Ms Tab(Base tab Tab)Hi(Al tab Tab)ltac:(vm_compute;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> & stop & Created)end.
assert(Af:Yaux(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(Ybbl sn mid _ _ _ _ _ _ tab Af Ms Enter Ev Tab Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(_ & _ & Byte & _).
assert(Pm:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YN8;apply(YbrX bo arr pl rows n bs cells m h0 Im H0 sn mid tab Cs Tab);[| |exact Grow|exact Low|exact Keys].
- exact(YP _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
- rewrite Byte;exact Bs. }
exists(set_var(strlit "aa")(ValWord tab)(set_locals(locals sn)mid)),tab,stop.
split;[exact Path|split;[rewrite aa_node_shape;eapply continuation_run;eassumption|split;[|split;[|split;[exact Tab|]]]]].
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
- exact Created.
- split;[apply(frozen_frame bo arr pl rows n bs cells m h0 mid);[reflexivity|exact Pm]|split].
+ exact(YP _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
+ split;[cbn[set_var set_locals be];rewrite Byte;exact Bs|].
split;[|exact Low];intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.

 



 


Definition Yc8v {F}(s:state 64 F)mv(valid:word 64->Prop):=
exists key,Yj s mv 24=panSem.Word key /\eval s(YRk 152)=Some(ValWord key) /\valid key.
Definition YbA6 {F}(s:state 64 F)mv(valid:word 64->Prop):=
exists key,Yj s mv 24=panSem.Word key /\((key<>n2w 0 ->Yj s mv 32=panSem.Word key) /\(key=n2w 0 ->YaqF s mv mv)) /\valid key.



Definition Ybmw {F}(a site:state 64 F)mv:=
forall field value,(field<=24 \/ field=40 \/ field=48) ->
(forall sn s1 tab,reached Ylo a YtG sn ->child_run YtG sn YMM s1 ->Yo sn tab ->
Yj s1 mv field=value) ->Yj site mv field=value.
Definition YcdG {F}(a site:state 64 F)(mv:word 64):=
forall x,w2n YF<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached Ylo a YZe u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n mv ->memory u y=memory a y) ->
YaGo u(clock site)x) ->memory site x=memory a x.














 
Definition mark_bind(x f:string)(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit x) && bool_decide(g=strlit f)|_=>false end.
Definition YaRD:=Eval vm_compute in match first_mark(mark_bind "sender" "alloc")(YdF false)with Some p=>p|None=>panLang.Skip end.
Definition Ya5G:=Eval vm_compute in match first_mark(mark_bind "al_keys" "alloc")(YdF false)with Some p=>p|None=>panLang.Skip end.
Definition Yama(p:prog 64):=match p with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition YeDH:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nkeys");panLang.Const(n2w 52)];panLang.Const(n2w 8)].
Fixpoint spine_keeps(x:mlstring)(mk:prog 64->bool)(p:prog 64):bool:=if mk p then true else match p with
|Seq a b=>keeps_local x a && spine_keeps x mk b |Dec k _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b
|DecCall k _ _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b |_=>true end.
Example sender_node_shape:YaRD=DecCall(strlit "sender")One(strlit "alloc")[panLang.Const(n2w 24)](Yama YaRD).
Proof. vm_compute;reflexivity. Qed.
Example keys_node_shape:Ya5G=DecCall(strlit "al_keys")One(strlit "alloc")[YeDH](Yama Ya5G).
Proof. vm_compute;reflexivity. Qed.
Example alloc_observers:
forallb(YaE YmV Qct.writer_family)(functions guestAst)=true /\
forallb(YaE(mark_bind "sender" "alloc")Qct.writer_family)(functions guestAst)=true /\
forallb(YaE(mark_bind "al_keys" "alloc")Qct.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_floor_checks:YBT(YdF false)=true /\
YBT(Yama YaRD)=true /\YBT(Yama Ya5G)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_locals_kept:spine_keeps(strlit "sender")YmV(Yama YaRD)=true /\
spine_keeps(strlit "al_keys")YmV(Yama Ya5G)=true /\spine_keeps(strlit "nkeys")YmV(Yama Ya5G)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_first_marks:
first_mark(fun p=>YmV p || mark_bind "sender" "alloc" p)(YdF false)=Some YaRD /\
first_mark(fun p=>YmV p || mark_bind "al_keys" "alloc" p)(Yama YaRD)=Some Ya5G.
Proof. vm_compute;split;reflexivity. Qed.
Example alloc_nodes_differ:YmV YaRD=false /\YmV Ya5G=false /\mark_bind "sender" "alloc" Ylo=false /\
mark_bind "al_keys" "alloc" Ylo=false /\YmV Ylo=true /\mark_bind "sender" "alloc" YaRD=true /\mark_bind "al_keys" "alloc" Ya5G=true.
Proof. vm_compute;repeat split. Qed.

Lemma YaiX {F}x mk target(u:state 64 F)p s:caller_path mk target u p s ->spine_keeps x mk p=true ->
FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros K;[reflexivity| | |];cbn[spine_keeps]in K;rewrite Mk in K;apply andb_true_iff in K as(K1 & K2).
- rewrite(IH K2);apply YgK;intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1.
- rewrite(IH K2);exact(YeV x(a,s)K1 None mid Ev(or_introl eq_refl)).
- rewrite(IH K2);rewrite YgK;[reflexivity|intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1].
Qed.
Lemma YdlN {F}mk m2 target(u:state 64 F)p s:caller_path mk target u p s ->
caller_path(fun q=>mk q || m2 q)target u p s \/
exists nd sn,m2 nd=true /\caller_path(fun q=>mk q || m2 q)nd sn p s /\caller_path mk target u nd sn.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- left;apply at_mark;rewrite Mk;reflexivity.
- destruct(m2(Dec k sh e b))eqn:M2.
+ right;exists(Dec k sh e b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_dec;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_dec;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(Seq a b))eqn:M2.
+ right;exists(Seq a b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_seq;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_seq;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(DecCall k sh f args q))eqn:M2.
+ right;exists(DecCall k sh f args q),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_bind;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_bind;try eassumption;rewrite Mk,M2;reflexivity.
Qed.

Theorem Yfpu {F}(mid a:state 64 F)h0 mv nk:
mapped mid ->Yo mid h0 ->88<=w2n h0 ->w2n h0<=w2n Yy ->
caller_path YmV Ylo a(YdF false)mid ->Yo a mv ->
FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) ->52*w2n nk+8<dimword 64 ->w2n nk<9223372036854775808 ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv /\w2n kv+20<=w2n mv) /\
(exists akv nk',FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk') /\
w2n nk'<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk'<=w2n mv).
Proof.
intros Mmid H0 G88 Lh P Ha Lnk Nfit Nb.
destruct alloc_observers as(Om & Os & Ok);destruct alloc_floor_checks as(Ff & Fs & Fk);destruct alloc_locals_kept as(Ks & Kk & Kn).
destruct alloc_first_marks as(F1 & F2);destruct alloc_nodes_differ as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
assert(Init:YjF(Ykk(w2n h0))mid)by(exists h0;split;[exact H0|lia]).
change(w2n Yy)with 2952790016 in Lh.
 
destruct(YdlN YmV(mark_bind "sender" "alloc")Ylo a _ mid P)as[L|(nd & ss & An & Pss & Rest)].
{ exfalso;pose proof(YboG _ _ _ _ _ L)as Fm;rewrite F1 in Fm.
pose proof(f_equal(option_map YmV)Fm)as G;vm_compute in G;discriminate G. }
pose proof(YboG _ _ _ _ _ Pss)as Fm;rewrite F1 in Fm;injection Fm as <-.
pose proof(cut_path_reaches _ _ _ _ _ Pss)as Rss.
pose proof(path_mapped _ _ _ _ Mmid Rss)as Mss.
destruct(Yo8(mark_bind "sender" "alloc")_ mid ss YaRD(w2n h0)Os(proj1 Mmid)Ff Init Rss D6)as(hs & Hs & Ls & Us).
rewrite sender_node_shape in Rest,Rss.
inversion Rest as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v ms Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(Yae3 ss ms _ _ _ _ _(proj1 Mss)Enter Ev)as(p & nb & Hp & Av & -> & _ & _ & _ & Csd & _ & Hn & Room & Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yo in Hp;rewrite Hs in Hp;injection Hp as <-.
pose proof(Room Us)as Room';change(w2n(n2w 24:word 64))with 24 in Room';change(w2n Yy)with 2952790016 in Us.
change(w2n Yy)with 2952790016 in Lim.
set(ss':=set_var(strlit "sender")(ValWord hs)(set_locals(locals ss)ms))in *.
assert(Rss':reached(YdF false)mid(Yama YaRD)ss')
by(rewrite sender_node_shape;eapply reached_child;[exact Rss|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Cs':code ss'=Yi)by(unfold ss';cbn[set_var set_locals code];rewrite Csd;exact(proj1 Mss)).
assert(Init1:YjF(Ykk(w2n(Yaa hs(n2w 24))))ss')by(exists(Yaa hs(n2w 24));split;[exact Hn|change(w2n Yy)with 2952790016;lia]).
destruct(Yo8 YmV(Yama YaRD)ss' a Ylo _ Om Cs' Fs Init1(cut_path_reaches _ _ _ _ _ Path)D5)
as(ha & Ha1 & La1 & _).
unfold Yo in Ha;rewrite Ha in Ha1;injection Ha1 as <-.
pose proof(YaiX _ _ _ _ _ _ Path Ks)as Lsa.
assert(Lss:FLOOKUP(locals ss')(strlit "sender")=Some(ValWord hs))
by(unfold ss';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
split;[exists hs;split;[rewrite Lsa;exact Lss|split;lia]|].
 
destruct(YdlN YmV(mark_bind "al_keys" "alloc")Ylo a _ ss' Path)as[L2|(nd2 & sk & An2 & Pk & Rest2)].
{ exfalso;pose proof(YboG _ _ _ _ _ L2)as Fm2;
change(first_mark(fun q=>YmV q || mark_bind "al_keys" "alloc" q)(Yama YaRD)=Some Ylo)in Fm2;rewrite F2 in Fm2.
pose proof(f_equal(option_map YmV)Fm2)as G;vm_compute in G;discriminate G. }
pose proof(YboG _ _ _ _ _ Pk)as Fm2;
change(first_mark(fun q=>YmV q || mark_bind "al_keys" "alloc" q)(Yama YaRD)=Some nd2)in Fm2;rewrite F2 in Fm2;injection Fm2 as <-.
assert(Rk:reached(YdF false)mid Ya5G sk)by exact(Yn _ _ _ _ _ _ Rss'(cut_path_reaches _ _ _ _ _ Pk)).
pose proof(path_mapped _ _ _ _ Mmid Rk)as Msk.
destruct(Yo8(mark_bind "al_keys" "alloc")_ mid sk Ya5G(w2n h0)Ok(proj1 Mmid)Ff Init Rk D7)as(hk & Hk & Lk & Uk).
rewrite keys_node_shape in Rest2.
inversion Rest2 as[Mk2|? ? ? ? ? ? Mk2|? ? ? ? Mk2|k2 sh2 f2 args2 q2 s2 pc2 ls2 rt2 v2 mk Mk2 Enter2 Ev2 S12 S22 Path2];subst;
try(vm_compute in Mk2;discriminate Mk2).
destruct(Yae3 sk mk _ _ _ _ _(proj1 Msk)Enter2 Ev2)as(p2 & nb & Hp2 & Av2 & -> & _ & _ & _ & Cd2 & _ & Hn2 & Room2 & Lim2).
unfold Yo in Hp2;rewrite Hk in Hp2;injection Hp2 as <-.
set(sk':=set_var(strlit "al_keys")(ValWord hk)(set_locals(locals sk)mk))in *.
pose proof(YaiX _ _ _ _ _ _ Path2 Kn)as Lnk2.
assert(Lnks:FLOOKUP(locals sk)(strlit "nkeys")=Some(ValWord nk)).
{ rewrite<-Lnk;rewrite Lnk2;unfold sk';rewrite YgK by discriminate;reflexivity. }
assert(Ek:eval sk YeDH=Some(ValWord(nk*n2w 52+(n2w 8+n2w 0))%w))by(cbn[YeDH eval extra.OPT_MMAP];rewrite Lnks;reflexivity).
cbn[extra.OPT_MMAP]in Av2;rewrite Ek in Av2;injection Av2 as Enb.
assert(Wn:w2n nb=w2n nk*52+8).
{ rewrite<-Enb,(proj1 WORD_ADD_0);rewrite<-(n2w_w2n nk)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;reflexivity. }
pose proof(Room2 Uk)as Room2';change(w2n Yy)with 2952790016 in Uk.
change(w2n Yy)with 2952790016 in Lim2.
assert(Cs2:code sk'=Yi)by(unfold sk';cbn[set_var set_locals code];rewrite Cd2;exact(proj1 Msk)).
assert(Init2:YjF(Ykk(w2n(Yaa hk nb)))sk')by(exists(Yaa hk nb);split;[exact Hn2|change(w2n Yy)with 2952790016;lia]).
destruct(Yo8 YmV(Yama Ya5G)sk' a Ylo _ Om Cs2 Fk Init2(cut_path_reaches _ _ _ _ _ Path2)D5)
as(ha2 & Ha2 & La2 & _).
rewrite Ha in Ha2;injection Ha2 as <-.
pose proof(YaiX _ _ _ _ _ _ Path2 Kk)as Lak.
assert(Lks:FLOOKUP(locals sk')(strlit "al_keys")=Some(ValWord hk))
by(unfold sk';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
exists hk,nk;split;[rewrite Lak;exact Lks|split;[exact Lnk|split;[exact Nb|split;lia]]].
Qed.


 
End Qiu.

Module Qbdh.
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
Import SourceSemantics.
Import Qiz QZ QQ.
Open Scope N_scope.
Local Opaque evaluate.
 
Lemma YgmX(vs:list(word_lab 64))dst mem mem' a:
mem_stores dst vs ordinaryDomain mem=Some mem' ->w2n a<w2n dst ->mem' a=mem a.
Proof.
revert dst mem;induction vs as[|v vs IH];intros dst mem Write Before;cbn[mem_stores]in Write;[injection Write as <-;reflexivity|].
unfold mem_store in Write;destruct(classical_dec _)as[Domain|]in Write;[|discriminate Write].
pose proof(YBS dst Domain)as(_ & Limit).
assert(Next:w2n(dst+byte.bytes_in_word)%w=w2n dst+8)by(change(w2n(dst+n2w 8)%w=w2n dst+8);apply Yq;change(w2n dst+8<=33806089704)in Limit;change(w2n dst+8<18446744073709551616);lia).
rewrite(IH _ _ Write ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM.
destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Theorem YaWZ {F}(s t:state 64 F)address rhs dst a r:
mapped s ->eval s address=Some(ValWord dst) ->w2n a<w2n dst ->
evaluate(Store address rhs,s)=(r,t) ->locals t=locals s /\globals t=globals s /\memory t a=memory s a.
Proof.
intros(_ & Dom)D Before Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite D in Run.
destruct(eval s rhs)as[v|]in Run;[|injection Run as _ <-;repeat split;reflexivity].
cbn[ValWord]in Run;rewrite Dom in Run;destruct(mem_stores dst(flatten v)ordinaryDomain(memory s))as[mem|]eqn:Write in Run;injection Run as _ <-;repeat split;try reflexivity.
exact(YgmX _ _ _ _ a Write Before).
Qed.
End Qbdh.

Module QbNV.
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
Import Q4g QaC QaY QbN Qfb QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Q0m QaP.
Import SourceSemantics Parameters.
Import QQ Qbdh Qiz Qbd QVE.
Local Opaque evaluate.
Lemma Yc7Q {F}(s t:state 64 F)address source dst:
mapped s ->eval s address=Some(ValWord dst) ->
evaluate(panLang.Store address(panLang.Load One source),s)=(None,t) ->ordinaryDomain dst.
Proof.
intros[_ Dom]A Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval s(panLang.Load One source))as[v|]eqn:R in Run;[|discriminate].
destruct(Yhm _ _ _ R)as[w ->];cbn[flatten ValWord mem_stores]in Run.
unfold mem_store in Run;rewrite Dom in Run;destruct(classical_dec _)as[D|]in Run;[exact D|discriminate].
Qed.
Theorem YgmL {F}(s t:state 64 F)array j a:
mapped s ->Ya s(strlit "al_addrs")array ->Ya s YLQ(n2w j) ->
w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->
evaluate(YLX,s)=(None,t) ->
memory t a=memory s a /\w2n array+(j+2)*8<dimword 64 /\Ya t YLQ(n2w(j+1)).
Proof.
intros M A I Before Fit Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & last & V & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(Ya3 _ _ _ _ Body)as(u & Put & Tail);destruct(Ya3 _ _ _ _ Tail)as(z & Bump & Next).
destruct(YcU _ _ _ _ Bump)as(w & _ & ->);destruct(YcU _ _ _ _ Next)as(w2 & _ & ->).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yav;[discriminate|exact A]).
assert(Ie:Ya en YLQ(n2w j))by(apply Yav;[discriminate|exact I]).
assert(Dst:eval en Y5T=Some(ValWord(Ygh array(n2w(j+1))8))).
{ cbn[Y5T eval extra.OPT_MMAP];rewrite Ae,(Ybc en _ _ _ Ie),word_add_n2w.
unfold Ygh;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybbu array(j+1)Fit)as Offset.
pose proof(Yc7Q en u _ _ _ M Dst Put)as D.
pose proof(YBS _ D)as(_ & Limit);rewrite Offset in Limit.
destruct(YaWZ en u _ _ _ a None M Dst ltac:(rewrite Offset;lia)Put)as(_ & _ & Keep).
split;[exact Keep|split].
- change(w2n array+(j+1)*8+8<=33806089704)in Limit;change(w2n array+(j+2)*8<18446744073709551616);lia.
- pose proof(YhS YLQ YLX 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
Theorem YjBu {F} array a:forall j(s t:state 64 F),
mapped s ->Ya s(strlit "al_addrs")array ->Ya s YLQ(n2w j) ->
w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->
evaluate(YWa,s)=(None,t) ->memory t a=memory s a.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I Before Fit Run.
change(evaluate(While Ybt4 YLX,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Ybt4)as[[[w]| | ]|]in Run;try discriminate.
destruct(negb _)in Run;[|injection Run as <-;reflexivity].
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
destruct(evaluate(YLX,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ YLX eq_refl _ _ _ Row)as Exit;destruct r;try discriminate;contradiction. }
destruct(YgmL(dec_clock s)u array j a M A I Before Fit Row)as(Keep & Next & Iu).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaP.Ybl(strlit "al_addrs")YLX eq_refl _ _ _ Row Logic.I);exact A).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
rewrite(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YP _ _ _ _ Row M)Au Iu Before ltac:(replace(j+1+1)with(j+2)by lia;exact Next)Run);exact Keep.
Qed.
Import QZW QaZ.
Theorem YgmK {F}(s t:state 64 F)array a:
mapped s ->Ya s(strlit "al_addrs")array ->w2n a<w2n array ->
follows_route YaL6 Y7a s YA2 t ->
memory t a=memory s a.
Proof.
intros M A Before Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst.
match goal with E:evaluate(YbeM,s)=(None,u) |- _=>pose proof E as Put end.
destruct(YaWZ s u(Var Local(strlit "al_addrs"))_ array a None M A Before Put)as(Lu & _ & Keep).
pose proof(YBS _(Yc7Q s u(Var Local(strlit "al_addrs"))_ array M A Put))as(_ & Limit).
pose proof(YP _ _ _ _ Put M)as Mu.
inversion D1;subst;match goal with E:eval _(panLang.Const _) = Some _ |- _ =>cbn[eval]in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) = Some _ |- _ =>cbn[eval]in E;injection E as <- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(YWa,?st)=(None,?last) |- _ =>
assert(Ptr:Ya st(strlit "al_addrs")array)by(apply Yav;[discriminate|apply Yav;[discriminate|unfold Ya;rewrite Lu;exact A]]);
rewrite(YjBu array a 0 st last Mu Ptr(YaS _ _ _)Before ltac:(change(w2n array+8<18446744073709551616);change(w2n array+8<=33806089704)in Limit;lia)E);exact Keep end.
Qed.
End QbNV.

Module QcE5.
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
Import Q4g QaC QaY QbN Qfb QaM Qd3 Qdf Qam QcN.
Import panProps.
Import Q0m QaP.
Import SourceSemantics Parameters.
Import QQ Qbdh Qiz Qbd QVE.
Local Opaque evaluate.

Import QbNV Qr8 Qnf Qd9 Qa3 QJ.
Definition YcWm {F}(s:state 64 F)array:=
mapped s /\ Ya s(strlit "al_addrs")array /\ exists j,Ya s YLQ(n2w j) /\
w2n array+(j+1)*8<dimword 64.
Lemma YjuR {F}(s t:state 64 F)array(a:word 64):
w2n a<w2n array ->YcWm s array ->evaluate(YLX,s)=(None,t) ->YcWm t array.
Proof.
intros Low(M & A & j & I & Fit)Row.
destruct(YgmL s t array j a M A I Low Fit Row)as(_ & Next & J).
split;[exact(YP _ _ _ _ Row M)|split].
- unfold Ya;rewrite(QaP.Ybl(strlit "al_addrs")YLX eq_refl _ _ _ Row Logic.I);exact A.
- exists(j+1);split;[exact J|replace(j+1+1)with(j+2)by lia;exact Next].
Qed.
Local Lemma YjM0 {F}(s u:state 64 F):
~lreach(Seq YfnL YeeX)s Yadv u.
Proof.
intro At;destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & _ & Right)]];[discriminate Bad| |].
all:match goal with P:lreach _ _ _ _ |- _=>destruct(lreach_first _ _ _ _ P)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]end.
Qed.
Theorem YeF0 {F}(s u:state 64 F)array(a:word 64):
w2n a<w2n array ->YcWm s array ->lreach YWa s Yadv u ->
exists dst,eval u Y5T=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros Low Init At.
change(lreach(While Ybt4 YLX)s Yadv u)in At.
assert(Step:forall(x y:state 64 F)r w,YcWm x array ->eval x Ybt4=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(YLX,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->YcWm y array).
{ intros x y r w Cur _ _ _ Row[->| ->].
- exact(YjuR(dec_clock x)y array a Low Cur Row).
- exfalso;exact(YfQ YLX eq_refl _ _ _ Row). }
destruct(YcXn _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (M & A & j & I & Fit) & G & Nz & Row)];[discriminate Bad|].
rewrite address_row_code in Row.
destruct(lreach_dec _ _ _ _ _ _ _ Row)as[(Bad & _)|(acc & _ & Body)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Here|(z & _ & After)]];[discriminate Bad| |exfalso;exact(YjM0 _ _ After)].
destruct(lreach_first _ _ _ _ Here)as[(_ & ->)|(q & y & Edge & _)];[|inversion Edge].
set(en:=set_var(strlit "acc")acc(dec_clock x)).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yav;[discriminate|exact A]).
assert(Ie:Ya en YLQ(n2w j))by(apply Yav;[discriminate|exact I]).
exists(Ygh array(n2w(j+1))8);split.
- change(eval en Y5T=Some(ValWord(Ygh array(n2w(j+1))8)));cbn[Y5T eval extra.OPT_MMAP];rewrite Ae,(Ybc en _ _ _ Ie),word_add_n2w.
unfold Ygh;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite(Ybbu _ _ Fit);lia.
Qed.
End QcE5.

Module QbNW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QJ Qaf Qa3 QQ QN Qae QU Qbd Qaa Qao Qd9 Qiz QbNV QcE5 QZW Qad Qab Ql7 QEY QaU QaM Qtr QcG QbD QaJ Qat Qnf Qc7 Q4g QVE QaP Qbz Qa8 QA9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaVa QahG Qafg QaGV QAc Qci Qa8 QA9 Qn0 QfC Qch QcR Qax Qbg QL8 Qbv Qct QcI QaS Qti Q4g QbU QzE QvB Qbu QbL Qd8 QEu QiK.
Local Abbreviation body:=(before_mark Yov(YdF false)).
Definition YaO8(p:prog 64):=match p with
|Store(Op _[Var Local k;_])_=>bool_decide(k=strlit "al_addrs")|_=>false end.
Definition cut_builder:=before_mark Yov Y7a.
Definition after_rows:=before_mark Yov YA2.
Local Example cut_builder_code:cut_builder=
Seq YbeM(Dec(strlit "nkeys")One(panLang.Const(n2w 0))(Dec YLQ One(panLang.Const(n2w 0))(Seq YWa after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites YaO8 after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(YuD(strlit "al_addrs"))YaO8 body=
Some(DecCall(strlit "al_addrs")One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(YaE YaO8 QahG.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array(a:word 64):
mapped en ->Ya en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en Yadv u ->
exists dst,eval u Y5T=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(Yc7Q en v(Var Local(strlit "al_addrs"))_ array M A Put)as D.
pose proof(YBS _ D)as(_ & Limit);pose proof(YP _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(YeF0 _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply Yav;[discriminate|apply Yav;[discriminate|unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact A]].
+ exists 0;split;[apply YaS|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ YaO8 Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=Yi ->
reached body m Yadv u ->lreach body m Yadv u.
Proof.
intros Cm R;destruct(YNI _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(YDk no_mark clean clean_calls _ _ _ _(YN _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _ Cm _ _ Rp)as Cs.
pose proof(Yeh YaO8 clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT YaO8 clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0(a:word 64):
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->w2n a<w2n h0 ->
reached body m Yadv u ->
exists dst,eval u Y5T=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u(proj1 M)Site)as Lex.
destruct cut_binding as(args & B).
destruct(Ybn1 _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(Yo8 YaEK body m mid _(w2n h0)tracked_observer_checked(proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia])At eq_refl)as(hp & Heap & Lo & Hi).
destruct(Ynb _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val hp(proj1 Mm)eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(YP _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply YaS)ltac:(lia)Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->
Yk8 bo arr pl rows n bs cells m ->
YdX(before_mark YaPl(YdF false))m
(frozen bo arr pl rows n bs cells m h0)Yadv.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qbg.reached_byte_order _ _ _ _ At)as Bu.
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof(YkrA m _ _ u At)as Site.
unfold Yadv in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u Y5T)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u(panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u Y5T=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(Qc7.stores_above _ _ _ _ _ Range W a Low).
Qed.
End QbNW.

Module QbGi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Import QEz QaGV Qiu QahG Qaf Qafg QaVa Qci Qao Qaik QA9 QbNW Qbv Qbe QaM Qkb Qkg Q7G Qbg Qr1 Qbu.
Definition Yavu:=Eval vm_compute in before_mark YmV Yeo.
Definition YaNK:=Eval vm_compute in YaEm prefix_leaf YmV Yavu.
Definition environment_store q:=match q with panLang.Store a _=>Ybfb a || YaO8 q|_=>false end.
Definition YcPy f:=Yaux f || bool_decide(f=strlit "memcpy") || bool_decide(f=strlit "keccak256").
Example checked_environment_message_spine:
forallb(Yc1K prefix_leaf(fun f=>YaC3 f || YcPy f))(spine_pieces YmV Yavu)=true /\
forallb(fun q=>negb(Ye0J q) || environment_store q)YaNK=true /\
first_mark YmV Yeo=Some Ylo.
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Environment.
Context {F:Type}(start e:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Variable h:word 64.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells e h).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).
Theorem YiCF a:
mapped start ->(exists c,cells c) ->reached QG.entry_call start Yeo e ->
caller_path YmV Ylo a Yeo e ->inv e ->Yo e h ->w2n h<=w2n Yy ->
(forall q,List.In q YaNK ->environment_store q=true ->YdX Yavu e P q) ->
(forall q f args,List.In q YaNK ->(f=strlit "memcpy" \/ f=strlit "keccak256") ->
YJ q f args ->YcC Yavu e P q f args) ->P a.
Proof.
intros M Cells At Path Ie H0 Limit Stores Writers.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct checked_environment_message_spine as(Check & Only & _).
assert(Ok:spine_ok Yavu e P YmV Yavu).
{ apply(YdYq Yavu e P(frozen_same bo arr pl rows n bs cells e h)
prefix_leaf _ YmV _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only YaC3 q)eqn:Ro.
+ intros u r v A Pu E _;apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(Ydf YaC3 Ycv9 q Ro u v r(YN _ _(proj1 Mm)_ _ A)E).
+ apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(YaC3 f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(YN _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(Ycv9 f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold YcPy in Cal;destruct(Yaux f)eqn:Alloc.
* intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.
pose proof(reached_byte_order _ _ _ _ Rloc)as Bu.
assert(Family:List.In f Ybrw).
{ unfold Yaux in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[Ybrw map List.In];tauto. }
destruct(YesB u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
pose proof(YIt bo arr pl rows n bs cells e h u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu & Hu & _ & Hi) & _).
destruct(Ybbl u t f args b ls rt ret hu Alloc Mu Enter Run Hu Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply YN8;apply(YbrX bo arr pl rows n bs cells e h Ie H0 u t hu Cu Hu);[| |exact Grow|exact Low|exact Keys].
-- exact(YP _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
-- rewrite Byte;exact Bu.
* apply(Writers q f args In);[|exact Here];cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;exact Cal. }
apply(Yemn Yavu e P YmV(frozen_frame bo arr pl rows n bs cells e h)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)Ylo a _ e Path(reached_root _ _)Ok).
apply YN8;split;[exact Mm|split;[reflexivity|split;[exists h;split;[exact H0|lia]|split]]];intros;reflexivity.
Qed.


End Environment.
End QbGi.

Module QbJx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Import QEz QaGV Qiu QahG Qaf Qafg QaVa Qci Qao Qaik QA9 QbNW Qbv Qbe QaM Qkb Qkg Q7G Qbg Qr1 Qbu.
Import alignment.
Import QbGi QZ Qa3 Qcw QcG Qct QcI Qdg Qd8 Qax Qbu Qc7 QnH Qae Qat QbL QBy Qwl Qbv Qyb Qd1.
Local Abbreviation body:=Yavu.
Example environment_clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_floor_checked:YBT body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_fresh_checked:fr[]body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yy.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->Ybfb a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(YNI _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(YDk no_mark clean clean_calls _ _ _ _(YN _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _ Cm _ _ Rp)as Cs.
pose proof(Yeh YaN8 clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT YaN8 clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
cbn[YaN8]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->Ybfb a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yay2 f=true ->
exists hp,Yo s hp /\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f args tl s Ls Tf.
destruct(Yo8 YaEK body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yac _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA[]_ u environment_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(Yf1c env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:YyK x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[YyK];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(YamU x _ _ u p Off Lp)|].
rewrite Yq;[lia|change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->Yk8 bo arr pl rows n bs cells m ->
Ybfb a=true ->YdX body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
End QbJx.

Module QbCS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Import QEz QaGV Qiu QahG Qaf Qafg QaVa Qci Qao Qaik QA9 QbNW Qbv Qbe QaM Qkb Qkg Q7G Qbg Qr1 Qbu.
Import alignment.
Import QbGi QZ.
Import Qafg QahG QaGV Qaik QA9 QwL Qa3 Qcw QcG Qct QcI Qdg Qd8 Qax Qbu Qc7 QnH Qae Qat QbL QBy Qwl Qbv Qyb Qd1 Qah Qabg Q7m QaL Qee Qff Qw3 QbY Qbdg QnG Qbc Qan Qa0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import QX5 QbJx QwL Qb7.
Local Abbreviation body:=Yavu.
Example sponge_keys_kept:forallb(fun k=>forallb(Qah.entry_ok k Ycbt)(functions guestAst) &&
keeps_key k Ycbt body)(map strlit["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark Yafl body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_writers_tracked:fw[]body=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=Yi.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yy.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(YNI _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark Yafl p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(YDk no_mark Yafl call_clean_calls _ _ _ _(YN _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:Yafl f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _ Cm _ _ Rp)as Cs.
pose proof(Yeh call_mark Yafl call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT call_mark Yafl call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->YJ q f args ->YafF f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n Yy.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->Yay2 f=true ->
exists hp,Yo s hp /\w2n h0<=w2n hp<=w2n Yy).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(Yo8 YaEK body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(Yac _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(YfkF body m(w2n h0)Cm HA[]q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h0.
Hypothesis L0:w2n h0<=w2n Yy.
Hypothesis Im:Yk8 bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YF<=w2n a.
Variables(st pad:word 64).
Hypothesis Layout:YbY m st pad YF.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(Ya4z bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n YF<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

 
Lemma reached_sponge q u:reached body m q u ->YbY u st pad YF.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(Yam _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(Yam _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

 
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->Ya33 d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma frozen_memcpy_site q args:Ya0d q=true ->YJ q(strlit "memcpy")args ->memcpy_index_ok q args ->
YcC body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(YbSW u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Ya4x map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(YbSX q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Ycst in Sh;destruct(Ya33 d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:YafF(strlit "memcpy")(d::rest)=Some x)by(unfold YafF;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(YdF5 u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(YdfE Yb0f _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply YN8;apply(YbrY m h0 bo arr pl rows n bs cells u t Cu).
- exact(YP _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold Yo;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma frozen_keccak_site q args:Ya0d q=true ->YJ q(strlit "keccak256")args ->
YcC body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(YbSW u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Ya4x map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(YbSX q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:YafF(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n YF)with 2701132496 in Sp2.
pose proof(YdCf u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n YF)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(Yc0e u x a1 a2 p vs o Lx Av N2);
split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(YdfE Yb0f _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply YN8;apply(YbrY m h0 bo arr pl rows n bs cells u t Cu).
- exact(YP _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold Yo;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

End FrozenWriters.
End QbCS.

Module Qb2M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QJ Qaf Qa3 QQ QN Qae QU Qbd Qaa Qao Qd9 Qiz QbNV QcE5 QZW Qad Qab Ql7 QEY QaU QaM Qtr QcG QbD QaJ Qat Qnf Qc7 Q4g QVE QaP Qbz Qa8 QA9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaVa QahG Qafg QaGV QAc Qci Qa8 QA9 Qn0 QfC Qch QcR Qax Qbg QL8 Qbv Qct QcI QaS Qti Q4g QbU QzE QvB Qbu QbL Qd8 QEu QiK.
Import QbGi QbJx Qiu QEz QbNW.
Local Abbreviation body:=Yavu.
Definition cut_builder:=before_mark YmV Y7a.
Definition after_rows:=before_mark YmV YA2.
Local Example cut_builder_code:cut_builder=
Seq YbeM(Dec(strlit "nkeys")One(panLang.Const(n2w 0))(Dec YLQ One(panLang.Const(n2w 0))(Seq YWa after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites YaO8 after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(YuD(strlit "al_addrs"))YaO8 body=
Some(DecCall(strlit "al_addrs")One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(YaE YaO8 QahG.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array(a:word 64):
mapped en ->Ya en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en Yadv u ->
exists dst,eval u Y5T=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(Yc7Q en v(Var Local(strlit "al_addrs"))_ array M A Put)as D.
pose proof(YBS _ D)as(_ & Limit);pose proof(YP _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(YeF0 _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply Yav;[discriminate|apply Yav;[discriminate|unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact A]].
+ exists 0;split;[apply YaS|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.QEY.selected_lexical_site _ _ _ _ YaO8 Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=Yi ->
reached body m Yadv u ->lreach body m Yadv u.
Proof.
intros Cm R;destruct(YNI _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(YDk no_mark clean clean_calls _ _ _ _(YN _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst[[tag[k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(YN _ _ Cm _ _ Rp)as Cs.
pose proof(Yeh YaO8 clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(YaT YaO8 clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0(a:word 64):
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->w2n a<w2n h0 ->
reached body m Yadv u ->
exists dst,eval u Y5T=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u(proj1 M)Site)as Lex.
destruct cut_binding as(args & B).
destruct(Ybn1 _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(Yo8 YaEK body m mid _(w2n h0)tracked_observer_checked(proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia])At eq_refl)as(hp & Heap & Lo & Hi).
destruct(Ynb _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val hp(proj1 Mm)eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(YP _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply YaS)ltac:(lia)Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->
Yk8 bo arr pl rows n bs cells m ->
YdX body m
(frozen bo arr pl rows n bs cells m h0)Yadv.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qbg.reached_byte_order _ _ _ _ At)as Bu.
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof At as Site.
unfold Yadv in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u Y5T)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u(panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply YN8;apply(YaHs bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u Y5T=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(Qc7.stores_above _ _ _ _ _ Range W a Low).
Qed.

Example remaining_environment_store:
filter(fun q=>environment_store q && negb(YaN8 q))YaNK=[Yadv].
Proof. vm_compute;reflexivity. Qed.
Theorem environment_stores {F}(m:state 64 F)h bo arr pl rows n bs cells:
mapped m ->Yo m h ->w2n h<=w2n Yy ->Yk8 bo arr pl rows n bs cells m ->
forall q,List.In q YaNK ->environment_store q=true ->
YdX body m(frozen bo arr pl rows n bs cells m h)q.
Proof.
intros M H L I q Member Store;destruct(YaN8 q)eqn:Fresh.
- destruct q;try discriminate Fresh;exact(QbJx.frozen_fresh_store m h(proj1 M)H L bo arr pl rows n bs cells _ _ M I Fresh).
- assert(Only:List.In q(filter(fun q=>environment_store q && negb(YaN8 q))YaNK)).
{ apply filter_In;split;[exact Member|rewrite Store,Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[<-|[]];exact(ordinary_listed_store m h bo arr pl rows n bs cells M H L I).
Qed.
End Qb2M.

Module QbCT.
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
Import Q4h Q56 Qa3 Qdf Qr8 Qd9 Qnf QaU QEY QX5 QahG Qkb QbXq QEu QAc QaP Qbd.
Import Qn0 Qa8 QaVa QaGV QA9 QG Qb7 QiK QcG Qad Qtr Ql7 Q7G Qbv.
Import Qcsa QbGi QbJx QbCS Qb2M Qiu QEz.
Local Abbreviation body:=Yavu.
Definition cut_key_tail:=before_mark YmV YdCt.
Definition cut_key_fields:=before_mark YmV Yete.
Example copy_binding:exists args,binding_before_sites(YuD(strlit "al_keys"))YcVr body=
Some(DecCall(strlit "al_keys")One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While YdCx Y74)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites YcVr cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->Ya en(strlit "al_keys")keys ->w2n keys<=w2n Yy ->lreach cut_key_tail en(copy_site high)u ->
exists k,Ya u(strlit "al_keys")keys /\Ya u(strlit "k")(n2w k) /\YaB4 keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(Ycjn _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(YcU _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(YfHh en _ u keys high);[|exact Loop].
split;[exact M|split;[apply Yav;[discriminate|apply Yav;[discriminate|exact A]]|split]].
+ exists 0;split;[apply Yav;[discriminate|apply YaS]|unfold YaB4;change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(Ycjn _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->reached body m(copy_site high)u ->
exists keys k,Ya u(strlit "al_keys")keys /\Ya u(strlit "k")(n2w k) /\YaB4 keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(Ybn1 _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(Yac _ _ _ _(YEt _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(Yo8 YaEK body m mid _(w2n h0)tracked_observer_checked(proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia])Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(Ynb _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last(strlit "alloc")args pc ls rt val keys(proj1 Mm)eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site(set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(YP _ _ _ _ Run Mm)|apply YaS|exact Fit|exact Tail].
Qed.

Example ordinary_copy_sites:filter Ybuy YaNK=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->Yo m h0 ->w2n h0<=w2n Yy ->List.In q YaNK ->YJ q(strlit "memcpy")args ->
QbCS.memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:Ybuy q=true)by(destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter Ybuy YaNK))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(Yejz u keys k high vs dv nv Keys K Room V A N).
Qed.

Import QwL QLu QiK QaGV Qafg Qkg Qbg.
Example environment_shapes:forallb Ya0d YaNK=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yeq7 {F}(start e a:state 64 F)h bo arr pl rows n bs cells st pad:
mapped start ->reached QG.entry_call start Yeo e ->caller_path YmV Ylo a Yeo e ->
Yo e h ->w2n h<=w2n Yy ->(exists c,cells c) ->
Yk8 bo arr pl rows n bs cells e ->
(forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n YF<=w2n x) ->
YbY e st pad YF ->frozen bo arr pl rows n bs cells e h a.
Proof.
intros M At Path H L Cells Ie Sp Lay;pose proof(path_mapped _ _ _ _ M At)as Me.
apply(YiCF start e bo arr pl rows n bs cells h a M Cells At Path Ie H L).
- exact(environment_stores e h bo arr pl rows n bs cells Me H L Ie).
- intros q f args Member[->| ->]Here;pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q)in Good;try exact Member.
+ exact(QbCS.frozen_memcpy_site e h bo arr pl rows n bs cells Me H L Ie q args Good Here
(ordinary_copy_indices e h q args Me H L Member Here)).
+ exact(QbCS.frozen_keccak_site e h bo arr pl rows n bs cells Me H L Ie Sp st pad Lay q args Good Here).
Qed.
End QbCT.

Module QaHX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qaq Qak QY Qb7 QM4 QQr.

Import QXF QcN QJa QiK QvY QjH Qyb.

Import QYH Qp5 QjW QnZ.
Import QYG Qbx Qa4 Qar QjS Qmu Qbn QI9 QaO Qa9 Qbb Qd2 QbM.
Import QYQ Qbm Qcb QbW QdU.
Import QwL QEu.
Import Qb2L QhW QlC QdR.
Definition YbCY {F}(s:state 64 F)bs low:=
forall row tab,List.In row(block_rows++[YaC]) ->
Yj s bs(record_offset row)=Word tab ->low<=w2n tab.
Lemma Yfww {F}(s:state 64 F)bs rows items low:
List.Forall2(YaP s bs)rows items ->
(forall row tab,List.In row rows ->Yj s bs(record_offset row)=Word tab ->low<=w2n tab) ->
forall item,List.In item items ->low<=w2n(Yv item).
Proof.
intros P;induction P as[|row item more rest(Slot & _)Rel IH];intros Bound q In;[contradiction|].
destruct In as[<-|Next];[apply(Bound row _(or_introl eq_refl)(proj2 Slot))|].
apply IH;[intros r t Member;apply(Bound r t(or_intror Member))|exact Next].
Qed.
Theorem YdMT {F}(s:state 64 F)hp bs pl rows n bo arr cell low:
Yo s hp ->YbO s bo arr pl rows n bs cell ->
low<=w2n pl ->w2n bs<=w2n bo ->YbCY s bs low ->
forall dst,catalog_read_word s hp bs pl rows n bo arr cell dst ->low<=w2n dst.
Proof.
intros Hp C Pl Bs Headers dst Read.
pose proof C as((_ & _ & PEnd & _) & (idx & h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & Gap & Out & _) & Idx & _).
pose proof Idx as(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold Yo in Old;rewrite Hp in Old;injection Old as <-.
destruct Out as(_ & BoEnd & _).
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite Yq by lia;lia.
- destruct Off as[->| ->];rewrite Yq by lia;lia.
- unfold YA in Inside;lia.
- pose proof(Ytb s hp q R b len Seg)as Bound;unfold YA in Inside.
assert(L:low<=w2n(Yv q));[|lia].
destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(Yfww s bs _ _ low Rw Headers q In).
+ rewrite Key in Name;injection Name as E;rewrite <-E;lia.
+ apply(Headers YaC tab);[apply in_or_app;right;now left|exact Slot].
- pose proof(Yun s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory)))))Address b len Piece);unfold YA in Inside;lia.
Qed.
Import Qcq Qfd Qe3 Qlz QG Qdm Qai QaN Qab Qaa Qaj Qbi Qaf QpB.




Lemma Yi11 {F}(s t:state 64 F)bs low:
(forall off,off+8<=80 ->Yj t bs off=Yj s bs off) ->
YbCY s bs low ->YbCY t bs low.
Proof.
intros Keep Floor r tab In Slot;apply(Floor r tab In);rewrite <-Keep;[exact Slot|].
apply in_app_or in In as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
Qed.
End QaHX.

Module QbNX.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Q3L Qn0 QDT Qan QbY Qjr.
Import QEz.
Example ordinary_init_exclusion:
forallb(YaE YeW before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b(s dest:state 64 F)p:
code s=Yi ->YeW(Seq a b)=false ->excludes_site YeW before_digit_output_calls a=true ->YeW p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import Qdj QiO Qad.

Import Qaa.
Theorem YdAF {F}(s u:state 64 F)(target:prog 64)(last:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yeo u ->reached Yeo u target last ->
YbY last Yc3 Yc2 YF.
Proof.
intros M Base Path More;set(p:=Yeo)in *.
assert(Mark:YeW p=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(before_ordinary_workspaces Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Yaaj entry a b c M Base Mem Sha Sponge target last(Yn _ _ _ _ _ _ T3 More))as Layout.
exact Layout.
Qed.
Theorem Yb1k {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s Yeo u ->
YbY u Yc3 Yc2 YF.
Proof. intros M B R;exact(YdAF s u Yeo u M B R(reached_root _ _)). Qed.

Import QbCT Qiu QbGi QOe Qa8 QaM QaHX QiK QwL Qb7 Qafg.





Import QZ Qaq QY Qbg Qkg.
Theorem YfUm {F}(start e a:state 64 F)bo arr pl rows n bs cells:
let inv:=Yk8 bo arr pl rows n bs cells(F:=F)in
mapped start ->base_addr start=n2w sourceBase ->(exists c,cells c) ->
reached QG.entry_call start Yeo e ->caller_path YmV Ylo a Yeo e ->
w2n YF<=w2n pl ->w2n bs<=w2n bo ->YbCY e bs(w2n YF) ->inv e ->
exists mv,Yo a mv /\w2n mv<=w2n Yy /\inv a /\
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YF<=w2n x) /\
YbY a Yc3 Yc2 YF /\
(forall h,Yo e h ->w2n h<=w2n mv).
Proof.
intros inv M B Cells At Path Pl Bs Fl Ie.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(path_mapped _ _ _ _ Me R)as Ma;pose proof(reached_byte_order _ _ _ _ R)as Ba.
destruct(YcDY start e Yeo M B eq_refl At)as(h & H & _ & L & _).
assert(Flo:forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n YF<=w2n x).
{ intros c x C Read;exact(YdMT e h bs pl rows n bo arr c _ H(proj2 Ie c C)Pl Bs Fl x Read). }
pose proof(Yeq7 start e a h bo arr pl rows n bs cells _ _ M At Path H L Cells Ie Flo
(Yb1k start e M B At))as Fa.
pose proof(Yevx bo arr pl rows n bs cells e h Cells Me Ie H a Ma Ba Fa)as Ia.
destruct(YIt bo arr pl rows n bs cells e h a Ma Ba Fa)as(_ & _ & (mv & Top & Grows & Lim) & Reads & _).
exists mv;split;[exact Top|split;[exact Lim|split;[exact Ia|split;[|split;[exact(YdAF start e Ylo a M B At R)|]]]]].
2:{ intros hh HH;unfold Yo in HH,H;rewrite H in HH;injection HH as <-;exact Grows. }
assert(FaH:YbCY a bs(w2n YF)).
{ apply(Yi11 e a bs _);[|exact Fl].
destruct Cells as(c & C);pose proof(proj2 Ie c C)as(_ & _ &(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as Bound.
intros off Fit;unfold Yj;apply(Reads c _ C);apply read_block;unfold YA;rewrite Yq by(pose proof(w2n_lt hh);lia);lia. }
intros c x C Read;exact(YdMT a mv bs pl rows n bo arr c _ Top(proj2 Ia c C)Pl Bs FaH x Read).
Qed.
End QbNX.

Module Qauo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbM QcA Qah Qan Qdw QfE QQ Qab Qac Qao QJ Qbs QN QoD QG Qad Qbo QCd Qae.

Open Scope N_scope.

Local Definition empty_account_family(f:mlstring):=
existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].

Example empty_catalog_globals:
forallb(fun k=>forallb(Qah.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family YfY)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YF<=w2n hp ->
evaluate(YfY,s)=(None,t) ->
exists top,table_heap_frame s t hp top /\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:Yf4 s).
{ exists hp;split;[exact Ptr|unfold YsP;change(w2n hp<=scratchStart)in Limit;
assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)B(YuT start M B)
(YfY,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next & P & _ & _ & Align).
destruct(YcW s t(Some(strlit "a"))(strlit "acct_empty")_ Run)
as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look.
destruct(YapD(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms
ltac:(exists hp;split;[exact Ptr|lia])Body)as(other & Q & Size & Upper).
assert(Q':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Q).
unfold Yo in Q',P;rewrite Q' in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C & Key).
exact(Yao _ _ C(YfY,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(Yavp s t hp Ms Ptr Limit Run);lia.
Qed.
End Qauo.

Module QaXP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QoD QGp Q3m Q16 QeY QdK.
Import Qth.
Import alignment.
Import Qac Qhp QhU QbP Qbs Qauo Qbo.
Theorem YguI {F}(s t:state 64 F)ret:
mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) /\
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,Yo z hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
exists stop,table_heap_frame z t hp stop.
Proof.
intros Map Run;rewrite Yvf in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Align Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YaB(If YpQ YfY panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(YpI _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(YP _ _ _ _ Get Map).
destruct(Yp8 _(Ytr(w2n hp))_(YapD(w2n hp))YfY eq_refl b u None M(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
destruct(YcW b u(Some(strlit "a"))(strlit "acct_empty")_ Call)
as(pc & ls' & rt & rv & z' & (vs & Args & Look & Nz) & Body & Frame & Local).
rewrite(proj1 M)in Look.
assert(Empty:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Empty in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate Look].
assert(Ali:@Y5i YEs F(Yh guestFn_acct_empty)).
{ set(fns:=Yp4 YK9(strlit "acct_new")).
refine(Yp8 _ Y6U fns _(Yh guestFn_acct_empty)ltac:(vm_compute;reflexivity)).
exact(@YCI YEs Y6U F YK9(strlit "acct_new")YaMd). }
destruct(Ali(set_locals ls'(dec_clock b))z' _ M(ex_intro _ hp(conj Hp Align))Body Logic.I)as(h & P & Al).
assert(P':Yo u h)by(change(Yo(Yl u)h);rewrite Frame;exact P).
unfold Yo in H,P';rewrite H in P';injection P' as <-.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exists stop;constructor;try assumption;try reflexivity.
+ pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys.
specialize(Keys(strlit "bs") (or_introl eq_refl));apply Bool.andb_true_iff in Keys as(C & Key).
exact(Yao _ _ C(YfY,b)(proj1 M)Key _ _ Call).
+ exact(Yao _ _(proj1 message_transaction_pointer) (YfY,b)(proj1 M)eq_refl _ _ Call).
+ intros a Below;apply(Yavp b u hp M Hp Hi Call);lia.
- exists hp;constructor;try assumption;try reflexivity;lia.
Qed.
End QaXP.

Module Qb9u.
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
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55 QSh.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Import QbXo QSK QSJ.
Import QbXp QMr.
Import Qb9r QnW.
Import Qbdg.


Definition YlVq(aa top:word 64) (old:YxR):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n aa<=w2n a /\w2n a+8<=w2n top;
holds:=fun m=>forall a,w2n aa<=w2n a ->w2n a+8<=w2n top ->m a=old a|}.
intros m m' Same H a Lower Upper;rewrite(Same a(conj Lower Upper));exact(H a Lower Upper).
Defined.


Import QaC QOh.
End Qb9u.

Module QcE6.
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
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Import QbXo QSK QSJ.
Import QbXp QMr.
Import Qb9r QnW.
Import Qbdg.
Import Qb9u QaC QSh.
Import Qan.



Definition YlUV {F}(start:state 64 F):=forall s aa ak hp,
reached QG.entry_call start create_branch s ->Ya s(strlit "aa")aa ->Ya s(strlit "ak")ak ->
Yo s hp ->Yisj s aa ak hp ->forall vs pc ls rt result z,
extra.OPT_MMAP(eval s)[loc "sender"]=Some vs ->lookup_code(code s)(strlit "get_account")vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->
forall a,w2n aa<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory s a.
End QcE6.

Module Qb2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QdK QaS.
Import Qbe Qag Qav.
Definition YcaA(off:N):exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition YdWf:=panLang.Call(Some(None,None))(strlit "htab_set")[YcaA 8;loc "addr";Const(n2w 1)]:prog 64.
Definition Yg4g:=[YcaA 16;loc "addr"].
Example sender_lookup_reads:arithmetic_reader 8(strlit "htab_get")=true.
Proof. vm_compute;reflexivity. Qed.
End Qb2N.

Module QcXz.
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
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Import QbXo QSK QSJ.
Import QbXp QMr.
Import Qb9r QnW.
Import Qbdg.
Import Qb9u QaC QSh.
Import Qan.

Import QcE6 Qb2N QoD.
Import QaI Qea QboL Qcp4 Q7m.


Lemma Yg4r {F}(s:state 64 F)ts off tab:FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
Yaj s ts off tab ->eval s(YcaA off)=Some(ValWord tab).
Proof.
intros Ptr[Dom W];unfold Yj in W;change(eval s(panLang.Load One(Yfl(strlit "ts")off))=Some(ValWord tab)).
cbn[eval];rewrite(Ydy s _ ts off Ptr);cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Yes|No];[rewrite W;reflexivity|contradiction].
Qed.
End QcXz.

Module QchL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QdK QaS.
Import QbmK QaZF QGK Qgn QbbH QmM QaF Qa7 QaP QJ.
Import Qac Qcp3 QabT Q66 QgP QaI QsO QmG QaX QX4 QaNg.
Import QboL Qr4 Qc9.
Import QaL Qjd Qea QY.
Import alignment byte.
Import Q7m QiL Qk3 QaXD.
Definition YdWg(tab keys stride nodes key:word 64)(live:word 64->Prop)(a:word 64):Prop:=
(exists i,In i[0;8;32;40;56] /\a=(tab+n2w i)%w) \/
(exists j off,live j /\In off[8;16;24] /\a=YbJ nodes j(n2w off)) \/
(exists i,i<20 /\a=byte_align(key+n2w i)%w) \/
(exists j i,live j /\i<20 /\a=byte_align(YaZ1 keys stride j+n2w i)%w).
Definition YbyS {F}(s:state 64 F)tab keys stride nodes root key live tag(accept:word 64->word 64->Prop):=
Yaj s tab 0(n2w 20) /\Yaj s tab 8 stride /\Yaj s tab 32 keys /\
Yaj s tab 40 nodes /\Yaj s tab 56 root /\Yqv s nodes(n2w 160)live tag /\live root /\
forall leaf,live leaf ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=n2w 160)root leaf ->
leaf<>n2w 0 /\~Y5o s(YaZ1 keys stride leaf)key 20 /\accept nodes leaf.
Lemma Yg4m {F}(s:state 64 F)tab keys stride nodes root key live tag accept:
YbyS s tab keys stride nodes root key live tag accept ->Yb88 s tab key accept.
Proof. intros V;exists keys,stride,nodes,root,live,tag;exact V. Qed.
Lemma Yg4l {F}(s t:state 64 F)tab keys stride nodes root key live tag accept:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YdWg tab keys stride nodes key live a ->memory t a=memory s a) ->
YbyS s tab keys stride nodes root key live tag accept ->YbyS t tab keys stride nodes root key live tag accept.
Proof.
intros Dom Endian Keep(Size & Stride & Keys & Ns & Root & Order & Top & Member).
assert(Header:forall i v,In i[0;8;32;40;56] ->Yaj s tab i v ->Yaj t tab i v).
{ intros i v Listed[D W];split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|left;exists i;auto]]. }
assert(Nodes:forall j off,live j ->In off[8;16;24] ->memory t(YbJ nodes j(n2w off))=memory s(YbJ nodes j(n2w off))).
{ intros j off J O;apply Keep;right;left;exists j,off;auto. }
assert(Field:forall j off val,live j ->In off[8;16;24] ->Ykm s nodes j off val ->Ykm t nodes j off val).
{ intros j off val Live L[W D];split;[unfold Yfa;rewrite Nodes by assumption;exact W|rewrite Dom;exact D]. }
assert(Tree:Yqv t nodes(n2w 160)live tag).
{ intros j Live;destruct(Order j Live)as(V & B & Kids);split;[apply Field;[exact Live|cbn;tauto|exact V]|split;[exact B|]].
intros Diff;destruct(Kids Diff)as(l & h & L & H & Rest);exists l,h;split;[apply Field;[exact Live|cbn;tauto|exact L]|split;[apply Field;[exact Live|cbn;tauto|exact H]|exact Rest]]. }
assert(Query:forall i,i<20 ->Yg7 t(key+n2w i)%w=Yg7 s(key+n2w i)%w).
{ intros i Small;unfold Yg7,mem_load_byte;rewrite Dom,Endian,Keep;[reflexivity|right;right;left;exists i;auto]. }
assert(Walk:forall j leaf,lookup_path(YwD t nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf ->live j ->
lookup_path(YwD s nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf).
{ intros j leaf Path;induction Path as[j Stop|j c leaf Go Step Path IH];intros J;[constructor;exact Stop|].
destruct(Order j J)as(_ & Bound & Kids).
assert(Branch:tag j<>n2w 160)by(intro Eq;apply Go;right;exact Eq).
destruct(Kids Branch)as(l & h & [L _] & [H _] & Ll & Lh & _).
assert(Bits:w2n(tag j)/8<20).
{ change(w2n(tag j)<=160)in Bound;assert(w2n(tag j)<>160)by(intro Eq;apply Branch;rewrite <-(n2w_w2n(tag j)),Eq;reflexivity);lia. }
unfold YwD,Yc6 in Step;rewrite Query in Step by exact Bits.
destruct(Yg7 s(key+n2w(w2n(tag j)/8))%w)as[x|]eqn:X in Step;[|discriminate].
cbn[option_map]in Step;destruct(Y7n(w2n x) (w2n(tag j)mod 8))eqn:Bit in Step;
unfold YjY in Step;rewrite Nodes in Step by(exact J||cbn;tauto);unfold Yfa in L,H;rewrite ?L,?H in Step;injection Step as <-.
all: eapply path_edge;[exact Go|unfold YwD,Yc6;rewrite X;cbn[option_map];rewrite Bit;unfold YjY;rewrite L||rewrite H;reflexivity|apply IH;assumption]. }
unfold YbyS;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split;[exact Tree|split;[exact Top|]]]]]]].
intros j J Path;destruct(Member j J(Walk root j Path Top))as(NZ & Equal & Perm);split;[exact NZ|split;[|exact Perm]].
intros(i & x & y & Bound & X & Y & Diff);apply Equal;exists i,x,y;rewrite Query in Y by exact Bound.
unfold Yg7,mem_load_byte in X;rewrite Dom,Endian,Keep in X by(right;right;right;exists j,i;auto);auto.
Qed.
End QchL.

Module QaFB.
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
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Import QbXo QSK QSJ.
Import QbXp QMr.
Import Qb9r QnW.
Import Qbdg.
Import Qb9u QaC QSh.
Import Qan.

Import QcE6 Qb2N.
Import QaI Qea QboL Qcp4 Q7m.
Import QcXz QoD.
Import QchL.
Import QbWh.
Definition YaRF {F}(s:state 64 F) (key:word 64)(protect:word 64->Prop):=
exists ts readtab overlay rk rs rn rr rl rt ok os on_ oroot ol ot,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\Yaj s ts 8 readtab /\Yaj s ts 16 overlay /\
YbyS s readtab rk rs rn rr key rl rt
(fun n i=>let lane:=YbJ n i(n2w 8)in memory s lane=Word(n2w 1) \/ ~protect lane /\lane<>(ts+n2w 16)%w /\~YdWg overlay ok os on_ key ol lane) /\
YbyS s overlay ok os on_ oroot key ol ot(fun _ _=>True).
Lemma Yk63 {F}(s en u:state 64 F)key(protect:word 64->Prop):
mapped s ->mapped en ->Ya en(strlit "addr")key ->memory en=memory s ->globals en=globals s ->be en=be s ->
YaRF s key protect ->evaluate(YdWf,en)=(None,u) ->
globals u=globals en /\(forall a,protect a ->memory u a=memory en a) /\
(forall args ls result z,extra.OPT_MMAP(eval u)Yg4g=Some args ->
lookup_code Yi(strlit "htab_get")args=Some(Yh guestFn_htab_get,(ls,Comb[One;One])) ->
evaluate(Yh guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return result),z) ->
exists value,result=panSem.RStruct[ValWord(n2w 1);value]).
Proof.
intros M Me Key Mem Globals Endian Pair Write.
destruct Pair as(ts & readtab & overlay & rk & rs & rn & rr & rl & rt_ & ok & os & on_ & oroot & ol & ot &
Ts & [D8 W8] & [D16 W16] & Read & Overlay).
assert(Dom:memaddrs en=memaddrs s).
{ rewrite(proj2 Me);symmetry;exact(proj2 M). }
assert(Gts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord ts))by(rewrite Globals;exact Ts).
assert(R8:eval en(YcaA 8)=Some(ValWord readtab)).
{ apply(Yg4r en ts 8 readtab Gts);split;[rewrite Dom;exact D8|unfold Yj;rewrite Mem;exact W8]. }
destruct(evaluate_invariants _ _ _ _ Write)as(DomU & _ & EndU & _).
destruct(YbI _ _ _ _ _ Write Logic.I)as(args & pc & ls & rt & val & z & A & L & SetRun & _ & ->).
change(extra.OPT_MMAP(eval en)[YcaA 8;loc "addr";Const(n2w 1)]=Some args)in A;cbn[extra.OPT_MMAP]in A.
change(eval en(loc "addr")=Some(ValWord key))in Key;rewrite R8,Key in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetRun with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Read with YbyS _ _ _ _ _ _ _ _ _ ?accept =>
assert(View:YbyS entry readtab rk rs rn rr key rl rt_ accept)
by(apply(Yg4l s entry _ _ _ _ _ _ _ _ _ Dom Endian);[intros a _;exact(f_equal(fun m=>m a)Mem)|exact Read])end.
pose proof(Yg4m _ _ _ _ _ _ _ _ _ _ View)as Index.
destruct(YdSj entry z readtab key(Word(n2w 1))val _ Me eq_refl eq_refl eq_refl Index SetRun)
as(G & nodes & leaf & Lane & New & Keep).
assert(Stable:forall a,protect a \/ a=(ts+n2w 16)%w \/YdWg overlay ok os on_ key ol a ->memory z a=memory s a).
{ intros a Watched;destruct(classical_dec(a=YbJ nodes leaf(n2w 8)))as[->|Apart].
- destruct Lane as[Old|(Low & Miss & Sep)];[exact(eq_trans New(eq_sym Old))|].
destruct Watched as[Pr|[E|Cell]];contradiction.
- rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem). }
split;[exact G|split].
- intros a Pr;rewrite Mem;apply Stable;left;exact Pr.
- intros qs qls result done_ QA QL Query.
set(after:=set_locals(locals en)z)in *.
assert(Over:YbyS after overlay ok os on_ oroot key ol ot(fun _ _=>True)).
{ apply(Yg4l s after _ _ _ _ _ _ _ _ _(eq_trans DomU Dom)(eq_trans EndU Endian));[|exact Overlay].
intros a Cell;apply Stable;right;right;exact Cell. }
assert(R16:eval after(YcaA 16)=Some(ValWord overlay)).
{ apply(Yg4r after ts);[change(globals after)with(globals z);rewrite G;exact Gts|].
split;[rewrite DomU,Dom;exact D16|change(memory z(ts+n2w 16)%w=Word overlay);rewrite Stable by(right;left;reflexivity);exact W16]. }
change(extra.OPT_MMAP(eval after)[YcaA 16;loc "addr"]=Some qs)in QA;cbn[extra.OPT_MMAP]in QA.
change(eval after(loc "addr")=Some(ValWord key))in Key;rewrite R16,Key in QA;injection QA as <-.
assert(Fg:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in QL;rewrite Fg in QL;destruct(_ && _)%bool in QL;[injection QL as <-|discriminate QL].
lazymatch type of Query with evaluate(_,?st)=_=>apply(YkKQ st done_ overlay key result(YP _ entry _ _ SetRun Me)eq_refl eq_refl(Yg4m after _ _ _ _ _ _ _ _ _ Over)Query)end.
Qed.
Import Qb2N Qbe.
Theorem YjSS {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
exists u vs ls rv z,evaluate(YdWf,s)=(None,u) /\extra.OPT_MMAP(eval u)Yg4g=Some vs /\
lookup_code Yi(strlit "htab_get")vs=Some(Yh guestFn_htab_get,(ls,Comb[One;One])) /\
evaluate(Yh guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
(forall value,rv=panSem.RStruct[ValWord(n2w 1);value] ->ret=value /\Yx t=Yx u).
Proof.
intros C Run;destruct(YaB YdWf _ _ _ _ eq_refl Run)as(u & Write & Read).
destruct(Ya8 _ _ _ _ _ _ _ _ Read)as(vs & pc & ls & rt & rv & z & last & A & L & Get & Tail & ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Write)C)as Cu;rewrite Cu in L.
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists u,vs,ls,rv,z;split;[exact Write|split;[exact A|split;[exact L|split;[exact Get|]]]].
intros value ->.
pose proof(YbP 8(strlit "htab_get")sender_lookup_reads vs _ ls _ L(set_locals ls(dec_clock u))z _ Cu Get)as Data.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;destruct(_<=?_)in Tail;[injection Tail as -> <-|discriminate Tail];split;[reflexivity|exact Data].
Qed.
End QaFB.

Module QaJL.
Import finite_map alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QoD QGp Q3m Q16 QeY QdK.
Import Qth.
Import alignment.
Import Qac Qhp QhU QbP Qbs Qauo Qbo.
Import QBX QaXP QaFB Qb7 Qb2N QchL Qbg Qafg Qiu Qn0.
Definition Yek8:=strlit "keccak_st"::strlit "keccak_pad"::Yhc.
Example empty_keeps_creation_globals:forallb(fun k=>forallb(Qah.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family YfY)Yek8=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjSR {F}(s t:state 64 F)ret args ls result z:
mapped s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)[loc "addr"]=Some args ->lookup_code Yi(strlit "get_account_optional")args=Some(Yh guestFn_get_account_optional,(ls,One)) ->
evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->
forall k,List.In k Yek8 ->FLOOKUP(globals t)k=FLOOKUP(globals z)k.
Proof.
intros M Run A L Get k Member;rewrite Yvf in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls' & rt & val & mid & last & Args & Look & Call & Tail & ->).
assert(vs=args)by congruence;subst vs;rewrite(proj1 M),L in Look;inversion Look;subst pc ls' rt.
change(evaluate(Yh guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Call;rewrite Get in Call;inversion Call;subst val mid.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(YaB(If YpQ YfY panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(YpI _ _ _ _ Test)as[(flag & _ & _ & Ec)| ->];[|reflexivity].
pose proof empty_keeps_creation_globals as Keys;apply List.forallb_forall with(x:=k)in Keys;[|exact Member];apply Bool.andb_true_iff in Keys as(C & Good).
exact(Yao _ _ C(YfY,b)(proj1(YP _ _ _ _ Get M))Good _ _ Ec).
Qed.
Theorem Yd7E {F}(s t:state 64 F)ret key hp protect:
mapped s ->Ya s(strlit "addr")key ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YaRF s key protect ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy) /\
(forall a,protect a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall k,List.In k Yek8 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Key Hp Al Fit Pair Run.
destruct(YguI s t ret M Run)as(args & ls & r & z & A & L & Get & Post).
pose proof(YjSR s t ret args ls r z M Run A L Get)as G.
cbn[extra.OPT_MMAP]in A;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in A;injection A as <-.
assert(Fo:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fo in L;destruct(_ && _)%bool in L;[injection L as <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Addr:Ya en(strlit "addr")key)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YjSS en z r(proj1 M)Get)as(u & qs & qls & rv & zq & Mark & QA & QL & Query & Hit).
destruct(Yk63 s en u key protect M M Addr eq_refl eq_refl eq_refl Pair Mark)as(Gu & Older & Found).
destruct(Found qs qls rv zq QA QL Query)as(value & ->).
destruct(Hit value eq_refl)as(_ & Ez).
assert(Gz:globals z=globals s)by(exact(eq_trans(f_equal snd Ez)Gu)).
destruct(Post hp ltac:(unfold Yo;rewrite Gz;exact Hp)Al Fit)as(stop & [_ Top Al' Span _ _ _ _ End]).
split;[exists stop;auto|split].
- intros a Pr Lo;rewrite End by exact Lo;rewrite(f_equal fst Ez : memory z=memory u);exact(Older a Pr).
- intros k In;rewrite(G k In),Gz;reflexivity.
Qed.

Import QwL QX5 QiK QJ.
Definition creation_watched {F}(m:state 64 F)h0 bs pl rows n bo arr(cells:word 64->Prop)(a:word 64):=
w2n h0<=w2n a \/exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a.
Theorem YfJA {F}(m u:state 64 F)h0 bo arr pl rows n bs cells minimum key:
Yo m h0 ->Yk8 bo arr pl rows n bs cells m ->
Ya u(strlit "sender")key ->YaRF u key(creation_watched m h0 bs pl rows n bo arr cells) ->
YbET m h0 bo arr pl rows n bs cells u minimum.
Proof.
intros H0 Im Name Pair t b ls rt val(vs & Args & Look & Tick)Run Cut Mu Bu Pu hu Hu Au Lu.
cbn[extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key))in Name;rewrite Name in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Addr:Ya en(strlit "addr")key)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd7E en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top & Top & Al & Span) & W & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
pose proof(YIt bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Core.
assert(Low:w2n h0<=w2n hu).
{ destruct Core as(_ & _ & (h & Old & Range) & _);unfold Yo in Hu,Old;rewrite Hu in Old;injection Old as <-;lia. }
split.
- apply YN8;apply(YbrY m h0 bo arr pl rows n bs cells u t Core).
+ exact(YP _ _ _ _ Run Mu).
+ exact(eq_trans Bt Bu).
+ exists top;split;[exact Top|lia].
+ intros a Rd;destruct Rd as(c & C & R);apply(W a(or_intror(ex_intro _ c(conj C R)))).
pose proof(Ya4z bo arr pl rows n bs cells m h0 Im H0 c a C R);lia.
+ intros k K;exact(G k(or_intror(or_intror K))).
- split;[intros a Lo;apply(W a(or_introl Lo))|split;[exists top;auto|]].
exact(conj D(conj Bt(conj(G _(or_introl eq_refl))(G _(or_intror(or_introl eq_refl)))))).
Qed.

Lemma YdSg {F}(u:state 64 F)key minimum x:
mapped u ->Ya u(strlit "sender")key ->YaRF u key(fun a=>a=x) ->
YaGo u minimum x.
Proof.
intros Mu Name Pair t b ls rt val(vs & Args & Look & Tick)Run Cut hu Hu Au Lu Below.
cbn[extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key))in Name;rewrite Name in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Addr:Ya en(strlit "addr")key)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yd7E en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top & Top & Al & Span) & W & G).
exact(W x eq_refl Below).
Qed.
End QaJL.

Module Qdpa.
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
Import Qf1 Qef.
Import Qa3O QcBW Q7G Qse.
Definition Yb6J(p:prog 64):=match p with
|panLang.Call(Some(Some(Global,k),None))f _=>bool_decide(k=YQS) && bool_decide(f=strlit "alloc")
|_=>false end.
Example precompile_floor_checks:
forallb(YaE Yb6J YIr)(functions guestAst)=true /\
forallb(YaE Yb6J writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yecv {F} a b(s dest:state 64 F)p:
code s=Yi ->Yb6J(Seq a b)=false ->excludes_site Yb6J YIr a=true ->Yb6J p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 precompile_floor_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem Ykdl {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
Yb6J p=true ->reached QG.entry_call s p u ->YaG(w2n YF)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yecv Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yecv Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yecv YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(Y8z entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(Ym0 YC9 c(w2n YF)Cc _ Yb6J(proj2 precompile_floor_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.

Lemma YlKZ:YtG=YbCS.
Proof. reflexivity. Qed.
Theorem Ykde {F}(start sn:state 64 F)tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YtG sn ->Yo sn tab ->
exists base,FLOOKUP(globals sn)YQS=Some(ValWord base) /\w2n base+360<=w2n tab.
Proof.
intros M B At H;rewrite YlKZ in At.
destruct(YlfT start sn M B At)as(base & P & hp & Top & R).
unfold Yo in H;rewrite H in Top;injection Top as <-;exists base;split;[exact P|lia].
Qed.
End Qdpa.

Module QbSA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa Qdpa Q7G Qse Qa3O QbqH QcBW QfC Qah Qan QbY Qq3 QaB QQ QaS Qad QbL Qab Qaby ProtectedGlobal QxJ.
Example before_aa_fork:forallb(YaE address_mark YN5)(functions guestAst)=true /\
init_spine address_mark YN5 13 YoD=true /\
snd(split_sequence 13 YoD)=Seq Y3m YBU /\address_mark YtG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfk9 {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start YtG s ->
exists u v ret last,reached QG.entry_call start Yzv u /\evaluate(Yzv,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached YBU last YtG s /\code last=Yi.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_aa_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(YahO _ _ 13 YoD main YtG s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(YaEp 13 YoD main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y3m YBU)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y3m _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y3m,x)=(None,_) |- _=>destruct(YcW x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(Yzv,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.

Lemma YkOy {F}(start u v:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yzv u ->
evaluate(Yzv,u)=(Some(panSem.Return ret),v) ->
exists base,FLOOKUP(globals v)YQS=Some(ValWord base) /\w2n YF<=w2n base.
Proof.
intros M B At Run;pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite(Ydah 2 Yzv u)in Run;change(evaluate(Seq Ydv6(snd(split_sequence 2 Yzv)),u)=(Some(panSem.Return ret),v))in Run.
destruct fork_effects as(P & Suf & Safe & Flow & Shape);rewrite Shape in Run.
destruct(YaB _ _ _ _ _ Flow Run)as(mid & Before & Rest).
destruct(YaB YcHN YbZn mid v ret eq_refl Rest)as(last & Alloc & Tail).
pose proof(YaEp 2 Yzv u mid Before)as Into;rewrite Shape in Into.
assert(Site:reached QG.entry_call start YcHN mid).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ At Into)|apply seq_left_run]. }
destruct(Ykdl start mid YcHN M B eq_refl Site)as(base & Hp & Low & High).
assert(A:evaluate(Yk2 YQS 360,mid)=(None,last))by(rewrite evaluate_eqn in Alloc|-*;exact Alloc).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(Yr6 mid last YQS 360 base(proj1 Mm)Hp High eq_refl A)as(_ & _ & _ & G).
assert(Ptr:FLOOKUP(globals last)YQS=Some(ValWord base))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
exists base;split;[|exact Low].
rewrite(Yao _ _(proj1(proj2(proj2 fork_site_checked)))(YbZn,last) (proj1(YP _ _ _ _ Alloc Mm))Safe _ _ Tail);exact Ptr.
Qed.
Theorem YjVq {F}(start sn:state 64 F)tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YtG sn ->Yo sn tab ->
exists base,FLOOKUP(globals sn)YQS=Some(ValWord base) /\w2n YF<=w2n base /\w2n base+360<=w2n tab.
Proof.
intros M B Site Hp.
destruct(Yfk9 start sn(proj1 M)Site)as(u & v & ret & last & At & Run & G & Path & Cl).
destruct(YkOy start u v ret M B At Run)as(base & Ptr & Low).
destruct fork_site_checked as(_ & _ & Safe & Post).
assert(P:FLOOKUP(globals sn)YQS=Some(ValWord base))by(rewrite(proj2(Yam _ _ Safe _ _ _ _ Cl Post Path)),G;exact Ptr).
destruct(Ykde start sn tab M B Site Hp)as(b & Pb & Hi);rewrite P in Pb;injection Pb as <-.
exists base;auto.
Qed.

Theorem YgE5 {F}(start sn s1:state 64 F)tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YtG sn ->Yo sn tab ->
reached YtG sn YMM s1 ->
exists base,FLOOKUP(globals s1)YQS=Some(ValWord base) /\w2n YF<=w2n base /\w2n base+360<=w2n tab.
Proof.
intros M B At Hp To;destruct(YjVq start sn tab M B At Hp)as(base & P & Bounds).
destruct(Yfk9 start sn(proj1 M)At)as(u & v & ret & last & _ & _ & _ & Path & C).
destruct fork_site_checked as(_ & _ & Safe & Post).
exists base;split;[|exact Bounds].
rewrite(proj2(Yam _ _ Safe _ _ _ _ C Post(Yn _ _ _ _ _ _ Path To))).
rewrite(proj2(Yam _ _ Safe _ _ _ _ C Post Path))in P;exact P.
Qed.
End QbSA.

Module Qcsf.
Import Base Classical.
Import words.
Import panSem.
Import Qly QwL Qafg Qb7 Qar QcV Qad QJ Qae Qa9 Qcb QQr Qmu QaO Qbb Qaq QgA QiK QQ.
Open Scope N_scope.

Theorem Ydw4 {F}(s t:state 64 F)hp bs pl rows n bo arr ws(cells:word 64->Prop):
mapped s ->mapped t ->be t=be s ->Yo s hp ->cells ws ->
YbO s bo arr pl rows n bs ws ->YpD s bs bo arr ->
frozen bo arr pl rows n bs cells s hp t ->YpD t bs bo arr.
Proof.
intros M Mt Byte H Ws Cat Sep Fr.
destruct(YIt bo arr pl rows n bs cells s hp t Mt Byte Fr)as(_ & _ & _ & Reads & _).
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Mt),(proj2 M);reflexivity).
destruct Cat as(_ & _ & (h & log & buf & items & r & Ptr & _ & _ & _ & _ & _ & Bind & Group & _ & Bounds & _) & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
pose proof(ProofBatch0075.QQr.YcHw s t bs hp items ltac:(lia)Dom
(fun a Inside=>Reads ws a Ws(read_block s hp bs pl rows n bo arr ws a Inside))Bind)as Bt.
assert(G:YdC t hp(YB9 bs pl rows n log bo arr buf)items).
{ apply(YwA s t hp hp _ items Group(N.le_refl _)Dom Byte).
intros item b len a I Seg Cell;apply(Reads ws a Ws);eapply read_table;
[exact(proj1(proj1 Group item I))|exact Seg|exact Cell|left;exists log,buf,items;auto]. }
intros top xs Slots Ready.
assert(E:xs=items)by(exact(Yt9 t top hp bs _ xs items Slots Bt Ready(fun q I=>proj1(proj1 G q I)))).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))).
Qed.
End Qcsf.

Module QbSB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Import QEz QaGV Qiu QahG Qaf Qafg QaVa Qci Qao Qaik QA9 QbNW Qbv Qbe QaM Qkb Qkg Q7G Qbg Qr1 Qbu.
Import alignment.
Import QbGi QZ.
Import Qafg QahG QaGV Qaik QA9 QwL Qa3 Qcw QcG Qct QcI Qdg Qd8 Qax Qbu Qc7 QnH Qae Qat QbL QBy Qwl Qbv Qyb Qd1 Qah Qabg Q7m QaL Qee Qff Qw3 QbY Qbdg QnG Qbc Qan Qa0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import QX5 QbJx QwL Qb7.
Local Abbreviation body:=Yavu.
Import QbCT QbCS Qb2M Qag Qbg Qafg Qkg QaGV QbNW.
Section Words.
Context {F:Type}(m:state 64 F)(h st pad word:word 64).
Hypothesis Mm:mapped m.
Hypothesis H0:Yo m h.
Hypothesis L0:w2n h<=w2n Yy.
Hypothesis Layout:YbY m st pad YF.
Hypothesis Above:w2n YF<=w2n word.
Hypothesis Below:w2n word+8<=w2n h.
Local Abbreviation P:=(fun t=>memory t word=memory m word).
Lemma word_same(u t:state 64 F):Yx t=Yx u ->P u ->P t.
Proof. intros E;cbv beta;rewrite(f_equal fst E:memory t=memory u);auto. Qed.
Lemma YlQ0 q args:Ya0d q=true ->YJ q(strlit "memcpy")args ->
QbCS.memcpy_index_ok m q args ->YcC body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
destruct(YbSW u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[Ya4x map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(YbSX q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold Ycst in Sh;destruct(Ya33 d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:YafF(strlit "memcpy")(d::rest)=Some x)by(unfold YafF;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(YdF5 u t(d::rest)b ls rt ret(w2n h)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
cbv beta;rewrite(Keep word Below);exact Pu.
Qed.
Lemma YlQU q args:Ya0d q=true ->YJ q(strlit "keccak256")args ->
YcC body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
destruct(YbSW u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[Ya4x map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(YbSX q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[]x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:YafF(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(QbCS.reached_sponge m Mm st pad Layout q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n YF)with 2701132496 in Sp2.
pose proof(YdCf u t _ b ls rt ret st pad(fun a=>a=word)(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a ->;change(w2n YF)with 2701132496 in Above;lia)
ltac:(intros vs o Av N2;rewrite(Yc0e u x a1 a2 p vs o Lx Av N2);
split;[change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a ->;lia])
Run)as Keep.
cbv beta;rewrite(Keep word eq_refl);exact Pu.
Qed.
Lemma YlRa q:List.In q YaNK ->environment_store q=true ->YdX body m P q.
Proof.
intros Member Store;destruct q;try discriminate Store.
intros u r t At Pu Run Flow;pose proof(path_mapped _ _ _ _ Mm At)as Mu.
assert(Dest:exists dst,eval u e=Some(ValWord dst) /\w2n h<=w2n dst).
{ destruct(Ybfb e)eqn:Fresh.
- exact(fresh_store_base m h(proj1 Mm)H0 L0 e e0 u At Fresh).
- assert(Only:List.In(panLang.Store e e0)(filter(fun q=>environment_store q && negb(YaN8 q))YaNK)).
{ apply filter_In;split;[exact Member|rewrite Store;cbn[YaN8];rewrite Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[Eq|[]];injection Eq as <- <-.
exact(Qb2M.listed_store_above m u h word Mm H0 L0 ltac:(lia)At). }
destruct Dest as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e0)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
cbn[memory set_memory];rewrite(Qc7.stores_above _ _ _ _ _ Lo W word ltac:(lia));exact Pu.
Qed.
End Words.

Import Qbe Qbu QA9 Qaik QahG Q7G QaVa Qci QaM QcG Qct QEz.
Definition Yd2n q:=match q with
|DecCall _ _ f _ _|Call _ f _=>negb(Yaux f) || YaEK q|_=>true end.
Example environment_allocators_tracked:forallb Yd2n YaNK=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdtU {F}(m a:state 64 F)h st pad x:
mapped m ->Yo m h ->w2n h<=w2n Yy ->YbY m st pad YF ->
caller_path YmV Ylo a Yeo m ->
w2n YF<=w2n x ->w2n x+8<=w2n h ->memory a x=memory m x.
Proof.
intros Mm H0 L0 Layout Path Above Below.
set(P:=fun t:state 64 F=>memory t x=memory m x).
destruct checked_environment_message_spine as(Check & Only & _).
assert(Ok:spine_ok Yavu m P YmV Yavu).
{ apply(YdYq Yavu m P(word_same m x)
prefix_leaf _ YmV _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only YaC3 q)eqn:Ro.
+ intros u r v A Pu E _;apply(word_same m x u v);[|exact Pu].
exact(Ydf YaC3 Ycv9 q Ro u v r(YN _ _(proj1 Mm)_ _ A)E).
+ apply(YlRa m h x Mm H0 L0 Above Below q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn[orb]in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(YaC3 f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(YN _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(word_same m x u v);[|exact Pu].
exact(Ycv9 f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold YcPy in Cal;destruct(Yaux f)eqn:Alloc.
* intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.

assert(Family:List.In f Ybrw).
{ unfold Yaux in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[Ybrw map List.In];tauto. }
destruct(YesB u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
assert(Tracked:YaEK q=true).
{ pose proof environment_allocators_tracked as E;apply List.forallb_forall with(x:=q)in E;[|exact In].
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];
cbn[Yd2n]in E;rewrite Alloc in E;exact E. }
destruct(Yo8 YaEK body m u q(w2n h)tracked_observer_checked(proj1 Mm)
environment_floor_checked ltac:(exists h;split;[exact H0|lia])Rloc Tracked)as(hu & Hu & Low & High).
destruct(Ybbl u t f args b ls rt ret hu Alloc Mu Enter Run Hu High)as(_ & Keep & _).
unfold P in *;rewrite(Keep x ltac:(lia));exact Pu.
* pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q)in Good;[|exact In].
cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;destruct Cal as[->| ->].
-- exact(YlQ0 m h x Mm H0 L0 Above Below q args Good Here(ordinary_copy_indices m h q args Mm H0 L0 In Here)).
-- exact(YlQU m h st pad x Mm H0 L0 Layout Above Below q args Good Here). }
apply(Yemn body m P YmV
ltac:(intros s t E;unfold P;rewrite(f_equal(@memory _ _)E:memory t=memory s);auto)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)Ylo a _ m Path(reached_root _ _)Ok);reflexivity.
Qed.
End QbSB.

Module Q5Q.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag QrB.

Lemma ordinary_lookup_data {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra cell directory floor:
mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Data Dom Byte L C;pose proof L as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
assert(Stop:Yo t h)by(unfold Yo;now rewrite Gl).
destruct(active_catalog_older_frame s t h h bs pl rows n bo arr tx log buf cell directory floor M Group C H Stop A
ltac:(lia)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)ltac:(intros;rewrite Gl;reflexivity))as(Gt & Ct).
split;[|exact Ct].
exact(YYc s t bs pl rows n bo arr tx log buf extra h h L Gt H Stop(N.le_refl _)Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Q5Q.

Module Q7U.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import extra.
Import panLang.
Import QHU QrB QoD Qe4 Qbo QBX Qau QT Qgh QaB QbR QbN.
Local Abbreviation account := (Yh guestFn_get_account).
Theorem ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite Yvf in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le & Ce).
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
forall base len a,extra base len ->YA base len a ->memory mid a=memory b a).
{ destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(fun _ _ _ _ _=>eq_refl)))].
assert(E:reached QG.entry_call start YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm & Cm).
split;[exact(YYc b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
intros base len a Own[_ EndA];specialize(Ext hp Hp base len Own);apply Keep;lia. }
destruct Transition as(Lm & Cm & Words);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
split;[exact Lt|split;[exact Ct|]];intros base len a Own A.
change(memory(Yl t)a=memory s a);rewrite Result.
exact(eq_trans(Words base len a Own A)(Saved base len a Own A)).
Qed.
End Q7U.

Module QVq.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QbH Qd5 QaZ Qbz QaM QQ Qdb Qab Qag QJ QG Qtm.

Open Scope N_scope.

Local Abbreviation check_body:=(Yh guestFn_check_transaction).
Local Definition YiVT(p:prog 64):bool:=
match p with DecCall name One f[Var Local addr] (Dec next _ _ _)=>
bool_decide(name=strlit "acct")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "sender")&&
bool_decide(next=strlit "base_fee")
|_=>false end.

Definition Y7J:prog 64:=
match prefix_target YiVT[strlit "sender"]check_body with
|Some p=>p
|None=>panLang.Skip
end.









Import extra.
Import Qax QaU QaN Qch Qao QcR QN Qad Qae.
Import alignment.




Local Definition check_name:=strlit "check_transaction".
Local Definition check_call(f:funname):bool:=bool_decide(f=check_name).














Local Opaque Yi.
End QVq.

Module QMX.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPq Qcp QT Qah QaU Qba Qjk Qbk Qcs Qdc Qaf QJ QiO QN QG Qmv QhV.

Open Scope N_scope.

Local Fixpoint preceding_calls(p:prog 64):list funname:=
if Yd6 p then[]else
match p with
| Seq a b|If _ a b=>preceding_calls a++preceding_calls b
| While _ b|Dec _ _ _ b=>preceding_calls b
| DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
| Call _ f _=>[f]
| _=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
| S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(YbbR f)++tail)
| _,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000[](preceding_calls QG.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.

Local Example witness_after_initialization:
forallb(cut_entry Yd6 witness_read_suffix before_name)(functions guestAst)=true /\
Ye0 Yd6 witness_read_suffix before_name QG.entry_call=true /\
Ye0 Yd6 witness_read_suffix before_name after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example nibble_stable:keeps_key YaD YsQ Yec=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque functions keeps_key Qah.entry_ok forallb.

Theorem indexed_witness_nibble_order input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read s ->
Ya12 s YaD 64.
Proof.
intros D start Visit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & st & K & Before & After).
pose proof(Yc9 Yd6 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YaBP input ctxt initial k st D Before)as(bs & ptr & B & P & Fit).
pose proof(YN _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Code
(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.

Import QVq.
Local Definition sender_read(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account")|_=>false end.
Local Example sender_read_after_initialization:
forallb(cut_entry Yd6 sender_read before_name)(functions guestAst)=true /\
Ye0 Yd6 sender_read before_name QG.entry_call=true /\
Ye0 Yd6 sender_read before_name Y7J=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YbyR input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start Y7J s ->
Ya12 s YaD 64.
Proof.
intros D start Visit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_read_after_initialization as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & st & K & Before & After).
pose proof(Yc9 Yd6 _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YaBP input ctxt initial k st D Before)as(bs & ptr & B & P & Fit).
pose proof(YN _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Code
(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Code nibble_stable After));exact P.
Qed.
End QMX.

Module Q3b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag QrB.

Import extra.
Import Q5Q Q7U QVq QMX QbL.
Local Abbreviation account := (Yh guestFn_get_account).
Local Definition read_tail := match Y7J with DecCall _ _ _ _ body=>body|_=>Skip end.
Local Example YfY1:Y7J=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]read_tail.
Proof. reflexivity. Qed.
Definition YoR bs pl rows n bo arr tx log buf b len :=
Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len /\w2n bs<=w2n b.
Lemma Ya4V {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Ycs bs pl rows n bo arr tx log buf(YoR bs pl rows n bo arr tx log buf)s.
Proof.
intros Group;split;[exact Group|].
destruct Group as(h & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & Block & Tx & _ & Gr & Range).
split.
- intros hp H b len[Owned Low];unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Range b len Owned).
- intros hp os fs H Bl Tr G q I b len c k[Owned Low]Seg;exact(proj2(proj1 G q I)b len c k Owned Seg).
Qed.
Local Example Ya1I:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(account,One)).
Proof. vm_compute;reflexivity. Qed.
End Q3b.

Module Q1u.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QiI QdJ QasK QgC QbM QhA QrB.

Import QPk QgA QlC Qa4.

Import QHU Qf8 Q78 Qm8 Qtn QaHW QWI QKr Qbc Qui QDw.
Import panLang.
Import QT QdV QlY QbT.
Local Abbreviation body:=(Yh guestFn_get_code).

Lemma Yb40 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra:
let key:=YE bs in
Ycs bs pl rows n bo arr tx log buf extra s ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n key)52 ->
Ycs bs pl rows n bo arr tx log buf extra t.
Proof.
intros key(Group & Bounds & Apart)Low End Gl Dom Byte Around.
split;[exact(Y2C s t bs pl rows n bo arr tx log _ Group Low End Gl Dom Byte Around)|].
split;[intros hp H;apply(Bounds hp);unfold Yo in *;now rewrite Gl in H|].
destruct Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range).
set(owns:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(Bl':List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Around;left;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Around;right;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(G:YdC t hp owns(old++fresh)).
{ apply(YwA s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(_ & Away).
specialize(Away key 64 b len(active_key_region bs pl rows n bo arr tx log _)Sg).
unfold YS in Away;apply Around;lia. }
intros h os fs H B T Items.
destruct(Ypk t hp h bs tx _ _ old fresh os fs owns owns Bl' Tr' G B T Items)as(<- & <-).
exact(Apart hp old fresh Ptr Bl Tr Gr).
Qed.

Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (Ycs bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma Ygvu(s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
layout t /\forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Layout Own Bound Addr Run.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,extra b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YA;rewrite(Ynn addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(YdJj bs pl rows n bo arr tx log buf extra en fin false row(Yv item)addr(n2w 1)rv
Le Member Se Me T K V Fit Query Body)as(Lf & Keep).
split;[change(layout(Yl t));rewrite Exit;exact Lf|].
intros b len a R W;change(memory(Yl t)a=memory(Yl s)a).
rewrite Exit,<-Entry;exact(Keep b len a R W).
Qed.

Theorem YctY(s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
layout t /\forall b len a,extra b len ->YA b len a ->
(w2n a+8<=w2n addr \/w2n addr+52<=w2n a) ->memory t a=memory s a.
Proof.
intros M Layout Own Key Low Bound Run.
destruct(Yaaq s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- split;[|intros;exact(f_equal(fun m=>m a)(f_equal fst Data))].
exact(Yb40 s t bs pl rows n bo arr tx log buf extra Layout Low Bound(f_equal snd Data)Dom Byte
(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(Yb40 s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(Ygvu u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark)as(Lm & Keep).
split;[|intros b len a R W E;rewrite(f_equal fst Final:memory t=memory mid), (Keep b len a R W);exact(Around a E)].
exact(Yb40 mid t bs pl rows n bo arr tx log buf extra Lm Low Bound(f_equal snd Final)Df Bf
(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Code.

Import QQL Q3b QqA QbR Qba Qb4.
Theorem admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->YA b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory t a=memory s a.
Proof.
intros D start Out Site Cell Buf Early End Own Layout Scan Run.
pose proof Layout as(Group & _).
destruct(YoV input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & Bs & _);rewrite Bs in Name;injection Name as <-.
pose proof(YuZ input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YctY bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))Layout(Own ltac:(lia))Key ltac:(lia)ltac:(lia)Run)as(L & Keep).
destruct(YjXq bs pl rows n bo arr tx log buf cell dir floor Cell Buf Early End
input ctxt s0 k out s t rv D Out Site(conj Group Scan)Run)as(_ & S).
exact(conj L(conj S Keep)).
Qed.
Theorem admission_get_code input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->YA b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory t a=memory s a.
Proof.
intros regions D start Out Site Cell Buf Early End.
apply(admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Cell Buf Early End).
intro Low;left;split;[apply active_key_region|exact Low].
Qed.
End Q1u.

Module QaJc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.

Import QD2 QbSw QcD QT9.
Section StorageHeader.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma YjVx(s t:state 64 F) (in_block:bool)row tab key value ret:
Ycs bs pl rows count bo arr tx log buf extra s ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall b len a,regular b len ->YA b len a ->memory t a=memory s a) /\
forall peer p a,List.In peer tx_rows ->Yj s tx(record_offset peer)=Word p ->p<>tab ->
YA p 88 a ->memory t a=memory s a.
Proof.
intros((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YdC s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Yct key(record_key_size row)a ->exists b len,combined b len /\YA b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).
destruct(Yapa s t hp combined pre item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
split.
- intros b len x R W;apply(Keep b len x);[left;left;exact R|exact W].
- intros peer p x Mem Cell Diff InWord.
destruct(Ybg s tx _ _ peer Tx Mem)as(xs & q & ys & Eq & (_ & Sl) & _).
change(Yj s tx(record_offset peer)=Word(Yv q))in Sl.
rewrite Sl in Cell;injection Cell as <-.
assert(Hq:List.In q(pre++item::post)).
{ rewrite <-ListEq;apply in_or_app;right;rewrite Eq;apply in_elt. }
apply(Keep(Yv q)88 x);[right;exists q;split;[|left;auto]|exact InWord].
apply in_app_or in Hq as[A|[E|B]];[apply in_or_app;auto|subst q;congruence|apply in_or_app;auto].
Qed.
Lemma YcZ6(s t:state 64 F) (in_block:bool)row tab key value ret:
Ycs bs pl rows count bo arr tx log buf extra s ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall storage,Yj s tx 32=Word storage ->
(if in_block then True else record_offset row<>32) ->
Yj t tx 32=Word storage /\ Yj t storage 56=Yj s storage 56.
Proof.
intros Layout Member Slot M T K V Fit Covered Run storage Storage Other.
set(peer:=Build_record_table 32 20 24 8).
assert(Index:List.nth_error tx_rows 3=Some peer)by reflexivity.
pose proof(List.nth_error_In _ _ Index)as InPeer.
pose proof(proj1 Layout)as Group.
assert(Diff:storage<>tab).
{ destruct in_block.
- intros E;exact(Yfm0 s bs pl rows count bo arr tx log builder row peer tab storage Group Member InPeer Slot Storage(eq_sym E)).
- destruct(List.In_nth_error _ _ Member)as(i & I).
apply(Ydgy s bs pl rows count bo arr tx log builder 3 i peer row storage tab Group Index I);[intro E;subst i;rewrite Index in I;injection I as <-;contradiction Other;reflexivity|exact Storage|exact Slot]. }
destruct Group as(h & os & fs & Hp & Al & Lim & Bf & Tf & Bs & Ts & Bl & Tr & U & Gr & B).
destruct(Ybg _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(Yj s tx 32=Word(Yv q))in Field;rewrite Storage in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yc1 s h q(Yv q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_ & Limit).
destruct(YjVx s t in_block row tab key value ret Layout Member Slot M T K V Fit Covered Run)as(Regular & Peer).
split.
- unfold Yj;rewrite(Regular tx 72(tx+n2w 32)%w);[exact Storage|right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- apply(Peer peer storage _ InPeer Storage Diff).
rewrite Addr;unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End StorageHeader.
End QaJc.

Module QSd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.

Import QD2 QaJc QHU QcD.
Section StorageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf storage:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation layout := (Ycs bs pl rows count bo arr tx log buf extra).
Definition Yhf(s:state 64 F):=Yj s tx 32=Word storage /\Yd5 s storage.
Lemma Yhcy(s t:state 64 F)hp floor:
layout s ->Yo s hp ->floor<=w2n tx ->w2n tx+72<=w2n storage ->Yhf s ->
(forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yhf t.
Proof.
intros((h & os & fs & Hp & _ & _ & _ & TxFit & _ & _ & _ & Tr & _ & Gr & _) & _)H Low Above(Sl & Rt)Old.
unfold Yo in Hp;rewrite H in Hp;injection Hp as <-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg _ _ _ _ _ Tr InPeer)as(xs & q & ys & Eq & (_ & Field) & _).
change(Yj s tx 32=Word(Yv q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yc1 s hp q(Yv q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_ & Bound).
rewrite <-Addr in Bound. unfold Yhf,Yd5,Yj.
split;rewrite Old;first[exact Sl|exact Rt|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
Lemma YaeA(s t:state 64 F)hp:
layout s ->Yo s hp ->w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yhf t.
Proof. exact(Yhcy s t hp(w2n bs)). Qed.
Lemma YgvQ(s t:state 64 F)addr ret :
mapped s ->layout s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yhf s ->Yhf t.
Proof.
intros M Layout Addr[Fit Query]Run(Sl & Rt).
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:layout ent)by(change(layout(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).
assert(SlE:Yj ent tx 32=Word storage)by(change(Yj(Yl ent)tx 32=Word storage);rewrite En;exact Sl).
destruct(YcZ6 bs pl rows count bo arr tx log buf extra ent fin true YaC(Yv item)addr(n2w 1)v
L In SlotE Me T K V Fit Query Body storage SlE ltac:(first[exact Logic.I|discriminate]))as(SlF & Root).
change(Yhf(Yl t));unfold Yhf,Yd5;rewrite Exit;split;[exact SlF|].
change(Yj fin storage 56=Word(n2w 0));rewrite Root;change(Yj(Yl ent)storage 56=Word(n2w 0));rewrite En;exact Rt.
Qed.
Lemma Ygv5(s t:state 64 F)addr :
mapped s ->layout s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->
Yhf s ->Yhf t.
Proof.
intros M Layout Addr[Fit Query]Run(Sl & Rt).
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:layout ent)by(change(layout(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).
assert(SlE:Yj ent tx 32=Word storage)by(change(Yj(Yl ent)tx 32=Word storage);rewrite En;exact Sl).
destruct(YcZ6 bs pl rows count bo arr tx log buf extra ent fin false row(Yv item)addr(n2w 1)v
L In SlotE Me T K V Fit Query Body storage SlE ltac:(first[exact Logic.I|discriminate]))as(SlF & Root).
change(Yhf(Yl t));unfold Yhf,Yd5;rewrite Exit;split;[exact SlF|].
change(Yj fin storage 56=Word(n2w 0));rewrite Root;change(Yj(Yl ent)storage 56=Word(n2w 0));rewrite En;exact Rt.
Qed.
End StorageMarks.
End QSd.

Module Q7w.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QbL QY Q0N QaN QaZ Qbz QQ QJ QD9 QrC Qapo Qe0 QaG Qar QG Qad Qtm Qav.

Import QU Qat Qab Qae.

Open Scope N_scope.

Lemma Yc8S {F}(s z:state 64 F):
mapped s ->child_run YB1 s sender_body z ->
(forall hp,Yo s hp ->aligned 3 hp /\w2n hp<=w2n Yy) ->
exists key stop,Yo s key /\Yo z stop /\Ya z(strlit "sender")key /\
aligned 3 key /\aligned 3 stop /\w2n key+24<=w2n stop<=w2n Yy /\
memory z=memory s /\globals z=globals s |+ (strlit "heap_ptr",ValWord stop).
Proof.
intros Ms Edge Bounds.
destruct(YoS[]Yc4M _ _ _ _ _ sender_body s z
recovery_sender_route(proj1 Ms)Edge)as(pc & ls & rt & v & t & (vs & A & L & _) & Run & ->).
change(Some[ValWord(n2w 24)]=Some vs)in A;injection A as <-.
rewrite(proj1 Ms)in L;destruct(YdY _ _ _ _ _ _ _ _ Yet L)
as(size & Val & Argument & ->);injection Val as <-.
destruct(YdK(set_locals ls(dec_clock s))t(n2w 24)v
(proj1 Ms)Argument Run)as(key & Ptr & Room & Cap & -> & Mem & Glob).
change(Yo s key)in Ptr.
destruct(Bounds key Ptr)as(Align & Limit).
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
exists key,(Yaa key(n2w 24));split;[exact Ptr|].
split.
- unfold Yo;change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yaa key(n2w 24)))).
rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- split.
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ split;[exact Align|split].
* unfold Yaa;apply aligned_align.
* exact(conj(conj Room Cap)(conj Mem Glob)).
Qed.
End Q7w.

Module QYv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo /\len=Yc5 bo arr.
Lemma receipt_gap_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n bo<=w2n arr ->YGb s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Ycs bs pl rows n bo arr tx log buf(receipt_gap_region bo arr)s.
Proof.
intros Group Order Sep;split;[exact Group|split].
- destruct Group as(h & _ & _ & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
intros hp H b len[-> ->];unfold Yo in H,P;rewrite H in P;injection P as <-.
pose proof(Bounds bo 72 ltac:(left;right;right;right;left;left;right;left;auto)).
pose proof(Bounds arr 128 ltac:(left;right;right;right;left;left;right;right;auto)).
unfold Yc5;lia.
- intros h os fs H B T G item I b len c k[-> ->]Seg;exact(Sep h os fs B T G item I c k Seg).
Qed.
Lemma layout_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log buf:
Ycs bs pl rows n bo arr tx log buf(receipt_gap_region bo arr)s ->
YGb s bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros((hp & old & fresh & Ptr & _ & _ & _ & _ & _ & _ & B & T & _ & G & _) & _ & Apart)
h os fs Bl Tr Group.
destruct(Ypk s hp h bs tx _ _ old fresh os fs _ _ B T G Bl Tr Group)as(<- & <-).
intros item I c k Seg;exact(Apart hp old fresh Ptr B T G item I bo(Yc5 bo arr)c k(conj eq_refl eq_refl)Seg).
Qed.

Theorem ordinary_sender_allocation_layout {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
(forall hp a,Yo m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a) /\
forall extra,Ycs bs pl rows n bo arr tx log buf extra m ->Ycs bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B U P At Path Cut Mf(pub & count & txs & rcs & Pub & Count & Fields & Lo & Sz & Hi)
(Out & _)Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st & Tail & St & Ms & BoName & After).
destruct(proj2(proj2(proj2 Fields))24 txs(or_intror(or_intror(or_introl eq_refl))))as(_ & Dom & W).
destruct Out as(h & sk & hdr & tab & Heap & _ & _ & Order & (Bo & _ & (endhp & EndHp & Bound & Cap) & _) & _).
unfold Yo in EndHp;rewrite Heap in EndHp;injection EndHp as <-.
destruct(After h Heap)as(Older & Transfer).
pose proof(path_mapped _ _ _ _ M At)as Mm.
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:Yj st bo 24=Word txs).
{ unfold Yj;rewrite Older;[exact(eq_trans Slot W)|rewrite Yq by(pose proof(w2n_lt arr);lia);lia]. }
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor Group Scan)as(Gs & Cs & Layout).
pose proof(layout_receipt_gap st bs pl rows n bo arr tx log buf
(Layout _(receipt_gap_layout m bs pl rows n bo arr tx log buf Group ltac:(lia)(Gap tx log buf Group))))as GapS.
destruct(descriptor_path_to_sender_layout start st alloc pub count txs bs pl rows n bo arr tx log buf c dir floor
M B St Tail Pub Count Lo ltac:(lia) (eq_trans BoName Bo)DomS SlotS Bs ltac:(lia)ltac:(lia)GapS Gs Cs)as(Ga & Ca & Keep & Lift).
split;[exact Ga|split;[exact Ca|]]. split;[|intros extra L;exact(Lift _(Layout _ L))]. intros hp a Hp Above End.
unfold Yo in Hp;rewrite Heap in Hp;injection Hp as <-.
exact(eq_trans(Keep a Above)(Older a End)).
Qed.
Theorem ordinary_sender_allocation_frame {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
forall hp a,Yo m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words & _);exact(conj G(conj C Words)).
Qed.

Theorem ordinary_sender_allocation_witness {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor /\
forall hp a,Yo m hp ->w2n arr<=w2n a ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G & C & Words).
split;[exact G|split;[exact C|]]. intros hp a H Lo Hi;exact(Words hp a H(or_intror Lo)Hi).
Qed.

Theorem ordinary_sender_allocation_cells {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
cells c ->
(forall off,List.In off[48;56] ->Yj alloc pl off=Yj m pl off) /\
(forall off,List.In off[56;64] ->Yj alloc bo off=Yj m bo off).
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap. intros C.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_ & _ & Keep).
destruct Inv as((h & sk & hdr & tab & Hp & _ & _ & Order & (_ & _ & (endhp & EndHp & Bound & Cap) & _) & _) & Cats).
destruct(Cats c C)as((_ & _ & Pl & _) & _).
unfold Yo in EndHp;rewrite Hp in EndHp;injection EndHp as <-.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;
apply(Keep h _ Hp);rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End QYv.

Module Qa5o.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qfs Qbe Qag Qbv Qyb Qd1 Qbr Qbw QbU.
Import Qti QfC Qlb QaS Qg7.
Import QcR.
Import QOi Qkr.
Import QbbZ QbD.
Import QPw QOq QaJb QJa QcJ Qak QSo.
Import QAG QOl.
Import Qabg QPQ QaV.
Import QbmY QaS1 Qiw QbCz Qayk Qby.
Import QaCf.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs Qad QG QZ Qaa QQ Qdv QU Qbc QaL Qg0.
Import QBn QbK QBt QvL Qai QbG Qww QfO Qtg.
Import QCb Qxi Qa8 Qaw Q4I QaM Qbu QcL Qab Qd8 QarF QcG.
Import QajP QaxO QCv Qaq7 Q0y QbtJ Qawk QanT Qei Qae Qs1 Qci QbB QxU.
Import QBK QMN QAc Qbt QjH QiO Qah ProtectedGlobal QcI Qct Qdg QeM Qam.
Import words alignment.
Import QT QN QJ Qax Qch Qxk QtD Qae Qtg QCi QA8 Qa0 Qw3 Qee Qff QbY Qan Qad QG QZ QhG Qaa QQ QU QaL Qg0 QbB.
Import QBp Qawk Qjr Qdg QcI Qct.
Import QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import QjH Qbt Qam QeM QiH.
Import QarF QxU Qde Qdv Qab.
Import QJa QrA.
Import QgF Qbk Qba Qez QaU Qby Qah Qdl Qbc Qaf.
Import alist.
Import option.

Import QaB QT Q8d QaHS QaL QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import Qaq7 QCv QaxO Qayk QaS1.
Import Qzn Qbv7 QCG QhV Qba QgF QbR Qde QJa Qaa Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybe.
 
Import Qsf QeH QaUu.
Import QkP Qm6 Qbs QcL Qaw Qct QbR QZ.
Definition YaFM(p:prog 64):=match p with panLang.Call _ f[]=>bool_decide(f=strlit "state_fresh_tx")|_=>false end.
Definition YbbL:prog 64:=panLang.Call(Some(None,None))(strlit "state_fresh_tx")[].
Example fresh_after_block_record:
forallb(cut_entry Yid YaFM Yvo)(functions guestAst)=true /\
Ye0 Yid YaFM Yvo QG.entry_call=true /\
Ye0 Yid YaFM Yvo YbbL=false /\
forallb(YaE YaFM Qct.writer_family)(functions guestAst)=true /\
excludes_site YaFM Qct.writer_family YtI=true /\
forallb(YaE YaFM YMV)(functions guestAst)=true /\excludes_site YaFM YMV YpV=true /\
YaFM Yaq=false /\YaFM(Seq YpV YrY)=false /\YaFM YbbL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhLr {F}(start s t:state 64 F)lower bo off:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start YbbL s ->lower<=clock s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->
evaluate(YbbL,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(YaTy YaFM YbbL start s lower fresh_after_block_record M B Prior Saved At Time)
as(b & h & G & Hp & Room);rewrite Bo in G;injection G as <-.
assert(A:Y7 s).
{ eapply(YkX YaFM start s YbbL lower);try eassumption;try reflexivity;
try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp & fp & sp & Ptr & Ord);rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YcW s t None _ _ Run)as(body & ls & sh & v & z & (vs & Args & Look & Tick) & Exec & Frame & Loc).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
change(memory(Yl t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbHh en z v(bo+n2w off)%w Ms Exec hp fp sp Ptr Ord ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as(next & P & O & Grow & Keep);exact Keep end.
Qed.
End Qa5o.

Module QQM.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QlL Qoa.
Import QaN QalD Qadi Qbu Qa8 Qdb QaM Q3K Qbld Qa5o Qah Qci Qag.
Lemma cut_path_reaches {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->reached p s target u.
Proof.
induction 1;[apply reached_root| | |];eapply Yn;[|exact IHcaller_path| |exact IHcaller_path| |exact IHcaller_path];
eapply reached_child;[apply reached_root|eapply dec_run;eassumption|apply reached_root|eapply seq_right_run;eassumption|apply reached_root|eapply continuation_run;eassumption].
Qed.
Lemma YzM {F} mark target(u s:state 64 F)p q:mark(Seq p q)=false ->caller_path mark target u(Seq p q)s ->
exists t,evaluate(p,s)=(None,t) /\caller_path mark target u q t.
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.


Import QeK.
End QQM.

Module Qadx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbO.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yy).

Import Qmb Qac QL8 QWl QKz.
Import QSi QbX Qas Qem QaM QeK Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QjN Qci Qbu Qde.
Import QOe QEz Qwk QLu QiK Qam QAc Qn0 Qa8 QA9 QQM QaN.
Local Abbreviation full:=(YdF false).
Local Abbreviation price_mark:=(Yfy "price").



Section Phases.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).
Local Abbreviation tables:=(Ybvk bo arr pl rows n bs cells).




End Phases.
End Qadx.

Module Q5p.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Local Abbreviation price := (Yfy "price").
Local Definition validation(f:funname) := bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks :
first_before mark price(YdF false)=Some YB1 /\
spine_slot price(strlit "sender")sender_body=true /\
Ylk validation(before_mark price Ya1W)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Theorem ordinary_admission_route_layout input ctxt s0 k m p lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(YdF false)m ->lower<=clock p ->
caller_path price YfP p(YdF false)m ->
exists alloc key,caller_path mark YB1 alloc(YdF false)m /\
Yo alloc key /\Ya p(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor extra,
let regions:=Ymy extra key in
w2n YF<=w2n bs ->w2n bs<=floor ->
Ycs bs pl rows n bo arr tx log buf extra alloc ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->
w2n bs+80<=w2n key /\query_owned regions key /\Ycs bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
destruct admission_prefix_checks as(First & Slots & Read).
destruct(Yzh mark price _ _ _ _ _ Path First)as(alloc & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(Yn _ _ _ _ _ _ At A)as Ra.
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YQm price YfP p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)
as(pc & ls & rt & v & z & _ & _ & Edge & Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yc8S _ _(path_mapped _ _ _ _ M Ra)Edge
(fun hp=>Yc8N start alloc lower hp M Base U P Ra ltac:(lia)))as(key & hp & Hkey & Hptr & Sender & Al & Ah & Space & Mem & G).
pose proof(YBr _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YaKN _ _ _ _ _ _ Body eq_refl)as(post & Run & End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start Ya1W post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
pose proof(ordinary_recovery_from_binding input ctxt s0 k alloc key hp _ post lower D U P Rb Run
ltac:(pose proof(YaH _ _ _ _ E);lia)Ra Hkey Hptr Sender Al Ah Space Mem G)as Recover.
destruct(YfW _ _ _ _ _ End)as(last & Before & Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact YcEW).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(Yf6 _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(Yn _ _ _ _ _ _ Post E)as Rp.
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor extra regions SB Below Layout Scan.
destruct(Recover bs pl rows n bo arr tx log buf extra SB Layout)
as(Q & L & Fit & Old & Sc).
destruct(ordinary_lookup_data post p bs pl rows n bo arr tx log buf(Ymy extra key)c dir floor Mp
(eq_trans(eq_sym Data)Kept)ltac:(rewrite(proj2(path_mapped _ _ _ _ M Rp));exact(eq_sym(proj2 Mp)))
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rp);symmetry;exact(Qbg.reached_byte_order _ _ _ _ Post))
L(Sc c dir floor Below Scan))as(Lp & Cp).
split;[exact Fit|split;[exact Q|split;[exact Lp|split;[exact Cp|]]]].
intros a Lo Hi;rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post);exact(Old a Lo Hi).
Qed.
Theorem ordinary_admission_route input ctxt s0 k m p lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(YdF false)m ->lower<=clock p ->
caller_path price YfP p(YdF false)m ->
exists alloc key,caller_path mark YB1 alloc(YdF false)m /\
Yo alloc key /\Ya p(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor,
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
w2n YF<=w2n bs ->w2n bs<=floor ->
YaV alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->
w2n bs+80<=w2n key /\query_owned regions key /\Ycs bs pl rows n bo arr tx log buf regions p /\
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Heap & Sender & Step).
exists alloc,key;split;[exact Head|split;[exact Heap|split;[exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Below Group Scan.
exact(Step bs pl rows n bo arr tx log buf c dir floor(YoR bs pl rows n bo arr tx log buf)
SB Below(Ya4V _ _ _ _ _ _ _ _ _ _ Group)Scan).
Qed.




Import Qadx QEz Qa8.
End Q5p.

Module Qdpb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qat Qae Qad QQ QU Qbd Qzq Qse Qfk Qam.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Import Qvc QCd Qc2 QbN QaB QdK QaS.
Import QbmK QaZF QGK Qgn QbbH QmM QaF Qa7 QaP QJ.
Import Qac Qcp3 QabT Q66 QgP QaI QsO QmG QaX QX4 QaNg.
Import QboL Qr4 Qc9.
Import QaL Qjd Qea QY.
Import alignment byte.
Import Q7m QiL Qk3 QaXD.
Import QchL Q3Z QcpI.
Fixpoint sender_bytes_match {F}(fuel:nat)(s:state 64 F)(stored key:word 64):bool:=
match fuel with O=>true|S n=>sender_bytes_match n s stored key &&
bool_decide(Yg7 s(stored+n2w(N.of_nat n))%w=Yg7 s(key+n2w(N.of_nat n))%w)end.
End Qdpb.

Module Qdpc.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import QHy Qh6 Qe0 Qa4 Qra.
Import QaA2 Qaja QFL QaG QnD Qcd QAu Qar Qk2 QVm Q80.
Import QaL QaBw QzM Qjo Qbf.
Import Qdpb QchL QboL Q2w Q3Z.
Lemma Yk7e ks stride i:YaZ1 ks(n2w stride)i=QkU.slot_address ks i stride.
Proof. unfold YaZ1,QkU.slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n i)at 1;rewrite word_mul_n2w;reflexivity. Qed.
End Qdpc.

Module QbNY.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Import alignment.
Import Qai8 Q2i Q2w QkU Qjd Qk3.
Import QcTg.
Theorem YlGl {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value key ret :
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall j,j<size ->Yg7 t(byte_offset(slot_address keys next stride)j)=Yg7 s(byte_offset key j).
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:Ya pre(strlit "key")key)by(apply Yav;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->Yg7 pre a=Yg7 s a).
{ intros a Safe;change(Yg7 z a=Yg7 entry a);unfold Yg7,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node)as(Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros j J.
change(Yg7 fin(byte_offset(slot_address keys next stride)j)=Yg7 s(byte_offset key j)).
rewrite(proj1(YfGs pre fin tab next size stride keys nodes order pos cap value key ret
Cp Tp(YaS _ _ _)Kp SR Sep Vp(YZS _ _ _ _ _ _ _ _ _ _ LayoutP Ix)Tail)j J).
exact(Same _(NoAlias j J)).
Qed.
Import Q5m QwX QeQ QcD QsO QmM QcTd Qac.
Lemma YiMK {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value key ret:
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> forall j,j<size ->Yg7 t(byte_offset(slot_address keys idx stride)j)=Yg7 s(byte_offset key j).
Proof.
intros Key SR Sep Outside M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,Key,V in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id & G & H & Lay).
pose proof(YlGl entry z tab idx size stride keys nodes order pos cap value key val eq_refl SR Sep Outside M eq_refl eq_refl Head Ix Bound Layout Call)as Copy.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
destruct(YcM _ _ _ _ _ _ Tail)as(fin & Store & End).
pose proof(YoG _ _ _ End)as EndState.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Lp:Ya pre(strlit "nl")idx)by apply YaS.
destruct(YbE pre fin _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp)Lp Store)as(_ & _ & Other).
intros j J;set(addr:=byte_offset(slot_address keys idx stride)j).
assert(Apart:byte_align addr<>(tab+n2w 56)%w).
{ destruct Layout as((Lo & NR & BoundO) & KLo & KN & PosBound & Width & _).
pose proof(N.mul_le_mono_r _ _ stride Ix);assert(Small:w2n keys+w2n idx*stride+j<dimword 64)by(pose proof(w2n_lt nodes);nia).
assert(Off:w2n addr=w2n keys+w2n idx*stride+j)by(unfold addr;apply YcBN;lia).
intro E;apply(f_equal w2n)in E;unfold byte_align in E;rewrite w2n_align,Yq in E by(pose proof(w2n_lt nodes);lia).
change(w2n addr/8*8=w2n tab+56)in E;lia. }
change(Yg7 u addr=Yg7 s(byte_offset key j));rewrite EndState.
change(Yg7 fin addr=Yg7 entry(byte_offset key j));rewrite <- (Copy j J);fold addr.
unfold Yg7,mem_load_byte;destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & B & _);rewrite D,B,Other by exact Apart;reflexivity.
Qed.
Theorem YiAO {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value key ret:
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall j,j<size ->Yg7 t(byte_offset(slot_address keys idx stride)j)=Yg7 s(byte_offset key j).
Proof.
intros Key SR Sep Outside M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab keys nodes order pos size stride cap)by
(change(YdP z tab keys nodes order pos size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
assert(Key0:Ya st0(strlit "key")key)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
intros j J;change(Yg7 fin(byte_offset(slot_address keys idx stride)j)=Yg7 s(byte_offset key j)).
rewrite(YiMK st0 fin tab idx size stride keys nodes order pos cap value key ret Key0 SR Sep Outside
(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R j J).
exact(Yf0g st0 s _ Frame).
Qed.

Import QpO QkX Q7m QeQ Qr4 QboL QaZF Qdpc Q0N.
Theorem YfTf {F}(s t:state 64 F)tab idx stride keys nodes order pos cap value key ret:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
idx<>n2w 0 ->Yd5 s tab ->Ydj s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdP s tab keys nodes order pos 20 stride cap ->
(forall j,j<20 ->Y1C tab order cap(byte_align(byte_offset key j))) ->
w2n key+20<=dimword 64 ->
(w2n(slot_address keys idx stride)+20<=w2n key \/w2n key+20<=w2n(slot_address keys idx stride)) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Y9a t tab keys(n2w stride)nodes idx key /\memory t(YbJ nodes idx(n2w 8))=value.
Proof.
intros M T K V Nz Empty Head Ix Bound Layout Out Fit Sep Run.
pose proof Layout as((Hdr & NR & Lim) & _).
assert(Away:forall j,j<20 ->byte_align(byte_offset key j)<>(tab+n2w 64)%w).
{ intros j J Eq;specialize(Out j J);rewrite Eq in Out;unfold Y1C in Out.
rewrite Yq in Out by(pose proof(w2n_lt nodes);lia);lia. }
pose proof(YiAO s t tab idx 20 stride keys nodes order pos cap value key ret K Fit Sep Away M T V Empty Head Ix Bound Layout Run)as Copied.
destruct(YaGW s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run)
as(_ & (_ & _ & _ & _ & _ & Len & Str & Ks & Ns & _) & _ & Root & Tree & _).
split;[|exact(Ydtz s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run)].
split;[exact Len|split;[exact Str|split;[exact Ks|split;[exact Ns|split;[exact Root|split;[exact(proj1(Tree idx eq_refl))|split;[exact Nz|]]]]]]].
intros(j & x & y & J & X & Y & Ne);rewrite Yk7e in X.
change(Yg7 t(byte_offset(slot_address keys idx stride)j)=Some x)in X;rewrite(Copied j J)in X.
assert(Same:Yg7 t(byte_offset key j)=Yg7 s(byte_offset key j)).
{ unfold Yg7,mem_load_byte;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);rewrite D,B,
(Ya3V s t tab idx 20 stride keys nodes order pos cap value ret M T V Empty Head Ix Bound Layout Run _(Out j J));reflexivity. }
change(Yg7 t(byte_offset key j)=Some y)in Y;rewrite Same in Y;congruence.
Qed.

Import Qco QdV QaO Qc1.
Theorem YiNl {F}(s t:state 64 F)tx tab top key owns:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 8 tab ->
YyJ s top tab 20 24 owns ->w2n top<=w2n key ->aligned 3 key ->w2n key+20<=dimword 64 ->
Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->
exists ks ns,Y9a t tab ks(n2w 24)ns(n2w 1)key /\
memory t(YbJ ns(n2w 1)(n2w 8))=Word(n2w 1) /\globals t=globals s /\
forall a,w2n a+8<=w2n tab \/w2n top<=w2n a ->memory t a=memory s a.
Proof.
intros M Ts Slot(ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _)Low Align Fit Addr Run.
destruct(YkP s t 8 "addr" tx tab key(proj1 M)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & En & Body & Exit).
set(cap:=2*half)in *.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite En;exact M).
assert(L:YdP en tab ks ns ord(n2w 0)20 24 cap)
by(change(YdP(Yl en)tab ks ns ord(n2w 0)20 24 cap);rewrite En;exact Layout).
assert(H:Ydj en tab(n2w 0)(n2w 1)cap 24)
by(change(Ydj(Yl en)tab(n2w 0)(n2w 1)cap 24);rewrite En;exact Head).
assert(E:Yd5 en tab)by(change(Yd5(Yl en)tab);rewrite En;exact Empty).
pose proof Layout as((Lo & NR & Lim) & Base & KN & _).
assert(Out:forall j,j<20 ->Y1C tab ord cap(byte_align(byte_offset key j))).
{ intros j J;right;unfold byte_align;rewrite w2n_align,Yzo by lia.
apply aligned_w2n in Align;change(w2n key mod 8=0)in Align;change(w2n ord+(cap+1)*8<=(w2n key+j)/8*8);lia. }
assert(Sep:w2n(slot_address ks(n2w 1)24)+20<=w2n key).
{ unfold slot_address;change(w2n(n2w 1:word 64))with 1;rewrite Yzo by(pose proof(w2n_lt ns);unfold cap in *;lia);unfold cap in *;lia. }
destruct(YfTf en fin tab(n2w 1)24 ks ns ord(n2w 0)cap(Word(n2w 1))key ret
Me T K V ltac:(discriminate)E H ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)L Out Fit(or_introl Sep)Body)as(View & Lane).
destruct(YaGW en fin tab(n2w 1)20 24 ks ns ord(n2w 0)cap(Word(n2w 1))ret
Me T V E H ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)L Body)as(G & _).
exists ks,ns;split;[change(Y9a(Yl t)tab ks(n2w 24)ns(n2w 1)key);rewrite Exit;exact View|].
split;[change(memory(Yl t)(YbJ ns(n2w 1)(n2w 8))=Word(n2w 1));rewrite Exit;exact Lane|].
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-En;exact G|].
intros a Bound;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-En.
apply(Ya3V en fin tab(n2w 1)20 24 ks ns ord(n2w 0)cap(Word(n2w 1))ret Me T V E H
ltac:(change(1<=cap);unfold cap;lia)ltac:(change(0<cap);unfold cap;lia)L Body);unfold Y1C;lia.
Qed.
End QbNY.

Module QaV0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo /\len=Yc5 bo arr.
Import QYv QbNY Qco Qc1 QaT QdR QaO QbI Qht QaI Qbl Qiu QcG QcI Qct.
Definition Y6B {F}(s:state 64 F)(tx h:word 64):=
exists fence:word 64,w2n tx+72<=w2n h /\ forall off,List.In off[8;16] ->
exists tab stop,Yaj s tx off tab /\w2n tx+72<=w2n tab /\
w2n tab+88<=w2n stop /\w2n stop<=w2n h /\(if off=?8 then w2n stop<=w2n fence else w2n fence<=w2n tab) /\YyJ s stop tab 20 24 YzC.
Lemma Ycax {F}(s t:state 64 F)tx h:
memaddrs t=memaddrs s ->(forall a,w2n tx<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
Y6B s tx h ->Y6B t tx h.
Proof.
intros D Keep(fence & Top & Rows);exists fence;split;[exact Top|intros off Member].
destruct(Rows off Member)as(tab & stop & [Dom Slot] & Low & Cap & End & Ordered & Empty).
assert(O:off<=16)by(destruct Member as[<-|[<-|[]]];lia).
exists tab,stop;split;[split;[rewrite D;exact Dom|unfold Yj;rewrite Keep;[exact Slot|rewrite Yq by(pose proof(w2n_lt h);lia);lia|rewrite Yq by(pose proof(w2n_lt h);lia);lia]]|].
split;[exact Low|split;[exact Cap|split;[exact End|split;[exact Ordered|]]]].
apply(YMd s t stop stop tab 20 24 YzC Empty(N.le_refl _)D).
intros j J;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem YjdU {F}(start pre m:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
exists tx h,FLOOKUP(globals m)(strlit "ts")=Some(ValWord tx) /\Yo m h /\Y6B m tx h.
Proof.
intros M B At Run;destruct(Ycxn start pre m M B At Run)as(tx & h & Ts & Hp & Al & Span & Rows).
destruct Rows as(r & e & LowR & (Sr & REnd & R) & EndR & o & f & LowO & (So & OEnd & O) & EndO & _).
assert(Lo:w2n tx+72<=w2n(Yaa tx(n2w 72)))by(apply(proj1(Yex9 tx 72 ltac:(change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;lia)))).
exists tx,h;split;[exact Ts|split;[exact Hp|exists e;split;[lia|]]].
intros off[<-|[<-|[]]].
- exists r,e;exact(conj Sr(conj(N.le_trans _ _ _ Lo LowR)(conj REnd(conj EndR(conj(N.le_refl _)R))))).
- exists o,f;assert(L:w2n tx+72<=w2n o)by lia;exact(conj So(conj L(conj OEnd(conj EndO(conj LowO O))))).
Qed.
Theorem Yk6q {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:
reached QG.entry_call start Qc1.fresh_tx_call pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
caller_path mark YB1 alloc(YdF false)m ->lower<=clock m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
exists h key,Yo m h /\Yo alloc key /\w2n h<=w2n key /\Y6B alloc tx h.
Proof.
intros FreshSite Fresh M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(YjdU start pre m M B FreshSite Fresh)as(tx0 & h & G0 & Hp & Rows).
pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & G & _);rewrite G0 in G;injection G as <-.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx0 log buf c dir floor
M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_ & _ & Keep).
pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof Group as(hm & _ & _ & Hm & _ & Limit & _);unfold Yo in Hm;rewrite Hp in Hm;injection Hm as <-.
destruct(Yo8(mark_bind "sender" "alloc")_ m alloc YB1(w2n h)
(proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)
ltac:(exists h;split;[exact Hp|lia])R eq_refl)as(key & Hk & Low & _).
exists h,key;split;[exact Hp|split;[exact Hk|split;[exact Low|]]].
apply(Ycax m alloc tx0 h(YbN _ _ _ _ R));[intros a Lo Hi;apply(Keep h a Hp);lia|exact Rows].
Qed.
Import Q5p Q5Q QD2 Q7h.
Theorem YbTs input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start(YdF false)m ->lower<=clock p ->
caller_path(Yfy "price")YfP p(YdF false)m ->
mapped first ->Ypp start first bo arr ->Yk8 bo arr pl rows n bs cells m ->
w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n YF<=w2n bs ->w2n bs+80<=w2n bo ->
Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,YaV m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YGb m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
exists key h,Ya p(strlit "sender")key /\aligned 3 key /\w2n key+20<=dimword 64 /\
w2n h<=w2n key /\FLOOKUP(globals p)(strlit "ts")=Some(ValWord tx) /\Y6B p tx h.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc & key & Head & Hp & Sender & Transfer).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(Yk6q start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor Site Fresh
M(Yad _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap)as(h & k0 & H & Hk & Lh & Rows).
unfold Yo in Hk;rewrite Hp in Hk;injection Hk as <-.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M(Yad _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap)as(G & C & _).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((hh & sk & hdr & tab & _ & _ & _ & Ord & _) & _);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia)G C)as(Fit & [KeyFit _] & L & Sc & Words).
destruct G as(hp & os & fs & Top & Al & Limit & BsFit & _);unfold Yo in Top;rewrite Hp in Top;injection Top as <-.
pose proof L as((_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _) & _).
exists key,h;split;[exact Sender|split;[exact Al|split;[exact KeyFit|split;[exact Lh|split;[exact Ts|]]]]].
apply(Ycax alloc p tx h);[|intros a Lo Hi;apply Words;lia|exact Rows].
rewrite(YbN _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
symmetry;exact(YbN _ _ _ _(cut_path_reaches _ _ _ _ _ Head)).
Qed.
End QaV0.

Module Q9O.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Local Abbreviation check := (Yh guestFn_check_transaction).
Local Abbreviation acct := (Yh guestFn_get_account).
Definition checked_account_tail := match Y7J with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example YaSU:Y7J=
DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof. reflexivity. Qed.
Local Example Yae1:
prefix_target(Yfy "acct")[strlit "sender"]check=Some Y7J /\
arithmetic_prefix(Yfy "acct")check=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YjUr input ctxt s0 k s t lower key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ya s(strlit "sender")key ->
exists next last,reached check s checked_account_tail next /\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last /\
FLOOKUP(locals next)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\
forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),
w2n YF<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
Ycs bs pl rows n bo arr tx log buf regions next /\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor /\
forall b len a,regions b len ->YA b len a ->memory next a=memory s a.
Proof.
intros D start U P At Run Cut Sender.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct Yae1 as(Prefix & Pure).
destruct(YgP _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)
as(seen & done_ & Path & Seen & Slots & Sub).
destruct(Yjy _ _ _ _ _ Path _ _ Sub)as(t' & Run' & Fm);rewrite Run in Run';injection Run' as <-.
pose proof(Y4V _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YbyR input ctxt s0 k seen D Rs)as(bs' & nib & B & Nib & Nlo).
rewrite YaSU in Sub,Seen.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs & pc & ls & rt & value & mid & last & Args & Look & Enter & Get & Next & Rest & Exit & _).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(value' & -> & Name & ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as <-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in * end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(YaN _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[change(FLOOKUP(locals seen)(strlit "sender")=FLOOKUP(locals s)(strlit "sender"));exact(Slots _(or_introl eq_refl))|].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx KeyFit High Q Layout Scan.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbg.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len I;specialize(High b len I);lia)Low Tx KeyFit U P Ls Ce Q Name Get ltac:(cbn in Time;lia))
as(Lm & Cm & Keep).
split;[exact Lm|split;[exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)|]].
intros b len a I A;change(memory mid a=memory s a).
rewrite(Keep b len a I A);change(memory seen a=memory s a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
Qed.
End Q9O.

Module Qb2O.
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
Import QzE Qa5h Qlm.
Import QbfG QbfH QaZL QbhG Qli QbT Qfp Qlx.
Import Qa5i QaL QAR Q4V Qki.
Import Qab QAz.
Import QaY QnH QcJ QbtE.
Import Qbzc Qbze Qbzd QBP.
Import Qa0 Q3z Qee Qff Q55.
Import QbCP Qayh Qbrj Ql6 Qakt Qag.
Import Qlt QbNT QbSz QbY.
Import QbXo QSK QSJ.
Import QbXp QMr.
Import Qb9r QnW.
Import Qbdg.
Import Qb9u QaC QSh.
Import Qan.

Import QcE6 Qb2N.
Import QaI Qea QboL Qcp4 Q7m.
Import QcXz QoD.
Import QchL.
Import QbWh.
Import QaFB.
Theorem YjDc {F}(s:state 64 F)tx readtab overlay key rk rs rn ri ok os on_ oi protect:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 8 readtab ->Yaj s tx 16 overlay ->
Y9a s readtab rk rs rn ri key ->memory s(YbJ rn ri(n2w 8))=Word(n2w 1) ->
Y9a s overlay ok os on_ oi key ->YaRF s key protect.
Proof.
intros Ts Read Overlay Vr Mark Vo.
destruct(YdXy s overlay ok os on_ oi key(fun _ _=>True)Vo Logic.I)
as(oks & ost & onodes & oroot & ol & ot & Over).
set(accept:=fun(n i:word 64)=>let lane:=YbJ n i(n2w 8)in
memory s lane=Word(n2w 1) \/ ~protect lane /\lane<>(tx+n2w 16)%w /\~YdWg overlay oks ost onodes key ol lane).
destruct(YdXy s readtab rk rs rn ri key accept Vr(or_introl Mark))
as(ks & st & nodes & root & live & tag & R).
exists tx,readtab,overlay,ks,st,nodes,root,live,tag,oks,ost,onodes,oroot,ol,ot.
exact(conj Ts(conj Read(conj Overlay(conj R Over)))).
Qed.

Import QdV Qac.
Theorem YkG8 {F}(s t:state 64 F)tx tab ks ns key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 8 tab ->
Y9a s tab ks(n2w 24)ns(n2w 1)key ->
memory s(YbJ ns(n2w 1)(n2w 8))=Word(n2w 1) ->
Ya s(strlit "addr")key ->evaluate(YdR 8 "addr",s)=(None,t) ->
globals t=globals s /\ forall a,memory t a=memory s a.
Proof.
intros M Ts Slot View Lane Addr Run.
destruct(YkP s t 8 "addr" tx tab key(proj1 M)Ts Slot Addr Run)
as(en & fin & ret & T & K & V & En & SetRun & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite En;exact M).
assert(R:Y9a en tab ks(n2w 24)ns(n2w 1)key)
by(change(Y9a(Yl en)tab ks(n2w 24)ns(n2w 1)key);rewrite En;exact View).
assert(Stored:memory en(YbJ ns(n2w 1)(n2w 8))=Word(n2w 1))
by(change(memory(Yl en)(YbJ ns(n2w 1)(n2w 8))=Word(n2w 1));rewrite En;exact Lane).
destruct(YkKS en fin tab key(Word(n2w 1))ret Me T K V
(YdXy en tab ks(n2w 24)ns(n2w 1)key _ R Stored)SetRun)as(G & W).
split;[change(globals(Yl t)=globals(Yl s));rewrite Exit,<-En;exact G|].
intros a;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-En;exact(W a).
Qed.
End Qb2O.

Module Qawo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import QaV0 QbNY Qb2N Q7m QaFB QdV QaXP Q9O QoD Q7U Qea Qbl.
Import Qco QbI QaO.
Definition YB2 {F}(s:state 64 F)tx key:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
exists tab overlay stop ks ns,Yaj s tx 8 tab /\Yaj s tx 16 overlay /\
Y9a s tab ks(n2w 24)ns(n2w 1)key /\
memory s(YbJ ns(n2w 1)(n2w 8))=Word(n2w 1) /\
w2n overlay+88<=w2n stop /\w2n stop<=w2n key /\YyJ s stop overlay 20 24 YzC.
Theorem YiMY {F}(s t:state 64 F)tx key h:
mapped s ->Ya s(strlit "addr")key ->aligned 3 key ->w2n key+20<=dimword 64 ->w2n h<=w2n key ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Y6B s tx h ->
evaluate(YdWf,s)=(None,t) ->YB2 t tx key.
Proof.
intros M Addr Al Fit Low Ts(boundary & Top & Tables)Run.
destruct(Tables 8(or_introl eq_refl))as(tab & endr & [Dr Sr] & Rlo & Rcap & Rend & MidR & R).
destruct(Tables 16(or_intror(or_introl eq_refl)))as(overlay & endo & [Do So] & Olo & Ocap & Oend & MidO & O).
change(w2n endr<=w2n boundary)in MidR;change(w2n boundary<=w2n overlay)in MidO.
destruct(YiNl s t tx tab endr key _ M Ts(conj Dr Sr)R ltac:(lia)Al Fit Addr Run)
as(ks & ns & View & Lane & G & Keep).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as D.
split;[rewrite G;exact Ts|exists tab,overlay,endo,ks,ns].
assert(Hdr:forall off,off<=64 ->Yj t tx off=Yj s tx off).
{ intros off Bound;unfold Yj;apply Keep;left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
split;[split;[rewrite D;exact Dr|rewrite Hdr by lia;exact Sr]|].
split;[split;[rewrite D;exact Do|rewrite Hdr by lia;exact So]|].
split;[exact View|split;[exact Lane|split;[exact Ocap|split;[lia|]]]].
apply(YMd s t endo endo overlay 20 24 YzC O(N.le_refl _)D).
intros j J;unfold Yj;apply Keep;right;rewrite Yq by(pose proof(w2n_lt endo);lia);lia.
Qed.
End Qawo.

Module QaF8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import QaV0 QbNY Qb2N Q7m QaFB QdV QaXP Q9O QoD Q7U Qea Qbl.
Import Qco QbI QaO.
Import Qb2O Qawo QBj Qip.
Definition Yg4i tx key tab ks ns overlay(a:word 64):=
a=(tx+n2w 8)%w \/a=(tx+n2w 16)%w \/Yca1 tab ks(n2w 24)ns(n2w 1)key a \/
a=YbJ ns(n2w 1)(n2w 8) \/exists j,j<=80 /\a=(overlay+n2w j)%w.
Lemma YaD5 {F}(s t:state 64 F)tx key:
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall tab ks ns overlay,Yaj s tx 8 tab ->Yaj s tx 16 overlay ->
Y9a s tab ks(n2w 24)ns(n2w 1)key ->
forall a,Yg4i tx key tab ks ns overlay a ->memory t a=memory s a) ->
YB2 s tx key ->YB2 t tx key.
Proof.
intros G D E Keep(Ts & tab & overlay & stop & ks & ns & R & O & View & Lane & End & Low & Empty).
specialize(Keep tab ks ns overlay R O View).
split;[rewrite G;exact Ts|exists tab,overlay,stop,ks,ns].
destruct R as[Dr Sr];destruct O as[Do So].
split;[split;[rewrite D;exact Dr|unfold Yj;rewrite Keep by(left;reflexivity);exact Sr]|].
split;[split;[rewrite D;exact Do|unfold Yj;rewrite Keep by(right;left;reflexivity);exact So]|].
split;[apply(Yc9L s t _ _ _ _ _ _ D E);[intros a C;apply Keep;right;right;left;exact C|exact View]|].
split;[rewrite Keep by(right;right;right;left;reflexivity);exact Lane|split;[exact End|split;[exact Low|]]].
apply(YMd s t stop stop overlay 20 24 YzC Empty(N.le_refl _)D).
intros j J;unfold Yj;apply Keep;right;right;right;right;exists j;auto.
Qed.
Lemma Yg4j {F}(s t:state 64 F)tx key:
mapped s ->Ya s(strlit "addr")key ->YB2 s tx key ->
evaluate(YdR 8 "addr",s)=(None,t) ->YB2 t tx key.
Proof.
intros M A S Run;pose proof S as(Ts & tab & overlay & stop & ks & ns & R & _ & V & Lane & _).
destruct(YkG8 s t tx tab ks ns key M Ts R V Lane A Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
apply(YaD5 s t tx key ltac:(rewrite G;reflexivity)D E);[intros;apply W|exact S].
Qed.
End QaF8.

Module QaIm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.

Import QD2 QaF8 Qawo Q7m Qea QmB QboL Q2w.
Import lemmas.
Import QaI Qat Qea QZ Qc9 Ql2 Qh6 Qjo QaL QkU Qds QgP.
Lemma Ye0C {F}(s:state 64 F)h item ks ns key x:
Yay s h item ->Yas item=20 ->table_stride item=24 ->
Y9a s(Yv item)ks(n2w 24)ns(n2w 1)key ->
Yca1(Yv item)ks(n2w 24)ns(n2w 1)key x \/x=YbJ ns(n2w 1)(n2w 8) ->
YCM item x \/Yct key 20 x.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape)Size Str V Cell.
set(a:=table_arrays_at item)in *;set(cap:=YcT a)in *.
assert(Ix:1<=cap)by(unfold cap,YcT;lia).
assert(L:exists pos,YdP s(Yv item)(array_keys a)(array_nodes a)(array_order a)pos 20 24 cap).
{ rewrite Size,Str in Shape;destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(pos & (Lo & Room & Lim) & KL & KN & _ & _ & _ & _ & [_ K] & [_ N] & _).
destruct V as(_ & _ & [_ K'] & [_ N'] & _);rewrite K in K';injection K' as <-;rewrite N in N';injection N' as <-.
assert(Node:forall j,j<=24 ->YCM item(YbJ(array_nodes a)(n2w 1)(n2w j))).
{ intros j J;exists(array_nodes a),((cap+1)*32);split;[right;right;left;auto|].
assert(W:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
unfold YA;rewrite(YqO(array_nodes a) (n2w 1) (n2w j)cap ltac:(pose proof(w2n_lt(array_order a));lia)ltac:(exact Ix)ltac:(rewrite W;lia)),W.
change(w2n(n2w 1:word 64))with 1;lia. }
destruct Cell as[[(off & Off & ->)|[->|(j & J & [->| ->])]]| ->].
- left;exists(Yv item),88;split;[left;auto|].
assert(O:off<=56)by(destruct Off as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
unfold YA;rewrite Yq by(pose proof(w2n_lt(array_nodes a));lia);lia.
- left;apply Node;lia.
- left;exists(array_keys a),((cap+1)*24);split;[right;left;split;[reflexivity|rewrite Str;reflexivity]|].
destruct(YbOW(array_keys a)(n2w 1)20 24 3 cap Ak eq_refl ltac:(lia)Ix
ltac:(pose proof(w2n_lt(array_nodes a));lia))as(_ & Words).
apply Words;exists j;split;[exact J|unfold YaZ1;rewrite(proj1 WORD_ADD_0);reflexivity].
- right;exists j;auto.
- left;apply Node;lia.
Qed.
Section Peers.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Definition Ybl4(s:state 64 F)x:=forall hp old fresh,
Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp regular(old++fresh) ->
exists b len,((b=tx /\len=72) \/extra b len \/exists q,List.In q fresh /\Yas q=20 /\YV q b len) /\YA b len x.
Theorem Yk6w(s t:state 64 F)tab key value ret:
Ycs bs pl rows count bo arr tx log buf extra s ->
Yj s bs(record_offset YaC)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall x,Ybl4 s x ->memory t x=memory s x.
Proof.
intros((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Slot M T K V(Fit & Covered)Run x Peer.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YdC s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
destruct(Peer hp old fresh H Block Tx Group)as(b & len & Own & Word).
destruct(Ybg s bs _ old YaC Block ltac:(apply in_or_app;right;left;reflexivity))
as(pre & item & post & -> & ([D Field] & Size & Str)).
rewrite Slot in Field;injection Field as Addr.
assert(Lst:(pre++item::post)++fresh=pre++item::(post++fresh))by(rewrite <-app_assoc;reflexivity).
rewrite Lst in Unique,Full.
destruct(Yapa s t hp combined pre item(post++fresh)key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c & n & E & C);exists c,n;split;[left;right;exact E|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite <-Addr;exact T)K V Run)as(_ & _ & _ & _ & _ & _ & Keep).
apply(Keep b len x);[|exact Word].
destruct Own as[R|[E|(q & Q & _ & Seg)]];[left;left;right;exact R|left;right;exact E|right;exists q;split;[|exact Seg]].
apply in_or_app;right;apply in_or_app;right;exact Q.
Qed.
Lemma YbkN(s:state 64 F)key tab ks ns overlay:
w2n tx+72<dimword 64 ->query_owned extra key ->
Yaj s tx 8 tab ->Yaj s tx 16 overlay ->
Y9a s tab ks(n2w 24)ns(n2w 1)key ->
forall x,Yg4i tx key tab ks ns overlay x ->Ybl4 s x.
Proof.
intros Fit[_ Query] [_ Read] [_ Over]View x Cell hp old fresh H Block Tx Group.
assert(Record:forall j,j<=64 ->exists b len,
((b=tx /\len=72) \/extra b len \/exists q,In q fresh /\Yas q=20 /\YV q b len) /\
YA b len(tx+n2w j)%w).
{ intros j J;exists tx,72;split;[left;auto|].
unfold YA;rewrite Yq by lia;lia. }
destruct Cell as[->|[->|[C|[C|C]]]];[apply Record;lia|apply Record;lia| | |].
1,2: destruct(Ybg s tx _ fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))
as(pre & item & post & Eq & ([_ Slot] & Bytes & Stride));
change(Yj s tx 8=Word(Yv item))in Slot;rewrite Read in Slot;injection Slot as EqTab;
assert(I:In item fresh)by(rewrite Eq;apply in_elt);
destruct(proj1 Group item(in_or_app _ _ _(or_intror I)))as(Ready & _);
rewrite EqTab in View;try rewrite EqTab in C;
destruct(Ye0C s hp item ks ns key x Ready Bytes Stride View ltac:(first[left;exact C|right;exact C]))
as[(b & len & Seg & W)|Q];
[exists b,len;split;[right;right;exists item;repeat split;assumption|exact W]|
destruct(Query x Q)as(b & len & E & W);exists b,len;split;[right;left;exact E|exact W]].
destruct C as(j & J & ->).
destruct(Ybg s tx _ fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))
as(pre & item & post & Eq & ([_ Slot] & Bytes & Stride)).
change(Yj s tx 16=Word(Yv item))in Slot;rewrite Over in Slot;injection Slot as ->.
assert(I:In item fresh)by(rewrite Eq;apply in_elt).
assert(Seg:YV item(Yv item)88)by(left;auto).
destruct(proj1 Group item(in_or_app _ _ _(or_intror I)))as(Ready & _).
destruct(Yc1 s hp item _ _ Ready Seg)as(_ & Bound).
exists(Yv item),88;split;[right;right;exists item;repeat split;assumption|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yk6o(s t:state 64 F)key ret:
Ycs bs pl rows count bo arr tx log buf extra s ->mapped s ->
Ya s(strlit "addr")key ->query_owned extra key ->YB2 s tx key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YB2 t tx key.
Proof.
intros L M A Q S Run.
pose proof L as((hp & old & fresh & Ptr & Al & Limit & BsFit & TxFit & Bs & Ts & Block & _) & _).
destruct(Ybg s bs _ old YaC Block ltac:(apply in_or_app;right;left;reflexivity))
as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(en & fin & v & addr & Entry & Exit & Bind & T & K & V & Body).
unfold Ya in A,Bind;rewrite A in Bind;injection Bind as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Le:Ycs bs pl rows count bo arr tx log buf extra en)
by(change(Ycs bs pl rows count bo arr tx log buf extra(Yl en));rewrite Entry;exact L).
assert(Fe:Yj en bs 72=Word(Yv item))
by(change(Yj(Yl en)bs 72=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
refine(YaD5 s t tx key _ D E _ S).
- change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals(Yl s))(strlit "ts")).
rewrite Exit,<-Entry;apply(proj1(Yoy en fin hp v Me Pe Al Limit Body));right;left;reflexivity.
- intros tab ks ns overlay R O View x Cell.
change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
apply(Yk6w en fin(Yv item)key(n2w 1)v Le Fe Me T K V Q Body).
change(Ybl4(Yl en)x);rewrite Entry.
apply(YbkN(Yl s)key tab ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell).
Qed.
End Peers.
End QaIm.

Module QaAj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QiI QdJ QasK QgC QbM QhA QrB.

Import QPk QgA QlC Qa4.

Import QHU Qf8 Q78 Qm8 Qtn QaHW QWI QKr Qbc Qui QDw.
Import panLang.
Import QT QdV QlY QbT.
Local Abbreviation body:=(Yh guestFn_get_code).

Import Q1u QSd QaJc QcD.
Import QaIm QaF8 Qawo Qfv Ql2 Qcb QoG QdR QaT.
Import Qb2O QaFB Q7m QbNY Qco QkX Qtq Qc9 Qds QkU QbSw Qjo Qea Qat QgP QboL Q2w.
Definition YjDa {F}(s:state 64 F)tx key:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
exists tab ks ns,Yaj s tx 8 tab /\Y9a s tab ks(n2w 24)ns(n2w 1)key /\
memory s(YbJ ns(n2w 1)(n2w 8))=Word(n2w 1).
Definition Y2f {F}(s:state 64 F)tx key:=
YjDa s tx key /\exists tab ks ns,Yaj s tx 16 tab /\Y9a s tab ks(n2w 24)ns(n2w 1)key.
Lemma YdNd {F}(s:state 64 F)tx key protect:
Y2f s tx key ->YaRF s key protect.
Proof.
intros((Ts & r & ks & ns & Sr & V & Lane) & o & ok & onode & So & O).
exact(YjDc s tx r o key ks(n2w 24)ns(n2w 1)ok(n2w 24)onode(n2w 1)protect Ts Sr So V Lane O).
Qed.
Section Overlay.

Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation row := (Build_record_table 16 20 24 32).
Lemma Ygxv(s t:state 64 F)tab key value ret:
Ycs bs pl rows count bo arr tx log buf extra s ->
Yj s tx 16=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall readtab ks ns,Yaj s tx 8 readtab ->Y9a s readtab ks(n2w 24)ns(n2w 1)key ->
(forall x,Yca1 readtab ks(n2w 24)ns(n2w 1)key x \/x=YbJ ns(n2w 1)(n2w 8) ->
memory t x=memory s x) /\(forall off,off<=64 ->Yj t tx off=Yj s tx off).
Proof.
intros L;pose proof(proj1 L)as Active;destruct L as((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart).
intros Slot M T K V(Fit & Covered)Run readtab ks ns Read View.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YdC s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
set(readrow:=Build_record_table 8 20 24 32).
destruct(Ybg s tx _ fresh readrow Tx(or_introl eq_refl))as(xs & q & ys & ReadList & ([_ ReadSlot] & Bytes & Stride)).
change(Yj s tx 8=Word(Yv q))in ReadSlot;rewrite(proj2 Read)in ReadSlot;injection ReadSlot as EqRead.
assert(Iq:In q fresh)by(rewrite ReadList;apply in_elt).
destruct(proj1 Group q(in_or_app _ _ _(or_intror Iq)))as(Ready & _).
assert(Diff:readtab<>tab).
{ apply(Ydgy s bs pl rows count bo arr tx log builder 0%nat 1%nat readrow row readtab tab
Active eq_refl eq_refl ltac:(discriminate) (proj2 Read)Slot). }
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fresh row Tx Member)
as(pre & item & post & Eq & ([_ Field] & Size & Str)).
change(Yj s tx 16=Word(Yv item))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Eq,app_assoc in Unique,Full.
destruct(Yapa s t hp combined(old++pre)item post key value ret Full Unique Range
ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c & n & E & C);exists c,n;split;[left;right;exact E|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite <-Addr;exact T)K V Run)as(_ & _ & _ & _ & _ & _ & Keep).
split.
- intros x Cell;rewrite EqRead in View;try rewrite EqRead in Cell.
destruct(Ye0C s hp q ks ns key x Ready Bytes Stride View Cell)as[(b & len & Seg & W)|Q].
+ apply(Keep b len x);[right;exists q;split;[|exact Seg]|exact W].
rewrite Eq in Iq;apply in_app_or in Iq as[Aq|[Same|Bq]].
* apply in_or_app;left;apply in_or_app;right;exact Aq.
* subst q;congruence.
* apply in_or_app;right;exact Bq.
+ destruct(Covered x Q)as(b & len & E & W);apply(Keep b len x);[left;right;exact E|exact W].
- intros j J;unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YiM9(s t:state 64 F)tab key value ret:
Ycs bs pl rows count bo arr tx log buf extra s ->
YB2 s tx key ->aligned 3 key ->Yj s tx 16=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Y2f t tx key.
Proof.
intros Group(Ts & readtab & overlay & top & rk & rn & Read & Over & View & Lane & EndO & Low & O)
KeyAlign Slot M T K V Q Run.
destruct Over as[OD OS];rewrite Slot in OS;injection OS as <-.
destruct(O)as(ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _).
set(cap:=2*half)in *;pose proof(proj1 Q)as Fit.
pose proof Layout as((Lo & NR & Lim) & Base & KN & _).
assert(Out:forall j,j<20 ->Y1C tab ord cap(byte_align(byte_offset key j))).
{ intros j J;right;unfold byte_align;rewrite w2n_align,Yzo by lia.
apply aligned_w2n in KeyAlign;change(w2n key mod 8=0)in KeyAlign;change(w2n ord+(cap+1)*8<=(w2n key+j)/8*8);lia. }
assert(Sep:w2n(slot_address ks(n2w 1)24)+20<=w2n key).
{ unfold slot_address;change(w2n(n2w 1:word 64))with 1;rewrite Yzo by(pose proof(w2n_lt ns);unfold cap in *;lia);unfold cap in *;lia. }
destruct(YfTf s t tab(n2w 1)24 ks ns ord(n2w 0)cap(Word value)key ret
M T K V ltac:(discriminate)Empty Head ltac:(change(1<=cap);unfold cap;lia)
ltac:(change(0<cap);unfold cap;lia)Layout Out Fit(or_introl Sep)Run)as(Ov & Value).
destruct(Ygxv s t tab key value ret Group Slot M T K V Q Run readtab rk rn Read View)as(Keep & Header).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & E & _).
pose proof Group as((hp & old & fresh & Ptr & A & Limit & _) & _).
destruct(Yoy s t hp ret M Ptr A Limit Run)as(Globals & _).
split.
- split;[rewrite Globals by(right;left;reflexivity);exact Ts|exists readtab,rk,rn].
split;[split;[rewrite D;exact(proj1 Read)|rewrite Header by lia;exact(proj2 Read)]|].
split;[apply(Yc9L s t _ _ _ _ _ _ D E);[intros;apply Keep;left;assumption|exact View]|].
rewrite Keep by(right;reflexivity);exact Lane.
- exists tab,ks,ns;split;[split;[rewrite D;exact OD|rewrite Header by lia;exact Slot]|exact Ov].
Qed.
End Overlay.
End QaAj.

Module QchM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QiI QdJ QasK QgC QbM QhA QrB.

Import QPk QgA QlC Qa4.

Import QHU Qf8 Q78 Qm8 Qtn QaHW QWI QKr Qbc Qui QDw.
Import panLang.
Import QT QdV QlY QbT.
Local Abbreviation body:=(Yh guestFn_get_code).

Import Q1u QSd QaJc QcD.
Import QaIm QaF8 Qawo Qfv Ql2 Qcb QoG QdR QaT.
Import Qb2O QaFB Q7m QbNY Qco QkX Qtq Qc9 Qds QkU QbSw Qjo Qea Qat QgP QboL Q2w.
Import QaAj QbWh QmB.
Import QQL QaD.
Section Carry.
Context {F:Type}(bs pl rows count bo arr tx log buf key:word 64).
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation solo := (Ymy(fun _ _=>False)key).
Local Abbreviation peer := (Ybl4 bs pl rows count bo arr tx log buf solo(F:=F)).
Lemma Yk65(s:state 64 F)j:
w2n tx+72<dimword 64 ->j<=64 ->peer s(tx+n2w j)%w.
Proof.
intros Fit J hp old fresh Ptr Bl Tr Gr;exists tx,72;split;[left;auto|].
unfold YA;rewrite Yq by lia;lia.
Qed.
Lemma Yk68(s:state 64 F)off tab ks ns x:
In(Build_record_table off 20 24 32)tx_rows ->
Yaj s tx off tab ->Y9a s tab ks(n2w 24)ns(n2w 1)key ->
query_owned solo key ->
Yca1 tab ks(n2w 24)ns(n2w 1)key x \/x=YbJ ns(n2w 1)(n2w 8) ->peer s x.
Proof.
intros Member[_ Slot]View[_ Query]C hp old fresh Ptr Bl Tr Gr.
destruct(Ybg s tx _ fresh _ Tr Member)as(xs & q & ys & Eq & ([_ Field] & Bytes & Stride)).
change(Yj s tx off=Word(Yv q))in Field;rewrite Slot in Field;injection Field as Addr.
assert(I:In q fresh)by(rewrite Eq;apply in_elt).
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready & _).
rewrite Addr in View,C.
destruct(Ye0C s hp q ks ns key x Ready Bytes Stride View C)as[(b & len & Seg & W)|Q].
- exists b,len;split;[right;right;exists q;auto|exact W].
- destruct(Query x Q)as(b & len & E & W);exists b,len;split;[right;left;exact E|exact W].
Qed.
Lemma Yc8V(s t:state 64 F):
w2n tx+72<dimword 64 ->query_owned solo key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,peer s x ->memory t x=memory s x) ->Y2f s tx key ->Y2f t tx key.
Proof.
intros Fit Q G D E Keep((Ts & r & rk & rn & [Dr Sr] & Vr & Lane) & o & ok & onode & [Do So] & Vo).
assert(Frame:forall j tab ks ns,In(Build_record_table j 20 24 32)tx_rows ->j<=64 ->Yaj s tx j tab ->
Y9a s tab ks(n2w 24)ns(n2w 1)key ->Yaj t tx j tab /\
Y9a t tab ks(n2w 24)ns(n2w 1)key /\
memory t(YbJ ns(n2w 1)(n2w 8))=memory s(YbJ ns(n2w 1)(n2w 8))).
{ intros j tab ks ns Member J Slot View.
pose proof(Yk68 s j tab ks ns)as Geo.
split;[split;[rewrite D;exact(proj1 Slot)|unfold Yj;rewrite Keep by(apply Yk65;assumption);exact(proj2 Slot)]|].
split;[apply(Yc9L s t _ _ _ _ _ _ D E);[intros x C;apply Keep;apply(Geo x Member Slot View Q(or_introl C))|exact View]|].
apply Keep;apply(Geo _ Member Slot View Q(or_intror eq_refl)). }
destruct(Frame 8 r rk rn(or_introl eq_refl)ltac:(lia) (conj Dr Sr)Vr)as(Sr' & Vr' & L).
destruct(Frame 16 o ok onode(or_intror(or_introl eq_refl))ltac:(lia) (conj Do So)Vo)as(So' & Vo' & _).
split;[split;[rewrite G;exact Ts|exists r,rk,rn;split;[exact Sr'|split;[exact Vr'|congruence]]]|exists o,ok,onode;auto].
Qed.
Theorem Yk6Y(s:state 64 F)(extra:word 64->N->Prop)hp:
Ycs bs pl rows count bo arr tx log buf extra s ->Yo s hp ->extra key 24 ->
w2n log+YH<=w2n tx ->w2n tx<=w2n key ->
forall x,peer s x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+YH).
Proof.
intros((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Hp Own Before After x Geo.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End).
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready & Sep).
destruct(Yc1 s hp q b len Ready Seg)as(_ & Bound).
assert(Away:YS log YH b len).
{ apply Sep;[left;unfold Ybp;right;right;right;left;right;auto|exact Seg]. }
unfold YS in Away;lia.
Qed.
End Carry.
End QchM.

Module QbJy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QiI QdJ QasK QgC QbM QhA QrB.

Import QPk QgA QlC Qa4.

Import QHU Qf8 Q78 Qm8 Qtn QaHW QWI QKr Qbc Qui QDw.
Import panLang.
Import QT QdV QlY QbT.
Local Abbreviation body:=(Yh guestFn_get_code).

Import Q1u QSd QaJc QcD.
Import QaIm QaF8 Qawo Qfv Ql2 Qcb QoG QdR QaT.
Import Qb2O QaFB Q7m QbNY Qco QkX Qtq Qc9 Qds QkU QbSw Qjo Qea Qat QgP QboL Q2w.
Import QaAj QbWh QmB.
Import QQL QaD.
Import QchM.
Definition YaRE {F}(live:bool)(s:state 64 F)tx key:=
if live then Y2f s tx key else YB2 s tx key.
Lemma Ye6f {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra hp key live:
Ycs bs pl rows count bo arr tx log buf extra s ->Yo s hp ->extra key 24 ->aligned 3 key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->YaRE live s tx key ->YaRE live t tx key.
Proof.
intros((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Hp Own Al G D E Keep Phase.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
set(solo:=Ymy(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply YaFl;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,Ybl4 bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply Keep.
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(Yc1 s hp q b len(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))Seg);lia. }
destruct live.
- exact(Yc8V bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia)Q G D E Cells Phase).
- refine(YaD5 s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(YbkN bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Q R O Vw x X).
Qed.
End QbJy.

Module QchN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import QiI QdJ QasK QgC QbM QhA QrB.

Import QPk QgA QlC Qa4.

Import QHU Qf8 Q78 Qm8 Qtn QaHW QWI QKr Qbc Qui QDw.
Import panLang.
Import QT QdV QlY QbT.
Local Abbreviation body:=(Yh guestFn_get_code).

Import Q1u QSd QaJc QcD.
Import QaIm QaF8 Qawo Qfv Ql2 Qcb QoG QdR QaT.
Import Qb2O QaFB Q7m QbNY Qco QkX Qtq Qc9 Qds QkU QbSw Qjo Qea Qat QgP QboL Q2w.
Import QaAj QbWh QmB.
Import QQL QaD.
Import QchM.
Import QbJy.
Lemma Yk6Z {F}(s t:state 64 F)bs pl rows count bo arr tx log buf extra key live:
Ycs bs pl rows count bo arr tx log buf extra s ->extra key 24 ->aligned 3 key ->w2n bs<=w2n key ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n h ->memory t x=memory s x) ->YaRE live s tx key ->YaRE live t tx key.
Proof.
intros((h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range) & Ext & Apart)
Own Al Above G D E Keep Phase.
rename h into hp;rename Ptr into Hp.
set(solo:=Ymy(fun _ _=>False)key).
assert(Q:query_owned solo key)by(apply YaFl;[exact Al|pose proof(Ext hp Hp key 24 Own);pose proof(w2n_lt hp);lia]).
assert(Cells:forall x,Ybl4 bs pl rows count bo arr tx log buf solo s x ->memory t x=memory s x).
{ intros x Geo;destruct(Geo hp old fresh Hp Bl Tr Gr)as(b & len & Owner & Lo & End);apply(Keep hp Hp).
2:{ destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(Yc1 s hp q b len(proj1(proj1 Gr q(in_or_app _ _ _(or_intror I))))Seg);lia. }
destruct Owner as[(-> & ->)|[[No|(-> & ->)]|(q & I & Bytes & Seg)]];try contradiction;[lia|pose proof(Ext hp Hp key 24 Own);lia|].
destruct(proj1 Gr q(in_or_app _ _ _(or_intror I)))as(Ready & Sep).
destruct(Yc1 s hp q b len Ready Seg)as(B & Top).
assert(Prefix:YS(n2w 88)(w2n bs+80-88)b len).
{ apply Sep;[left;unfold Ybp;right;right;right;right;right;auto|exact Seg]. }
unfold YS in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Ready as(Base & _);unfold sourceBase in Base;lia. }
destruct live.
- exact(Yc8V bs pl rows count bo arr tx log buf key s t ltac:(pose proof(w2n_lt hp);lia)Q G D E Cells Phase).
- refine(YaD5 s t tx key G D E _ Phase).
intros r ks ns o R O Vw x X;apply Cells.
exact(YbkN bs pl rows count bo arr tx log buf solo s key r ks ns o ltac:(pose proof(w2n_lt hp);lia)Q R O Vw x X).
Qed.
End QchN.

Module Qcsg.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import QaM Qci Qbe Qag Qbv Qyb Qd1 Qao Qbr Qbw QbU.
Import Qab Qam QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import QarF.
Import QOi Qkr.
Import QOq.
Import QaJb Qn0 Qbu Qa8 QqT QcR Qch Qfs QbbZ QbG QbD QAc Qax.
Local Abbreviation body:=(before_mark Yov(YdF false)).
Import QbXq QlL.
Import Q4E Q5O Qaw QbyY QOu Quu QEu Qcqw Qaa Qoa Q3K.
Import QaVa Qaik Qafg QX5 QahG QaGV Qabg QA9 QG Qb7 QwL QaV QL8 QnZ Qah QaQ Q3L Qbg Q5o Qadi QiK Qyb Qbv Qwk.
Local Abbreviation body_aa:=(before_mark YaPl(YdF false)).
Import QsU Qdq Qiw.
Definition Ykfo:=Eval vm_compute in fwd_iter 16[strlit "calculate_blob_gas_price"].
Definition YdNi f:=memb f Ykfo.
End Qcsg.

Module QaaN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Qcsg QsU QX5 QcM Qbk Qkb QaU Qrw Qba QqA Qah QbR Qaqn Qym.
Local Abbreviation body:=(Yrb).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].
Local Example keep_names:YapN YdNi names body=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_admission_price input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n bs<=floor ->Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall a,w2n bs<=w2n a ->memory t a=memory s a.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed & Good & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Bad Out)as(q & st & Mark & Visit & Tail).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Tail Site)as Full.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(Yb1f input ctxt s0 k st D Visit)as(owner & ws & B & W & Space).
pose proof Layout as(Group & _).
pose proof Group as(h & _ & _ & H & A & Limit & _ & _ & Bs & _).
rewrite(proj2(Yam _ _(proj1 Qrw.block_pointer_after_init)_ _ _ _ Cs
(proj2 Qrw.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as <-.
assert(Ws:FLOOKUP(globals s)Yg3=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _ workspace_table_checked Yec st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)
by(intros a Above;exact(YbUI start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold YapN in Ok;rewrite List.forallb_forall in Ok;
specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(Yao _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:Yo t h)by(unfold Yo;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Grp:YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(Yab5 s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))
Dom Byte(fun a L _=>High a L)). }
split;[exact(YYc s t bs pl rows n bo arr tx log buf extra h h Layout Grp H Ht(N.le_refl _)Dom Byte(fun a L _=>High a L))|].
split;[|exact High].
exact(scan_catalog_above_block s t bs pl rows n bo arr tx log buf cell dir floor h h Ms Group Scan Floor H Ht A ltac:(lia)
Dom Byte(fun a L _=>High a L)(fun nm I=>Names nm(or_intror I))).
Qed.
End QaaN.

Module Qabz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Local Definition allowed f := bool_decide(f=strlit "get_code") || bool_decide(f=strlit "calculate_blob_gas_price") || arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YM1 allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_admission_suffix_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->YA b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v) ->
(forall u v r,reached checked_account_tail s Yrb u ->
evaluate(Yrb,u)=(Some(panSem.Return r),v) ->Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros pair D start Out Site Floor Cell Buf Early End Own DataWatch CodeWatch PriceWatch Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr(L & C & W);split;[change(Ycs bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(DataWatch u v(f_equal(@memory _ _)Fr)W)]. }
assert(Calls:YlA checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeP _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as(L & Scan & W).
apply(Frame z(Yl z)eq_refl).
destruct Call as(vs & Args & Look & Tick);pose proof(YcV _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+ apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code_regions input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Cell Buf Early End Own L Scan Exec)as(Lz & Cz & Words);exact(conj Lz(conj Cz(CodeWatch en z val Inner Me L W Exec Words))).
+ apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yrb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz & Cz & Keep);exact(conj Lz(conj Cz(PriceWatch en z val Seen Exec L Keep W))).
- rewrite Cu in Look;pose proof(YbP 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz & Cz);exact(conj Lz(conj Cz(DataWatch en z(f_equal fst Data)W))). }
apply(Frame(Yl t)t eq_refl).
refine(Y0R _ s pair(proj1 Ms)YM1 allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I(Frame s(Yl s)eq_refl Initial)).
intros p Sp;apply YafX;exact(Yaoq checked_account_tail s pair p Sp).
Qed.
Theorem ordinary_admission_suffix_words input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
Ycs bs pl rows n bo arr tx log buf regions t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor /\
forall b len a,regions b len ->YA b len a ->w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->
memory t a=memory s a.
Proof.
intros D start Out Site Floor Cell Buf Early End Own Run L C.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YA b len a ->
w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->memory v a=memory s a).
apply(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End Own).
- intros u v Eq W b len a O A Lo Hi;rewrite Eq;exact(W b len a O A Lo Hi).
- intros u v r R Mu Lu W Exec Words b len a O A Lo Hi.
rewrite(Words b len a O A(or_intror Hi));exact(W b len a O A Lo Hi).
- intros u v r R Exec Lu Words W b len a O A Lo Hi.
rewrite(Words a Lo);exact(W b len a O A Lo Hi).
- exact Run.
- exact(conj L(conj C(fun _ _ _ _ _ _ _=>eq_refl))).
Qed.

Theorem ordinary_admission_suffix_calls(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v r,reached checked_account_tail s Yrb u ->
evaluate(Yrb,u)=(Some(panSem.Return r),v) ->Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Init.
refine(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End _ DataWatch _ PriceWatch Run Init).
- intro Low;left;split;[apply Qf8.active_key_region|exact Low].
- intros u v r R Mu L W Exec _;exact(CodeWatch u v r R Mu L W Exec).
Qed.

Theorem ordinary_admission_suffix_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycs bs pl rows n bo arr tx log buf regions u /\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor /\watch u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall u v,memory v=memory u ->watch u ->watch v) ->
(forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->
Ycs bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) ->
(forall u v,Ycs bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Initial.
exact(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key
D Out Site Floor Cell Buf Early End DataWatch CodeWatch(fun u v r _ _ L Keep W=>PriceWatch u v L Keep W)Run Initial).
Qed.
End Qabz.

Module Q9p.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR.
Local Abbreviation mark:=(Yfy "sender").
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Local Abbreviation check := (Yh guestFn_check_transaction).



Local Example check_decl:FLOOKUP Yi(strlit "check_transaction")=
Some([(strlit "tx",One);(strlit "sender",One)],(check,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma YboW {F}(s:state 64 F)vs pc ls rt:
code s=Yi ->extra.OPT_MMAP(eval s)Yay9=Some vs ->
lookup_code(code s)(strlit "check_transaction")vs=Some(pc,(ls,rt)) ->
FLOOKUP ls(strlit "sender")=FLOOKUP(locals s)(strlit "sender").
Proof.
intros Code;unfold Yay9;cbn[extra.OPT_MMAP eval loc].
destruct(FLOOKUP(locals s)(strlit "tx"))as[x|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "sender"))as[y|];[|discriminate].
intros[= <-]Look;unfold lookup_code in Look;rewrite Code,check_decl in Look.
destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate];reflexivity.
Qed.

Theorem YeSX input ctxt s0 k out p e lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YfP p ->
caller_path YeW Yeo e YfP p ->lower<=clock e ->
exists bound en z value,child_run YfP p Yr5 bound /\
caller_path YeW Yeo e Yr5 bound /\
reached Yaq out check en /\evaluate(check,en)=(Some(panSem.Return value),z) /\lower<=clock z /\
Yl en=Yl p /\Yl bound=Yl z /\
FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender") /\
FLOOKUP(locals bound)(strlit "sender")=FLOOKUP(locals p)(strlit "sender").
Proof.
intros D start Out Site Path Cut.
destruct(YQm YeW Yeo e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")Yay9 Yr5 eq_refl Path)as(pc & ls & rt & value & z & Call & Run & Edge & Tail).
assert(C:code p=Yi)by(exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs & Args & Look & Tick).
pose proof(Yai p _ _ _ _ _ _ _ _ C check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in *.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(YboW p vs check ls rt C Args Look)).
assert(Here:reached Yaq out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
eexists;exists en,z,value;exact(conj Edge(conj Tail(conj Here(conj Run(conj(N.le_trans _ _ _ Cut Time)(conj eq_refl(conj eq_refl(conj Slot eq_refl)))))))).
Qed.
End Q9p.

Module QcE7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import Qah QT QiO QhV Qba.
Local Abbreviation optional := (Yh guestFn_get_account_optional).
Import QHU QSd QaFf.
Theorem ordinary_optional_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr storage rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf tx storage s ->Yhf tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs bs pl rows n bo arr tx log buf extra(F:=HostMemory.HostMemory)).
set(Scan:=fun u=>withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell directory floor(F:=HostMemory.HostMemory)).
refine(proj2(proj2(owned_catalog_optional_observer extra(fun u=>Layout u /\Scan u /\Yhf tx storage u)
_ _ _ s t addr rv Ms(conj L(conj C Empty))Q Addr _ Run))).
- intros u v Frame(Lu & Cu & E);split;[change(Layout(Yl v));rewrite Frame;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(Yhf tx storage(Yl v));rewrite Frame;exact E.
- intros u v a Mu(Lu & Cu & E)Qu A Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a Mu Lu Cu A Qu Mark)as(Lv & Cv & _).
exact(conj Lv(conj Cv(Ygv5 bs pl rows n bo arr tx log buf storage extra u v a Mu Lu A Qu Mark E))).
- intros u v a r Mu(Lu & Cu & E)Qu A Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
u v a r Mu Lu Cu A Qu Mark)as(Lv & Cv & _).
exact(conj Lv(conj Cv(YgvQ bs pl rows n bo arr tx log buf storage extra u v a r Mu Lu A Qu Mark E))).
- intros u v r Here(Lu & Cu & E)Body Time.
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YbKV Here));exact Nib. }
pose proof(Yn _ _ _ _ _ _ At Here)as Full.
destruct(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D Full Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & _).
split;[exact Lv|split;[exact Cv|]].
pose proof Lu as((h & _ & _ & Hp & _ & High & _) & _).
apply(YaeA bs pl rows n bo arr tx log buf storage extra u v h Lu Hp Low Above E).
intros x Lo End;apply(YjH u v x r(YN _ _(proj1 M)_ _ Full));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v h nib x lower r D Full Hp High End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End QcE7.

Module QaV1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import extra.
Import panLang.
Import QHU QrB QoD Qe4 Qbo QBX Qau QT Qgh QaB QbR QbN.
Local Abbreviation account := (Yh guestFn_get_account).
Import Q7U QSd QcE7 QbD.
Theorem ordinary_account_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr storage rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf tx storage s ->Yhf tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite Yvf in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le & Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(ordinary_optional_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr storage v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time Low Above Empty)as Ez.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time)as(Lz & Cz & _).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
change(Yhf tx storage(Yl t));rewrite Result;change(Yhf tx storage mid).
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact Ez].
assert(E:reached QG.entry_call start YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
exact(YaeA bs pl rows n bo arr tx log buf storage extra b mid hp Lb Ptr Low Above Ez(fun a _ H=>Keep a H)).
Qed.
End QaV1.

Module QabJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QHU Q3a Q4Z Qtm QRv Q3o Qdq Qau Q3r Q3U QgJ Qbg QbT QT.
Import QaN QQL Qag.

Import Q3L Qoa Q5o Q4E QOe QaM QlL Qn0 Qaw QbM QrB Qat ProtectedGlobal Qa2 Qam QA9 QbH.
Import Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg QcR.
Import Q6r Q6s QLu QiK QpB QdT QnZ.
Import Q7w QYv Q5Q Q3b QSN Qci Q7h Qbu.
Import Q5p QVq Qe4 Q7U QMX QbL QjN QaW.
Import extra.
Import Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR.
Import Qabz Qadx QEz Qc2.
Import Q9p QsQ.
Local Abbreviation mark:=(Yfy "acct").
Definition second_account_site:=match first_before mark YeW Yr5 with Some q=>q|None=>Skip end.
Definition YoI:=match second_account_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example shape_checks:first_before mark YeW Yr5=Some second_account_site /\
arithmetic_prefix mark Yr5=true /\spine_slot mark(strlit "sender")Yr5=true /\
second_account_site=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]YoI.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import QaV1 QSd QcD.
Theorem Yg2Y input ctxt s0 k out p e lower key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out Yr5 p ->
caller_path YeW Yeo e Yr5 p ->lower<=clock e ->
Ya p(strlit "sender")key ->
exists bound,reached Yr5 p YoI bound /\
caller_path YeW Yeo e YoI bound /\
Ya bound(strlit "sender")key /\
forall bs pl rows n bo arr tx log buf c dir floor(regions:word 64->N->Prop),
w2n YF<=w2n bs ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->(forall b len,regions b len ->w2n bs<=w2n b) ->
query_owned regions key ->Ycs bs pl rows n bo arr tx log buf regions p ->
withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Ycs bs pl rows n bo arr tx log buf regions bound /\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor /\
(forall b len a,regions b len ->YA b len a ->memory bound a=memory p a) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->Yhf tx storage p ->Yhf tx storage bound.
Proof.
intros D start U P Out Site Path Cut Sender.
destruct shape_checks as(First & Pure & Slots & Shape).
destruct(Yzh mark YeW _ _ _ _ _ Path First)as(s & Head & Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y4V _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(YBr _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YQm YeW Yeo e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]YoI eq_refl Tail)as(pc & ls & rt & value & z & Call & Run & Edge & End).
set(en:=set_locals ls(dec_clock s))in *.
destruct Call as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yaq out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(arg & -> & Name & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as <-.
destruct(YDr input ctxt s0 k out _ en D Out Here)as(owner & nib & B & Nib & Nlo).
pose proof(YaH _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|intros bs pl rows n bo arr tx log buf c dir floor regions SB Fl Low Tx Key High Q Layout Scan].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbg.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls & Cs).
pose proof Ls as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as <-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia))as(Lz & Cz & Words).
split;[exact Lz|split].
- exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz).
- split.
+ intros b len a I A;change(memory z a=memory p a);rewrite(Words b len a I A).
change(memory s a=memory p a);exact(f_equal(fun mm=>mm a)(f_equal fst Data)).
+ intros storage Below Above Empty.
assert(Ee:Yhf tx storage en).
{ change(Yhf tx storage s);unfold Yhf,Yd5,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len I;specialize(High b len I);lia)
Low Tx Key U P Ls Ce Q Name Run ltac:(lia)Below Above Ee).
Qed.
End QabJ.

Module QaLK.
Import alignment.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QcI QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qn0 QDT Qan QbY Qjr.
Import QEz QbNX QaJL QaFB Qiu QbCT Qad Qaq QbSA Q3L Qafg QiK Qbg Qa8 Q7G QA9 QOe QaM Qbu Qbd QaHX Qaw Qai.
Import QD2 QQL QbJy QchN QaAj QbSB Qth QSN Qawo QabJ Qah Qkg.
Example environment_sender_slots:
spine_slot YeW(strlit "sender")YoI=true /\
spine_slot YmV(strlit "sender")Yeo=true /\
keeps_key(strlit "ts")Yz1 Yeo=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Ye58 {F}(start e a u:state 64 F)bs pl rows count bo arr tx log buf key(mv:word 64)extra:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeo e ->
caller_path YmV Ylo a Yeo e ->reached Ylo a YZe u ->
(forall h,Yo e h ->w2n h<=w2n mv) ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->
Ycs bs pl rows count bo arr tx log buf extra e ->extra key 24 ->aligned 3 key ->
w2n YF<=w2n bs ->w2n bs<=w2n key ->Ya e(strlit "sender")key ->
Y2f e tx key ->Ya u(strlit "sender")key /\Y2f u tx key.
Proof.
intros M B At Path Site Bound Sender Keep Layout Own Al Floor Key Name Present.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(Yn _ _ _ _ _ _ R Site)as All.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(path_mapped _ _ _ _ Me All)as Mu.
destruct environment_sender_slots as(_ & Slot & Ts).
split;[unfold Ya;rewrite Sender,(YBr _ _ _ _ _ _ Path Slot);exact Name|].
apply(Yk6Z e u bs pl rows count bo arr tx log buf extra key true Layout Own Al Key);[| | | |exact Present].
- exact(proj2(Yam _ _(proj1 message_transaction_pointer)_ _ _ _(proj1 Me)Ts All)).
- rewrite(proj2 Mu);exact(eq_sym(proj2 Me)).
- exact(Qbg.reached_byte_order _ _ _ _ All).
- intros h H x Above Below.
pose proof Layout as((hp & old & fresh & Ptr & _ & Lim & _) & _).
unfold Yo in Ptr;pose proof H as H';unfold Yo in H';rewrite H' in Ptr;injection Ptr as <-.
rewrite(Keep x ltac:(change(w2n YF)with 2701132496 in Floor;lia)ltac:(pose proof(Bound h H);lia)).
exact(YdtU e a h _ _ x Me H Lim(Yb1k start e M B At)Path ltac:(lia)Below).
Qed.
End QaLK.

Module Qcsh.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qax QaZ Qbz Qbi Qao Qiu Q7G QaVa Qth.
Section Route.
Variable mark:prog 64->bool.
Variable allowed:funname->bool.
Hypothesis closed:forallb(YaE mark allowed)(functions guestAst)=true.
Fixpoint binding_route_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],DecCall _ _ f _ q=>mark p &&allowed f &&excludes_site mark allowed q
|seq_first::r,Seq a b=>negb(mark p) &&excludes_site mark allowed b &&binding_route_check r a
|seq_second::r,Seq a b=>negb(mark p) &&excludes_site mark allowed a &&binding_route_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(mark p) &&binding_route_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(mark p) &&allowed f &&binding_route_check r b
|_,_=>false end.
Theorem YhKd {F} ds:forall p(s w:state 64 F)q,binding_route_check ds p=true ->code s=Yi ->reached p s q w ->mark q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[binding_route_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(Ye5 _ _ _ _ C Step)as Ct.
inversion Step;subst.
+ match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex end.
pose proof(YaT _ _ closed _ _ _ _ Ct Ex More)as Bad;congruence.
+ match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(YaT _ _ closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[binding_route_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;
apply negb_true_iff in Chk;congruence. }
pose proof(Ye5 _ _ _ _ C Step)as Ct.
destruct d,p;cbn[binding_route_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2]end;
inversion Step;subst;
try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(YaT _ _ closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(YaT _ _ closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
End Route.
Definition YfnW:=binding_tail::List.repeat seq_second 7.
Example address_table_check:
forallb(YaE YdfR Yz1)(functions guestAst)=true /\
binding_route_check YdfR Yz1 YfnW Ylo=true /\YdfR YtG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgLe {F}(a sn:state 64 F):
code a=Yi ->reached Ylo a YtG sn ->follows_route YfnW Ylo a YtG sn.
Proof.
destruct address_table_check as(Closed & Path & Mark);intros C R.
exact(YhKd _ _ Closed _ _ _ _ _ Path C R Mark).
Qed.
End Qcsh.

Module Qbne.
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
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QOe.
Import Qbdh QQ QZ QaY QaM Qaa.
Definition Yb8n key(p:prog 64):option(word 64*exp 64):=match p with
|Store(Op asm.Add[Var Local k;Const off])rhs=>if decide(k=key)then Some(off,rhs)else None
|_=>None end.
Lemma YeX3 key p off rhs:Yb8n key p=Some(off,rhs) ->p=Store(increment key off)rhs.
Proof.
destruct p;try discriminate;intros Found;unfold Yb8n in Found.
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v eqn:? in Found;try discriminate end;
try(destruct(decide _)as[->|]in Found;[|discriminate]);injection Found as <- <-;unfold increment;congruence.
Qed.
Fixpoint record_store_prefix(n:nat)(key:mlstring)(bytes:N)(mark:prog 64->bool)(p:prog 64):option(prog 64):=
match n with O=>Some p|S rest=>match p with Seq put tail=>
if mark p then None else match Yb8n key put with Some(off,_)=>if w2n off<?bytes then record_store_prefix rest key bytes mark tail else None|None=>None end
|_=>None end end.
Theorem Ykz9 {F} n key bytes mark p tail:
record_store_prefix n key bytes mark p=Some tail ->forall(s cut:state 64 F)base a,
mapped s ->Ya s key base ->w2n a<w2n base ->w2n base+bytes<dimword 64 ->
evaluate(before_mark mark p,s)=(None,cut) ->
exists u,reached p s tail u /\evaluate(before_mark mark tail,u)=(None,cut) /\
locals u=locals s /\globals u=globals s /\memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p;cbn[record_store_prefix];intros Found s cut base a M K Low Fit Run.
- injection Found as ->;exists s;repeat split;try assumption;apply reached_root.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(Yb8n key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(w2n w<?bytes)eqn:Bound in Found;[apply N.ltb_lt in Bound|discriminate Found].
cbn[before_mark]in Run;rewrite Off in Run;destruct(Ya3 _ _ _ _ Run)as(mid & Put & Rest).
pose proof(YeX3 _ _ _ _ Id)as ->.
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply Yq;lia).
destruct(YaWZ _ _ _ _ _ a None M(Ybc s _ _ w K)ltac:(rewrite D;lia)Put)as(L & G & W).
assert(Km:Ya mid key base)by(unfold Ya;rewrite L;exact K).
destruct(IH _ Found mid cut base a(YP _ _ _ _ Put M)Km Low Fit Rest)as(u & Site & E & Lu & Gu & Wu).
exists u;split;[eapply Yn;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Put]|exact Site]|].
split;[exact E|];rewrite Lu,Gu,Wu;auto.
Qed.
End Qbne.

Module Qdpd.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QcT QfT Qbb QY QT QtD QQ Qab QJ Qmy QaG Qbwk QN Qaq Qgr QaA QU Qh6 Qbf Qar QaO Qad Qa4 Qe0 QaT Qae.
Open Scope N_scope.

Import Qcd QeE Qwl Qi9 Qaw Qjc.
Import panProps.
Local Opaque evaluate Yi.




Import panLang.
Import SourceSemantics.
Import Qau Qaj QG Qaf Qaa Qvm QdC QcB QvR Qam Qdb QaZ Qbz QbK Qat.
Local Opaque guestAst.
Local Definition fields(p:prog 64):=match p with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
End Qdpd.

Module Qcsi.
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
Import QJ QG QN QT Qaf Qbu QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QOe.
Import Qbdh QQ QZ QaY QaM Qaa.
Import QbG QaJ Qbne QaZ Qbz.
Theorem YgPk {F} n key bytes mark p tail:
record_store_prefix n key bytes mark p=Some tail ->forall(s u:state 64 F)base,
follows_route(List.repeat seq_second n)p s tail u ->
mapped s ->Ya s key base ->w2n base+bytes<dimword 64 ->
locals u=locals s /\globals u=globals s /\memaddrs u=memaddrs s /\be u=be s /\
forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
revert p;induction n as[|n IH];intros p;cbn[record_store_prefix];intros Found s u base Path M K Fit.
- destruct Path as(_ & ->);auto.
- destruct p;try discriminate Found;destruct(mark(Seq p1 p2))eqn:Off in Found;[discriminate Found|].
destruct(Yb8n key p1)as[[w rhs]|]eqn:Id in Found;[|discriminate Found].
destruct(w2n w<?bytes)eqn:Bound in Found;[apply N.ltb_lt in Bound|discriminate Found].
destruct Path as(q & mid & [= <-] & Edge & Tail).
apply seq_child_cases in Edge as[(Eq & ->)|(Eq & Put)];[exact(IH _ Found s u base Tail M K Fit)|].
pose proof(YeX3 _ _ _ _ Id)as Shape;subst p1.
assert(D:w2n(base+w)%w=w2n base+w2n w)by(rewrite <-(n2w_w2n w)at 1;apply Yq;lia).
destruct(Ybi _ _ _ _ Put)as(Loc & Glob).
assert(Km:Ya mid key base)by(unfold Ya;rewrite Loc;exact K).
destruct(IH _ Found mid u base Tail(YP _ _ _ _ Put M)Km Fit)as(L & G & Dom & Byte & Older).
destruct(evaluate_invariants _ _ _ _ Put)as(D0 & _ & B0 & _).
split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]].
intros cell Low;rewrite Older by exact Low.
exact(proj2(proj2(YaWZ _ _ _ _ _ cell None M(Ybc s _ _ w K)ltac:(rewrite D;lia)Put))).
Qed.


Import SourceSemantics.
Import Qdpd Qdb Qad Qap Qae Qaw Qcd QeE Qa4 Qbf QaG Qar Qaq QcB Qaj Qab.
End Qcsi.

Module QchO.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import Qiu QaZ Qa2T Qbdh QY QZ Qaf QJ QQ Qaj Qa8 Qad Qao QU QcJ Q7G.
Open Scope N_scope.

Local Definition not_store(p:prog 64):=match p with Store _ _=>false|_=>true end.
Local Lemma YdAz {F}(l:list(N*exp 64))k ds(s t:state 64 F)target mv cell:
not_store k=true ->mapped s ->Ya s(strlit "m")mv ->
(forall off e,List.In(off,e)l ->w2n cell<w2n mv+off<dimword 64) ->
follows_route(List.repeat seq_second(List.length l)++ds)(seq_stores l k)s target t ->
exists u,mapped u /\locals u=locals s /\memory u cell=memory s cell /\follows_route ds k u target t.
Proof.
revert s;induction l as[|[o e]l IH];intros s K M Msg Bounds Path.
- exists s;auto.
- cbn[List.length List.repeat List.app seq_stores]in Path.
assert(Diff:YagC o e<>seq_stores l k).
{ destruct l as[|[j val]l];cbn[seq_stores];[intros <-;discriminate K|discriminate]. }
destruct(YaKt _ _ _ _ _ _ Path Diff)as(mid & Put & Rest).
destruct(Bounds o e(or_introl eq_refl))as(Lo & Hi).
destruct(YaWZ _ _ _ _ _ cell None M(Ybc s _ _(n2w o)Msg)
ltac:(rewrite YAl by exact Hi;exact Lo)Put)as(L & G & Word).
destruct(IH mid K(YP _ _ _ _ Put M)ltac:(unfold Ya;rewrite L;exact Msg)
(fun off rhs In=>Bounds off rhs(or_intror In))Rest)as(u & Mu & Loc & Keep & End).
exists u;split;[exact Mu|split;[congruence|split;[congruence|exact End]]].
Qed.

Local Definition YeEF:=List.firstn 3 YaIE.
Local Definition YfeP:=List.skipn 4 YaIE.
Local Definition after_target:=seq_stores YfeP YtG.
Local Definition Yhhj:=YagC 24(YRk 152).
Local Example Yd1Q:Y1t=seq_stores YeEF(Seq Yhhj after_target).
Proof. vm_compute;reflexivity. Qed.

Theorem YjVV {F}(s sn:state 64 F)mv tx r:
mapped s ->Ya s(strlit "m")mv ->Ya s(strlit "tx")tx ->
w2n tx+160<=w2n mv ->w2n mv+176<dimword 64 ->Yj s tx 152=Word r ->
follows_route(List.repeat seq_second 7)Y1t s YtG sn ->Yj sn mv 24=Word r.
Proof.
intros M Msg Tx Fit Limit Cell Route.
assert(Old:w2n(tx+n2w 152)%w=w2n tx+152)by(apply YAl;lia).
assert(Field:w2n(mv+n2w 24)%w=w2n mv+24)by(apply YAl;lia).
rewrite Yd1Q in Route.
destruct(YdAz YeEF(Seq Yhhj after_target) (seq_second::List.repeat seq_second 3)
s sn YtG mv(tx+n2w 152)%w eq_refl M Msg ltac:(intros off e I;cbn[YeEF YaIE List.firstn List.In]in I;
destruct I as[E|[E|[E|[]]]];injection E as <- <-;lia)Route)as(u & Mu & Lu & Older & Rest).
destruct(YaKt _ _ _ _ _ _ Rest ltac:(discriminate))as(v & Put & Tail).
assert(MuMsg:Ya u(strlit "m")mv)by(unfold Ya;rewrite Lu;exact Msg).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Lu;exact Tx).
destruct(YaCk u v 24(YRk 152)mv Put MuMsg(fun val Ev=>Yhm _ _ _ Ev))
as(w & Eval & _ & Stored & _ & Lv & _).
pose proof(Ym5 u _ _ _(Ybc u _ _(n2w 152)Tu)Eval)as W.
rewrite Older in W;unfold Yj in Cell;rewrite Cell in W;injection W as <-.
destruct(YdAz YfeP YtG[]v sn YtG mv(mv+n2w 24)%w eq_refl
(YP _ _ _ _ Put Mu)ltac:(unfold Ya;rewrite Lv;exact MuMsg)
ltac:(intros off e In;cbn[YfeP YaIE List.skipn List.In]in In;
destruct In as[E|[E|[E|[]]]];injection E as <- <-;lia)Tail)as(last & _ & _ & Same & _ & ->).
unfold Yj;rewrite Same;exact Stored.
Qed.
End QchO.

Module Qdpe.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import QchO Qiu QaZ QaJ Qa2T Qbdh QY QZ Qaf QJ QQ Qaj Qa8 Qad Qao QU QcJ Q7G.
Open Scope N_scope.

Import lemmas.
Local Definition Yhzd:=seq_stores(List.skipn 2 YaIE)YtG.
Local Example environment_fields:Y1t=
Seq(YagC 0(Var Global(strlit "be")))(Seq(YagC 8(Var Local(strlit "te")))Yhzd).
Proof. reflexivity. Qed.

Theorem YjUV {F}(s sn:state 64 F)mv te:
mapped s ->Ya s(strlit "m")mv ->Ya s(strlit "te")te ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)Y1t s YtG sn ->
Yj sn mv 8=Word te.
Proof.
intros M Msg Te Room Route;rewrite environment_fields in Route.
destruct(YaKt _ _ _ _ _ _ Route ltac:(discriminate))as(b & First & Next).
destruct(YaKt _ _ _ _ _ _ Next ltac:(discriminate))as(c & Put & Rest).
pose proof(proj1(Ybi _ _ _ _ First))as L.
assert(Mb:mapped b)by exact(YP _ _ _ _ First M).
assert(Bm:Ya b(strlit "m")mv)by(unfold Ya;rewrite L;exact Msg).
assert(Bt:Ya b(strlit "te")te)by(unfold Ya;rewrite L;exact Te).
destruct(YaCk b c 8(Var Local(strlit "te"))mv Put Bm
ltac:(intros v Eval;cbn[eval]in Eval;rewrite Bt in Eval;injection Eval as <-;eauto))
as(w & Val & _ & Field & _ & Lc & _).
cbn[eval]in Val;rewrite Bt in Val;injection Val as <-.
assert(Off:w2n(mv+n2w 8)%w=w2n mv+8)by(apply YAl;lia).
destruct(QchO.YdAz(List.skipn 2 YaIE)YtG[]c sn YtG mv(mv+n2w 8)%w eq_refl
(YP _ _ _ _ Put Mb)ltac:(unfold Ya;rewrite Lc;exact Bm)
ltac:(intros o e In;cbn[YaIE List.skipn List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;lia)Rest)
as(last & _ & _ & Same & _ & ->).
unfold Yj;rewrite Same;exact Field.
Qed.
End Qdpe.

Module Qdpf.
Import Base Classical.
Import words.
Import mlstring.
Import string.
Import panLang.
Import panSem panProps.
Import QchO Qiu QaZ QaJ Qa2T Qbdh QY QZ Qaf QJ QQ Qaj Qa8 Qad Qao QU QcJ Q7G.
Open Scope N_scope.

Import lemmas.
Local Definition after_sender:=seq_stores(List.skipn 3 YaIE)YtG.
Local Example sender_fields:Y1t=
Seq(YagC 0(Var Global(strlit "be")))(Seq(YagC 8(Var Local(strlit "te")))
(Seq(YagC 16(Var Local(strlit "sender")))after_sender)).
Proof. reflexivity. Qed.

Theorem YjVK {F}(s sn:state 64 F)mv sender:
mapped s ->Ya s(strlit "m")mv ->Ya s(strlit "sender")sender ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)Y1t s YtG sn ->
Yj sn mv 16=Word sender.
Proof.
intros M Msg Sender Room Route;rewrite sender_fields in Route.
destruct(YaKt _ _ _ _ _ _ Route ltac:(discriminate))as(b & First & Next).
destruct(YaKt _ _ _ _ _ _ Next ltac:(discriminate))as(c & Second & Tail).
destruct(YaKt _ _ _ _ _ _ Tail ltac:(discriminate))as(d & Put & Rest).
pose proof(proj1(Ybi _ _ _ _ First))as Lb.
pose proof(proj1(Ybi _ _ _ _ Second))as Lc.
assert(Mc:mapped c)by exact(YP _ _ _ _ Second(YP _ _ _ _ First M)).
assert(Cm:Ya c(strlit "m")mv)by(unfold Ya;rewrite Lc,Lb;exact Msg).
assert(Cs:Ya c(strlit "sender")sender)by(unfold Ya;rewrite Lc,Lb;exact Sender).
destruct(YaCk c d 16(Var Local(strlit "sender"))mv Put Cm
ltac:(intros v Eval;cbn[eval]in Eval;rewrite Cs in Eval;injection Eval as <-;eauto))
as(w & Val & _ & Field & _ & Ld & _).
cbn[eval]in Val;rewrite Cs in Val;injection Val as <-.
assert(Off:w2n(mv+n2w 16)%w=w2n mv+16)by(apply YAl;lia).
destruct(QchO.YdAz(List.skipn 3 YaIE)YtG[]d sn YtG mv(mv+n2w 16)%w eq_refl
(YP _ _ _ _ Put Mc)ltac:(unfold Ya;rewrite Ld;exact Cm)
ltac:(intros o e In;cbn[YaIE List.skipn List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-;lia)Rest)
as(last & _ & _ & Same & _ & ->).
unfold Yj;rewrite Same;exact Field.
Qed.
End Qdpf.

Module Qdpg.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qc2 Qdb Q6M Qa8 QAz QaZ Qa2T QaJ QQ Qbdh Qaf QU QZ QY Qaj Qak QT.
Open Scope N_scope.

Local Definition YeJs:=match Yah9 with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Definition Ycfh:=match Yatp with Seq _ q=>q|_=>Skip end.
Local Definition YbGE offset rhs:prog 64:=Store(message_slot offset)rhs.
Local Example fields_to_gas:YeJs=
Seq(YbGE 0(Var Global(strlit "be")))(Seq(YbGE 8(loc "te"))
(Seq(YbGE 16(loc "sender"))(Seq(YbGE 24(panLang.Load One(increment(strlit "tx")(n2w 152))))Yev1))).
Proof. reflexivity. Qed.
Local Example gas_to_address:Yev1=
Seq(YbGE 40(loc "mgas"))(Seq(YbGE 48(loc "reservoir"))
(Seq(YbGE 56(panLang.Load(Comb[One;One;One;One])(increment(strlit "tx")(n2w 160))))Ycfh)).
Proof. reflexivity. Qed.
Local Opaque Yev1 YeJs evaluate.

Theorem YjUW {F}(s sn:state 64 F)mv gas:
mapped s ->Ya s(strlit "m")mv ->Ya s(strlit "mgas")gas ->
w2n mv+176<dimword 64 ->follows_route(List.repeat seq_second 7)YeJs s Ycfh sn ->
Yj sn mv 40=Word gas /\
forall bank,Ya s(strlit "reservoir")bank ->Yj sn mv 48=Word bank.
Proof.
intros M Msg Gas Room Route;rewrite fields_to_gas in Route.
do 4(let u:=fresh "after" in let put:=fresh "put" in let rest:=fresh "rest" in
destruct(YaKt _ _ _ _ _ _ Route ltac:(first[discriminate|rewrite gas_to_address;discriminate]))as(u & put & rest);
let L:=fresh "same_locals" in pose proof(proj1(Ybi _ _ _ _ put))as L;
let Mt:=fresh "mapped_next" in pose proof(YP _ _ _ _ put M)as Mt;
clear M Route;rename Mt into M;rename rest into Route).
rewrite gas_to_address in Route.
destruct(YaKt _ _ _ _ _ _ Route ltac:(discriminate))as(v & Put40 & Tail).
destruct(YaKt _ _ _ _ _ _ Tail ltac:(discriminate))as(w & Put48 & Last).
assert(Diff:forall e,YbGE 56 e<>Ycfh)by(intros e;unfold Ycfh,Yatp;discriminate).
destruct(YaKt _ _ _ _ _ _ Last(Diff _))as(z & Put56 & Done).
change(Ycfh=Ycfh /\ z=sn)in Done;destruct Done as[_ End];subst sn.
lazymatch type of M with mapped ?u=>assert(Ptr:Ya u(strlit "m")mv)by(unfold Ya in *;congruence);
assert(G:Ya u(strlit "mgas")gas)by(unfold Ya in *;congruence)end.
destruct(local_store_frame _ _ _ _ _ 40 Ptr G Put40)as(Lv & Field40 & _).
assert(V:Ya v(strlit "m")mv)by(unfold Ya;now rewrite Lv).
pose proof(YP _ _ _ _ Put40 M)as Mv.
assert(Eq:forall i,i<=56 ->w2n(mv+n2w i)%w=w2n mv+i)by(intros;apply Yq;lia).
destruct(YaWZ _ _ _ _ _(mv+n2w 40)%w None Mv
(Ybc v _ _(n2w 48)V)ltac:(rewrite !Eq by lia;lia)Put48)as(Lw & _ & Keep40).
assert(W:Ya w(strlit "m")mv)by(unfold Ya;now rewrite Lw).
assert(Keep:forall i,i<56 -> Yj z mv i=Yj w mv i).
{ intros i Bound;exact(proj2(proj2(YaWZ w z _ _(mv+n2w 56)%w(mv+n2w i)%w None
(YP _ _ _ _ Put48 Mv) (Ybc w _ _(n2w 56)W)
ltac:(change(w2n(mv+n2w i)%w<w2n(mv+n2w 56)%w);rewrite !Eq by lia;lia)Put56))). }
split;[rewrite Keep by lia;unfold Yj;rewrite Keep40;exact Field40|].
intros bank B;rewrite Keep by lia.
assert(Bv:Ya v(strlit "reservoir")bank)by(unfold Ya in *;congruence).
exact(proj1(proj2(local_store_frame _ _ _ _ _ 48 V Bv Put48))).
Qed.
End Qdpg.

Module Qdph.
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
Import Qc2 Q4S QbvM Q6M Qa8 QcN Qdb Qbz QaZ QJ QU QN QT QG Qaa Qaf QbD Qcw.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Definition YcZ0:=path_mark(binding_tail::List.repeat seq_second 4)Yfaf.
Definition before_message:=spine_route YcZ0 YfoH.
Example budget_to_constructor:
unique_route(declaration_tail::binding_tail::before_message)YcZ0 YbU5 Yah9 /\
slot_route(strlit "mgas")before_message YfoH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition YcDQ:=spine_route YcZ0 launch_tail.
Example tail_slots:
before_message=declaration_tail::YcDQ /\
slot_route(strlit "execution_gas")YcDQ launch_tail=true /\
slot_route(strlit "mgas")YcDQ launch_tail=true /\
slot_route(strlit "reservoir")YcDQ launch_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qdph.

Module Qdpi.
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
Import Qc2 Q4S QbvM Q6M Qa8 QcN Qdb Qbz QaZ QJ QU QN QT QG Qaa Qaf QbD Qcw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdph.

Theorem YjUH {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start Yah9 s ->
exists reg bank available,Ya s(strlit "mgas")reg /\Ya s(strlit "reservoir")bank /\
Ya s(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.
Proof.
intros C At.
pose proof(proj1 budget_to_constructor)as Whole.
destruct(Ye9 _ _ _ _ _ _ Whole C At)as(en & Ren & Path).
destruct(YhPN start en C Ren)as(intrinsic & minimum & Intrinsic & Max).
change(follows_route(declaration_tail::binding_tail::before_message)YbU5 en Yah9 s)in Path.
destruct Path as(q & b & [= <-] & BindBudget & Steps).
change(child_run(Dec(strlit "regular_budget")One(sub(Const(n2w 16777216))(RField 0(loc "intrinsic")))YcHd)en YcHd b)in BindBudget.
assert(BoundBudget:forall w,Ya b(strlit "regular_budget")w ->w2n w<=16777216).
{ intros w Named;inversion BindBudget;subst.
match goal with E:eval en _=Some _ |- _=>cbn[sub loc eval extra.OPT_MMAP]in E;rewrite Intrinsic in E;
change(Some(ValWord(n2w 16777216-intrinsic)%w)=Some val)in E;injection E as <- end.
unfold Ya in Named;cbn[set_var set_locals locals]in Named;rewrite FLOOKUP_UPDATE in Named;injection Named as <-.
rewrite word_sub_w2n by(apply WORD_LS;exact Max);change(16777216-w2n intrinsic<=16777216);lia. }
pose proof(proj2 Whole)as Plan.
change(unique_route(binding_tail::before_message)YcZ0 YcHd Yah9)in Plan.
rewrite(proj1 tail_slots)in Plan,Steps.
assert(R:reached QG.entry_call start YcHd b)by(eapply reached_child;eassumption).
destruct Steps as(q & u & [= <-] & Min & p & v & [= <-] & Bank & Next).
pose proof(YN _ _ C _ _ R)as Cb.
destruct(YoS _ _ _ _ _ _ _ _ _ _ Plan Cb Min)
as(pc & ls & rt & val & z & (vs & Args & Lookup & _) & Run & ->).
cbn[extra.OPT_MMAP loc eval]in Args.
destruct(FLOOKUP(locals b)(strlit "regular_budget"))as[budget|]eqn:Budget;[|discriminate].
destruct(FLOOKUP(locals b)(strlit "execution_gas"))as[free|]eqn:Free;[injection Args as <-|discriminate].
rewrite Cb in Lookup;change(strlit "min")with(YbPw true)in Lookup.
pose proof Lookup as Shapes;unfold lookup_code in Shapes;rewrite Ycas in Shapes.
destruct(_ && _)%bool eqn:S in Shapes;[|discriminate].
apply andb_true_iff in S as(_ & Sh);apply bool_decide_spec in Sh.
inversion Sh as[|a x aa xx Sh0 More];subst;inversion More as[|a y aa yy Sh1 End];subst.
destruct(Ye4 budget(eq_sym Sh0))as[cap ->];destruct(Ye4 free(eq_sym Sh1))as[available ->].
set(reg:=YVb true cap available)in *.
pose proof(YbZ9 true cap available _ _ _(dec_clock b)z val Lookup Run)as ->.
set(u:=set_var(strlit "mgas")(ValWord reg)(set_locals(locals b)z))in *.
assert(G:Ya u(strlit "mgas")reg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "execution_gas")available)by(unfold u,Ya;rewrite YgK by discriminate;exact Free).
change(child_run(Dec(strlit "reservoir")One(sub(loc "execution_gas")(loc "mgas"))launch_tail)u launch_tail v)in Bank.
inversion Bank;subst.
assert(Bv:eval u(sub(loc "execution_gas")(loc "mgas"))=Some(ValWord(available-reg)%w)).
{ cbn[sub loc eval extra.OPT_MMAP];rewrite A,G;reflexivity. }
match goal with E:eval u _=Some val |- _=>rewrite Bv in E;injection E as <- end.
set(v:=set_var(strlit "reservoir")(ValWord(available-reg)%w)u)in *.
assert(Cv:code v=Yi)by(unfold v,u;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cb)).
destruct(proj2 tail_slots)as(Sa & Sg & Sb).
assert(Read:forall key,slot_route key YcDQ launch_tail=true ->FLOOKUP(locals s)key=FLOOKUP(locals v)key)
by(intros key Kept;exact(Yre YcDQ YcZ0 launch_tail Yah9 key v s(proj2(proj2 Plan))Kept Cv Next)).
assert(Reg:Ya s(strlit "mgas")reg)by(unfold Ya;rewrite(Read _ Sg);unfold v;rewrite YgK by discriminate;exact G).
assert(Limit:w2n reg<=16777216).
{ refine(N.le_trans _ _ _ _(BoundBudget cap Budget));unfold reg;rewrite Ya9i;apply N.le_min_l. }
assert(Le:w2n reg<=w2n available)by(unfold reg;rewrite Ya9i;apply N.le_min_r).
exists reg,(available-reg)%w,available;split;[exact Reg|split].
- unfold Ya;rewrite(Read _ Sb);unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite(Read _ Sa);unfold v;rewrite YgK by discriminate;exact A|].
rewrite word_sub_w2n by(apply WORD_LS;exact Le);lia.
Qed.
End Qdpi.

Module QbXt.
Import alignment.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QcI QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qn0 QDT Qan QbY Qjr.
Import QEz QbNX QaJL QaFB Qiu QbCT Qad Qaq QbSA Q3L QiK Qbg Qa8 Q7G QA9 QOe QaM Qbu Qbd QaHX Qaw Qai.
Import QD2 QQL QbJy QchN QaAj QbSB Qth QSN Qawo QabJ Qah Qkg.
Import Qcw Qam Qcsh Qcsi QaUq Qbne Qaik Qafg QBA QbI Qayl QZ.
Example message_stores_checked:
Qbne.record_store_prefix 7(strlit "m")176(fun _=>false)Y1t=Some YtG.
Proof. vm_compute;reflexivity. Qed.

Lemma Ydn9 {F}(s t:state 64 F)k f args tail hp:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Yaux f=true ->
(forall ls rt,~QJ.entry_call s f args tail ls rt) ->
child_run(DecCall k One f args tail)s tail t ->
exists pc ls rt ret z,QJ.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) /\t=set_var k ret(set_locals(locals s)z) /\
(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) /\
exists top,Yo t top /\w2n hp<=w2n top<=w2n Yy.
Proof.
intros M H L Af Different Edge;destruct(Ybn2 _ _ _ _ _ _ _ _ Edge)as[(ls & rt & Bad & _)|(pc & ls & rt & ret & z & E & Run & _ & ->)].
{ exfalso;exact(Different _ _ Bad). }
destruct(Ybbl s z f args pc ls rt ret hp Af M E Run H L)as(Grow & Low & _).
exists pc,ls,rt,ret,z;exact(conj E(conj Run(conj eq_refl(conj Low Grow)))).
Qed.

Import QchO QY.
Import Qdpe.
Import Qdpf.
Import Qdpg Qdpi QbvM.
Lemma Yhno {F}(a sn s1:state 64 F)mv tab:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->reached Ylo a YtG sn ->
child_run YtG sn YMM s1 ->Yo sn tab ->
((forall gas,Ya a(strlit "mgas")gas ->Yj s1 mv 40=Word gas) /\
(forall gas reservoir,Ya a(strlit "mgas")gas ->Ya a(strlit "reservoir")reservoir ->
Yj s1 mv 40=Word gas /\Yj s1 mv 48=Word reservoir)) /\
(forall sender,Ya a(strlit "sender")sender ->Yj s1 mv 16=Word sender) /\
(forall te,Ya a(strlit "te")te ->Yj s1 mv 8=Word te) /\
(forall tx r,Ya a(strlit "tx")tx ->w2n tx+160<=w2n mv ->Yj a tx 152=Word r ->Yj s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yy /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof.
intros M H Lim At Edge Htab.
destruct(YgLe a sn(proj1 M)At)as(cont & bound & [= <-] & Binds & Tail).
change(follows_route(List.repeat seq_second 7)Y1t bound YtG sn)in Tail.
change(child_run(DecCall(strlit "m")One(strlit "msg_new")[]Y1t)a Y1t bound)in Binds.
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
assert(Diff:forall ls rt,~QJ.entry_call a(strlit "msg_new")[]Y1t ls rt).
{ intros ls rt(vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as E;vm_compute in E;discriminate. }
destruct(Ydn9 a bound(strlit "m")(strlit "msg_new")[]Y1t mv M H Lim eq_refl Diff Binds)
as(pc & ls & rt & ret & z & (vs & Args & Look & Tick) & Run & -> & Older & top & Top & Grow & Max).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YdG8(set_locals ls(dec_clock a))z ret mv(proj1 M)H Run)as(Nxt & ->).
set(b:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)z))in *.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Run M)).
destruct(YgPk 7(strlit "m")176(fun _=>false)Y1t YtG message_stores_checked b sn mv Tail Mb
ltac:(apply YaS)ltac:(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia))
as(Lsn & Gsn & _ & _ & Low).
unfold Yo in Htab;rewrite Gsn in Htab;change(Yo z tab)in Htab.
unfold Yo in Nxt,Htab;rewrite Htab in Nxt;injection Nxt as Eq.
assert(Room:w2n mv+176<=w2n tab).
{ rewrite Eq;apply(Ydy9 mv(n2w 176));change(w2n(n2w 176:word 64))with 176;
change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
change(Yo z top)in Top;unfold Yo in Top;rewrite Htab in Top;injection Top as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Faa:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
assert(Daa:forall ls rt,~QJ.entry_call sn(strlit "htab_new")(YGh 20 32)YMM ls rt).
{ intros ll rr(vv & _ & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Faa L)as E;vm_compute in E;discriminate. }
rewrite aa_node_shape in Edge.
destruct(Ydn9 sn s1(strlit "aa")(strlit "htab_new")(YGh 20 32)YMM tab Ms ltac:(unfold Yo;rewrite Gsn;exact Htab)Max eq_refl Daa Edge)
as(pc2 & ls2 & rt2 & ret2 & z2 & _ & _ & E2 & Old2 & _).
split.
{ assert(Stored:forall gas,Ya a(strlit "mgas")gas ->Yj sn mv 40=Word gas /\
forall bank,Ya a(strlit "reservoir")bank ->Yj sn mv 48=Word bank).
{ intros gas Gas.
assert(G:Ya b(strlit "mgas")gas)by(unfold Ya,b;rewrite YgK by discriminate;exact Gas).
destruct(YjUW b sn mv gas Mb ltac:(apply YaS)G
ltac:(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia)Tail)
as(Regular & Bank).
split;[exact Regular|intros bank Reserve;apply Bank;unfold Ya,b;rewrite YgK by discriminate;exact Reserve]. }
assert(Keep:forall field,field<=48 ->Yj s1 mv field=Yj sn mv field).
{ intros field Fld;unfold Yj;apply Old2;rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
split;[intros gas G;rewrite Keep by lia;exact(proj1(Stored gas G))|].
intros gas bank G B;rewrite !Keep by lia;exact(conj(proj1(Stored gas G))(proj2(Stored gas G)bank B)). }
split.
{ intros sender Sender;unfold Yj;rewrite(Old2(mv+n2w 16)%w ltac:(rewrite Yq by(pose proof(w2n_lt tab);lia);lia)).
refine(YjVK b sn mv sender Mb ltac:(apply YaS)_ _ Tail).
- unfold Ya,b;rewrite YgK by discriminate;exact Sender.
- change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
split.
{ intros te Te;unfold Yj;rewrite(Old2(mv+n2w 8)%w ltac:(rewrite Yq by(pose proof(w2n_lt tab);lia);lia)).
refine(YjUV b sn mv te Mb ltac:(apply YaS)_ _ Tail).
- unfold Ya,b;rewrite YgK by discriminate;exact Te.
- change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia. }
split.
{ intros tx r Tx Fit Cell;unfold Yj;rewrite(Old2(mv+n2w 24)%w ltac:(rewrite Yq by(pose proof(w2n_lt tab);lia);lia)).
refine(YjVV b sn mv tx r Mb ltac:(apply YaS)_ Fit _ _ Tail).
- unfold Ya,b;rewrite YgK by discriminate;exact Tx.
- change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia.
- unfold Yj;rewrite(Older(tx+n2w 152)%w ltac:(rewrite Yq by(pose proof(w2n_lt mv);lia);lia));exact Cell. }
split;[rewrite E2,YgK by discriminate;change(FLOOKUP(locals sn)(strlit "tx")=FLOOKUP(locals a)(strlit "tx"));rewrite Lsn;unfold b;rewrite YgK by discriminate;reflexivity|].
split;[lia|intros x X;rewrite(Old2 x ltac:(lia)),(Low x ltac:(lia));exact(Older x X)].
Qed.
Lemma Yhnq {F}(a sn s1:state 64 F)mv tab:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->reached Ylo a YtG sn ->
child_run YtG sn YMM s1 ->Yo sn tab ->
(forall sender,Ya a(strlit "sender")sender ->Yj s1 mv 16=Word sender) /\
(forall te,Ya a(strlit "te")te ->Yj s1 mv 8=Word te) /\
(forall tx r,Ya a(strlit "tx")tx ->w2n tx+160<=w2n mv ->Yj a tx 152=Word r ->Yj s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yy /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M Hp Max At Edge Tab;exact(proj2(Yhno a sn s1 mv tab M Hp Max At Edge Tab)). Qed.

Theorem YlKW {F}(a site:state 64 F)mv gas reservoir:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->
Ya a(strlit "mgas")gas ->Ya a(strlit "reservoir")reservoir ->
Ybmw a site mv ->
Yj site mv 40=Word gas /\Yj site mv 48=Word reservoir.
Proof.
intros M H L Gas Reserve Header.
split;[apply(Header 40(Word gas)ltac:(lia))|apply(Header 48(Word reservoir)ltac:(lia))];
intros sn s1 tab At Edge Tab;
destruct(proj2(proj1(Yhno a sn s1 mv tab M H L At Edge Tab))gas reservoir Gas Reserve);assumption.
Qed.
Theorem Yhon {F}(start a site:state 64 F)mv:
code start=Yi ->mapped a ->Yo a mv ->w2n mv<=w2n Yy ->
reached QG.entry_call start Ylo a ->Ybmw a site mv ->
exists reg bank available,Yj site mv 40=Word reg /\Yj site mv 48=Word bank /\
Ya a(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.
Proof.
intros C M H L Origin Header.
destruct(YjUH start a C Origin)as(reg & bank & available & G & B & A & Sum & Cap).
destruct(YlKW a site mv reg bank M H L G B Header)as(Reg & Bank).
exists reg,bank,available;exact(conj Reg(conj Bank(conj A(conj Sum Cap)))).
Qed.
Lemma Yhnp {F}(a sn s1:state 64 F)mv tab:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->reached Ylo a YtG sn ->
child_run YtG sn YMM s1 ->Yo sn tab ->
(forall te,Ya a(strlit "te")te ->Yj s1 mv 8=Word te) /\
(forall tx r,Ya a(strlit "tx")tx ->w2n tx+160<=w2n mv ->Yj a tx 152=Word r ->Yj s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yy /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(Yhnq a sn s1 mv tab M H L At Edge Tab)). Qed.
Lemma YlKY {F}(a site:state 64 F)mv sender:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->Ya a(strlit "sender")sender ->
Ybmw a site mv ->Yj site mv 16=Word sender.
Proof.
intros M Hp Max Sender Header;apply(Header 16(Word sender)ltac:(lia));intros sn s1 tab At Edge Htab.
exact(proj1(Yhnq a sn s1 mv tab M Hp Max At Edge Htab)sender Sender).
Qed.
Lemma Yhnr {F}(a sn s1:state 64 F)mv tab:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->reached Ylo a YtG sn ->
child_run YtG sn YMM s1 ->Yo sn tab ->
(forall tx r,Ya a(strlit "tx")tx ->w2n tx+160<=w2n mv ->Yj a tx 152=Word r ->Yj s1 mv 24=Word r) /\
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yy /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(Yhnp a sn s1 mv tab M H L At Edge Tab)). Qed.
Lemma YlJw {F}(a sn s1:state 64 F)mv tab:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->reached Ylo a YtG sn ->
child_run YtG sn YMM s1 ->Yo sn tab ->
FLOOKUP(locals s1)(strlit "tx")=FLOOKUP(locals a)(strlit "tx") /\w2n mv+176<=w2n tab<=w2n Yy /\
forall x,w2n x+8<=w2n mv ->memory s1 x=memory a x.
Proof. intros M H L At Edge Tab;exact(proj2(Yhnr a sn s1 mv tab M H L At Edge Tab)). Qed.
End QbXt.

Module Qamq.
Import alignment.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QcI QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qn0 QDT Qan QbY Qjr.
Import QEz QbNX QaJL QaFB Qiu QbCT Qad Qaq QbSA Q3L QiK Qbg Qa8 Q7G QA9 QOe QaM Qbu Qbd QaHX Qaw Qai.
Import QD2 QQL QbJy QchN QaAj QbSB Qth QSN Qawo QabJ Qah Qkg.
Import Qcsh Qcsi QaUq Qbne Qaik Qafg QBA QbI Qayl QZ.
Import QY QbXt.
Import extra.
Definition Yhox {F}(s:state 64 F)(tab r:word 64):=
(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s)(strlit "tx") ->memaddrs u=memaddrs s ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s x) ->eval u(YRk 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab).

Definition Yhow {F}(s:state 64 F)(tab:word 64):=exists r,Yhox s tab r.

Theorem YlK3 {F}(a sn s1:state 64 F)mv tab tx key:
mapped a ->Yo a mv ->w2n mv<=w2n Yy ->reached Ylo a YtG sn ->
child_run YtG sn YMM s1 ->Yo sn tab ->
Ya a(strlit "tx")tx ->aligned 3 tx ->w2n YF<=w2n tx ->w2n tx+160<=w2n mv ->
Yj a tx 152=panSem.Word key ->(key=n2w 0 \/w2n YF<=w2n key /\w2n key+20<=w2n tx) ->
Yhox s1 tab key.
Proof.
intros M H L At Edge Tab Tx Al Floor Fit Old Bounds.
destruct(YlJw a sn s1 mv tab M H L At Edge Tab)as(Names & Room & Keep).
assert(Off:w2n(tx+n2w 152)%w=w2n tx+152)by(apply Yq;pose proof(w2n_lt mv);lia).
change(w2n YF)with 2701132496 in Floor,Bounds.
split;[|intros Nz;destruct Bounds as[Z|[Lo Hi]];[contradiction|lia]].
intros u Name Dom Words.
assert(D:memaddrs u(tx+n2w 152)%w).
{ rewrite Dom,(proj2(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))).
apply(YdwZ tx 152);[unfold sourceBase;lia|reflexivity|change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in L;lia|exact Al]. }
cbn[YRk eval extra.OPT_MMAP];rewrite Name,Names,Tx.
change(mem_load One(tx+(n2w 152+n2w 0))%w(memaddrs u)(memory u)(structs u)=Some(ValWord key)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[|contradiction].
rewrite(Words(tx+n2w 152)%w ltac:(lia)ltac:(lia)),(Keep(tx+n2w 152)%w ltac:(lia));unfold Yj in Old;rewrite Old;reflexivity.
Qed.




Definition Y06 {F}(e:state 64 F):=exists tx key h,
Ya e(strlit "tx")tx /\aligned 3 tx /\w2n YF<=w2n tx /\Yo e h /\
w2n tx+160<=w2n h /\Yj e tx 152=panSem.Word key /\
(key=n2w 0 \/w2n YF<=w2n key /\w2n key+20<=w2n tx).
Example environment_tx_slot:spine_slot YmV(strlit "tx")Yeo=true.
Proof. vm_compute;reflexivity. Qed.

Definition Ycmb {F}(e:state 64 F)(key:word 64):=
(key=n2w 0 \/sourceBase<=w2n key) /\
forall tx,Ya e(strlit "tx")tx ->Yj e tx 152=panSem.Word key.

Theorem Yfim {F}(start e a sn s1:state 64 F)mv tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeo e ->
caller_path YmV Ylo a Yeo e ->Yo a mv ->w2n mv<=w2n Yy ->
(forall h,Yo e h ->w2n h<=w2n mv) ->Y06 e ->
reached Ylo a YtG sn ->child_run YtG sn YMM s1 ->Yo sn tab ->Yhow s1 tab /\
Yc8v s1 mv(Ycmb e).
Proof.
intros M B At Path H Lim Bound(tx & key & h & Tx & Al & Floor & Old & Room & Cell & K)Sn Edge Tab.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(Bound h Old)as Grow.
assert(Named:Ya a(strlit "tx")tx).
{ unfold Ya;rewrite(YBr _ _ _ _ _ _ Path environment_tx_slot);exact Tx. }
assert(Value:Yj a tx 152=panSem.Word key).
{ unfold Yj in *;rewrite(YdtU e a h _ _ _ Me Old ltac:(lia)
(Yb1k start e M B At)Path);[exact Cell| |];
rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
pose proof(path_mapped _ _ _ _ Me R)as Ma.
pose proof(YlK3 a sn s1 mv tab tx key Ma H Lim Sn Edge Tab Named Al Floor ltac:(lia)Value K)as W.
split;[exists key;exact W|].
exists key;split;[exact(proj1(Yhnr a sn s1 mv tab Ma H Lim Sn Edge Tab)tx key Named ltac:(lia)Value)|].
split;[exact(proj1 W s1 eq_refl eq_refl(fun x _ _=>eq_refl))|].
split;[|intros other No;unfold Ya in Tx,No;rewrite Tx in No;injection No as <-;exact Cell].
destruct K as[Z|[Above _]];[now left|right;change(w2n YF)with 2701132496 in Above;unfold sourceBase;lia].
Qed.
Theorem Yfil {F}(start e a sn s1:state 64 F)mv tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yeo e ->
caller_path YmV Ylo a Yeo e ->Yo a mv ->w2n mv<=w2n Yy ->
(forall h,Yo e h ->w2n h<=w2n mv) ->Y06 e ->
reached Ylo a YtG sn ->child_run YtG sn YMM s1 ->Yo sn tab ->Yhow s1 tab.
Proof.
intros M B At Path H Lim Bound Seed Sn Edge Tab.
exact(proj1(Yfim start e a sn s1 mv tab M B At Path H Lim Bound Seed Sn Edge Tab)).
Qed.
End Qamq.

Module QQ0.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qn0 QDT Qan QbY Qjr.
Import QEz QbNX QaJL QaFB Qiu QbCT Qad Qaq QbSA Q3L Qafg Qkg QiK Qbg Qa8 Q7G QA9 QOe QaM Qbu Qbd QaHX Qaw Qai.
Definition warming_listed_rows {F}(a:state 64 F):=forall sn s1 tab,reached Ylo a YtG sn ->child_run YtG sn YMM s1 ->Yo sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,YA(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab).

Definition warming_key_count {F}(a:state 64 F):=exists k,Ya a(strlit "nkeys")(n2w k) /\k<=92274688.
Definition warming_anchor_inputs {F}(a:state 64 F):=warming_key_count a /\warming_listed_rows a.

Definition warming_row_inputs {F}(a:state 64 F):=forall sn s1 tab,reached Ylo a YtG sn ->child_run YtG sn YMM s1 ->Yo sn tab ->
(exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808 /\
forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) ->
(forall x,YA(n2w 88)(w2n tab-w2n(n2w 88:word 64))x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->
Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->
exists kv,eval s address_key=Some(ValWord kv) /\w2n(n2w 88:word 64)<=w2n kv /\w2n kv+20<=w2n tab) /\
(exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 ->
(forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YRk 152)=Some(ValWord r)) /\
(r<>n2w 0 ->88<=w2n r /\w2n r+20<=w2n tab)).

Example ordinary_message_cuts:
first_before YmV Yov(YdF false)=Some Ylo /\
first_before YeW YmV(YdF false)=Some Yeo.
Proof. vm_compute;split;reflexivity. Qed.
Import Qcsf Qly QwL QOb QbSB.
Import QaLK Qth Qah Qb7.
Import QD6 Qamq.
Import QbXt QY.

Definition warming_origin {F}(e site:state 64 F)(msg:word 64):=
exists a,caller_path YmV Ylo a Yeo e /\
reached Ylo a Ydd site /\ mapped a /\ Yo a msg /\
w2n msg<=w2n Yy /\ (forall h,Yo e h ->w2n h<=w2n msg) /\
Ybmw a site msg /\ YcdG a site msg /\
exists reg bank available,Yj site msg 40=Word reg /\Yj site msg 48=Word bank /\
Ya a(strlit "execution_gas")available /\w2n reg+w2n bank=w2n available /\w2n reg<=16777216.

Definition YbSo {F}(e site:state 64 F):=
forall fence,Yo e fence ->Y06 e ->exists msg first,
Ya site(strlit "m")msg /\YLR site msg fence first /\YbA6 site msg(Ycmb e) /\warming_origin e site msg.

Definition Yaim {F}(e site:state 64 F):=
(exists eh top,Yo e eh /\Yo site top /\w2n eh<=w2n top<=w2n Yy) /\
reached Yeo e Ydd site /\memaddrs site=memaddrs e /\be site=be e /\
forall key,key=strlit "ts" \/List.In key Yhc ->FLOOKUP(globals site)key=FLOOKUP(globals e)key.
End QQ0.

Module QcC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A Qaz.
Import QA0.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qbb.
Import QKh.
Import Qii Qmy Qa9.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.

Import QbX Qb5 Qbn Qcb Qeu Qng QQ0 Qan Qg6 Qb7.
Lemma Yd4M {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & ListEq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh & Apart).
pose proof(YaO s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell| |]];
unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
assert(O:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base & W & Str & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Str b len Seg)as(Low & Len & Roof).
specialize(Apart _ _ _ _ O Seg);unfold YS in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
apply Keep;unfold sourceBase in *;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Definition Yau {F}(sc:state 64 F):=
forall bs tx,FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) ->
YbT sc tx /\
(forall spec,List.In spec tx_rows ->YfH sc tx spec) /\YcB sc bs.

Lemma YlKV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaV s bs pl rows n bo arr tx log builder ->
Yaim s t ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros Group((hp & stop & H & P & Le & Top) & _ & Dom & Byte & Globals)Older Links b u B U.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & Bg & Tg & Block & Tx & _).
rewrite(Globals _(or_intror(or_introl eq_refl)))in B.
rewrite(Globals _(or_introl eq_refl))in U.
rewrite Bg in B;injection B as <-;rewrite Tg in U;injection U as <-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(Links bs tx Bg Tg)as(Floor & Fields & hb & q & Pb & Sb & Rb & Wb).
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (Sl & _)).
destruct(Yd4M s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Yd4M s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St & Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QcC.

Module QajE.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qar QaG Qk2 Qa4 QalO Qhy Qcb Qbf QbT Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Open Scope N_scope.
Import QDl Qcd Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2 Qli.
Theorem Yb1y {F}(s t:state 64 F)hp owns r rows key value ret:
YaM s hp r ->YcS s hp owns(r::rows) ->(forall q,List.In q rows ->Yv r<>Yv q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall cell,Yct key(Yas r)cell ->exists b n,Ymx owns rows b n /\YA b n cell) ->
w2n key+Yas r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
(Ydt r new=r \/w2n hp<=w2n(array_keys new)) /\YaM t stop(Ydt r new) /\YcS t stop owns(Ydt r new::rows) /\
forall b n a,Ymx owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs)Different Bounds Query Fit H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:Yat(Ymx owns rows)r).
{ intros b n c k[O|(q & In & S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Ymx owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(Ycu _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Q:Yoi(Yv r)hp(array_keys a0)(array_nodes a0)(array_order a0)
(YcT a0)(table_stride r)key(Yas r)).
{ apply Ycy9;[unfold YkQ in Width;lia|exact(proj1(proj2(proj2(proj2(proj2 Lay)))))|exact Fit| |].
- intros x W;destruct(Query x W)as(b & n & O & [_ End]);pose proof(Safe b n O);lia.
- intros x W;destruct(Query x W)as(b & n & O & Own).
destruct(proj1(YeZ _ _)Full b n O)as(A & B & C & D).
unfold YbRt;pose proof(contained_outside _ _ _ _ _ Own A);
pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);
pose proof(contained_outside _ _ _ _ _ Own D);tauto. }
assert(Frame:forall b n x,Ymx owns rows b n ->YA b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(YjU s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End
(proj1(YeZ _ _)Full b n O)C). }
destruct(Yoy s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (Ydt r a=r \/w2n hp<=w2n(array_keys a)) /\
YaM t stop(Ydt r a) /\Yat(Ymx owns rows)(Ydt r a)).
{ destruct(Y8U s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(Yqf _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YaMf t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=Ydt r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Ylh s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply YCx;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.
End QajE.

Module QbGj.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaD7 Qar Qfv Qdp Qlw QjT Qa4 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Q8e Qajq QaG QzJ.
Import QUb.
Import QuG QbT.
Import QajE Qcd.
Theorem Yb2I {F}(s t:state 64 F)hp owns pre dst post key value rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.NoDup(map Yv(pre++dst::post)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
(forall x,Yct key(Yas dst)x ->exists b len,Ymx owns(pre++post)b len /\YA b len x) ->
w2n key+Yas dst<=dimword 64 ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaM s hp dst ->
YcS s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
exists top arrays,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
(Ydt dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YaM t top(Ydt dst arrays) /\YcS t top owns(pre++Ydt dst arrays::post) /\
forall b len x,Ymx owns(pre++post)b len ->YA b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Query Fit H Al Max Ready G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yv dst<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv pre)(map Yv post)(Yv dst)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(dst::pre++post)
(fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(Yb1y s t hp owns dst(pre++post)key value rv Ready Group Ne Bounds Query Fit H Al Max M T K V Run)
as(top & arrays & P & A & Span & Origin & New & Rows & Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(Yz2 t top owns _ _(fun r=>proj1(middle_members pre post(Ydt dst arrays)r))Rows).
Qed.
End QbGj.

Module Qcsj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.


Import QD2 QcC QbGj QaG Qjc Qcd QeE QbW Qng Qeu Qg6 QazF QaZQ QW9.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma Ydg8(s t:state 64 F) (in_block:bool)row tab key value ret:
Ycs bs pl rows count bo arr tx log buf extra s ->Yau s ->
(in_block=true ->row=YaC) ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yau t.
Proof.
intros((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YcS s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(YaO s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Yct key(record_key_size row)a ->exists b len,combined b len /\YA b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:YaM s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya6 s hp hp item br Ready(proj1 Rb));
pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(Ya6 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(Yb2I s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
assert(Next:forall r,List.In r(old++fresh) ->YaM s hp r ->
exists q,Yv q=Yv r /\Yas q=Yas r /\YaM t stop q).
{ intros r I Tr;rewrite ListEq in I;apply in_app_iff in I.
assert(Peer:r=item \/List.In r(pre++post))by(destruct I as[I|[<-|I]];[right|auto|right];apply in_or_app;auto).
destruct Peer as[->|Ip];[exists(Ydt item a);exact(conj eq_refl(conj eq_refl New))|].
exists r;split;[reflexivity|split;[reflexivity|]];
apply(YpT t hp stop r ltac:(lia));apply(Yed s t hp r Tr Dom Byte);
intros b len x Seg InX;apply(Keep b len x);[right;exists r;exact(conj Ip Seg)|exact InX]. }
intros b u Bg Tg;rewrite Bt in Bg;injection Bg as <-;rewrite Tt in Tg;injection Tg as <-.
split;[|split].
- apply(Yhg s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(proj2 Tframe);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
destruct(Ybg s tx _ _ spec Tx I)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(E:r=q)by(apply(Ya6 s hp hp r q(proj1 Tr)
(YaO s hp q(proj1(proj1 Group q InQ))));pose proof(proj2 Sl);congruence).
subst r;destruct(Next q InQ Tr)as(z & A & _ & Z).
exists stop,z;split;[exact P|split;[|exact Z]].
pose proof(transaction_field_fits spec I);rewrite A;unfold Yj in *;rewrite(proj2 Tframe);[exact Sr|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block Bin)as(xs & q & ys & Eq & (Sl & _)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(E:br=q)by(apply(Ya6 s hp hp br q(proj1 Rb)
(YaO s hp q(proj1(proj1 Group q InQ))));pose proof(proj2 Sb);
pose proof(proj2 Sl)as WordQ;change(Yj s bs 72=Word(Yv q))in WordQ;congruence).
subst br;destruct(Next q InQ Rb)as(z & A & Wz & Z).
exists stop,z;split;[exact P|split;[|exact(conj Z(eq_trans Wz Wb))]].
rewrite A;destruct Sb as(D & WordS);split;[now rewrite Dom|].
unfold Yj in *;rewrite(proj2 Bframe);[exact WordS|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End OrdinaryMarks.
End Qcsj.

Module QgD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.


Import QD2 Qcsj QcC.

Import Qeu Qng Qg6 Qcd.
Lemma Yb8 {F}(s t:state 64 F):
Yl t=Yl s ->Yau s ->Yau t.
Proof.
intros E Live bs tx B T.
change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs))in B.
change(FLOOKUP(globals(Yl t))(strlit "ts")=Some(ValWord tx))in T.
rewrite E in B,T;destruct(Live bs tx B T)as(Fl & Links & Bl).
split;[change(YbT(Yl t)tx);now rewrite E|split].
- intros spec I;destruct(Links spec I)as(h & q & H & Sq & R).
exists h,q;split;[change(Yo(Yl t)h);now rewrite E|].
split;[change(Yj(Yl t)tx(record_offset spec)=Word(Yv q));now rewrite E|exact(YhL s t h q E R)].
- exact(YmT s t bs E Bl).
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (Ycs bs pl rows count bo arr tx log buf extra).
Lemma Yd85(s t:state 64 F)addr ret :
mapped s ->Lyt s ->Yau s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yau t.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).

assert(Le:Yau ent)by exact(Yb8 s ent En Links).
apply(Yb8 fin t Exit).
exact(Ydg8 bs pl rows count bo arr tx log buf extra ent fin true YaC(Yv item)addr(n2w 1)v
L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body).
Qed.
Lemma Yd87(s t:state 64 F)addr :
mapped s ->Lyt s ->Yau s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->
Yau t.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).

assert(Le:Yau ent)by exact(Yb8 s ent En Links).
apply(Yb8 fin t Exit).
exact(Ydg8 bs pl rows count bo arr tx log buf extra ent fin false row(Yv item)addr(n2w 1)v
L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body).
Qed.
Local Abbreviation opt := (Yh guestFn_get_account_optional).
Local Abbreviation owns_words s t := (forall b len a,extra b len ->YA b len a ->memory t a=memory s a).


Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Theorem Yhyk(s t:state 64 F)addr rv :
mapped s ->Lyt s ->scan s ->Yau s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->Yau u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Lyt v /\scan v /\Yau v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Lyt t /\scan t /\Yau t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>Lyt u /\scan u /\Yau u)
_ _ _ s t addr rv M(conj L(conj C Links))Q Addr _ Run).
- intros u v Frame(Lu & Cu & W);split.
+ change(Lyt(Yl v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(Yb8 u v Frame W).
- intros u v key Mu(Lu & Cu & W)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(Yd87 u v key Mu Lu W K Covered Mark))).
- intros u v key r Mu(Lu & Cu & W)Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(Yd85 u v key r Mu Lu W K Covered Mark))).
- intros u v r Here(Lu & Cu & W)Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End QgD.

Module Q81.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Theorem YU5 {F}(s t:state 64 F)bs tx msg fence first hp stop owns log:
YZ s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
owns log YH ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
YwP s t hp log ->YZ t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span Before After Own BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
assert(Keep:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r & b & n & I & Seg & Cell)]]];apply Write;unfold YA in *;try lia.
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b n Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)log YH b n Own Seg)as Ext;unfold YS in Ext;lia. }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End Q81.

Module QchP.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QhX.
Definition Ye3E {F}(s:state 64 F)bs tx msg owns dst size:=
forall hp os fs warm,Yo s hp ->
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->
List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((os++fs)++warm) ->
forall r,List.In r((os++fs)++warm) ->forall b len,YV r b len ->YS dst size b len.

Definition YdSI {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size:=
YSj s bs pl rows n bo arr tx log buf ws dir floor packet bytes
(fun h parts records zones=>Ycr parts records zones packet bytes /\
(forall b len,Yea s h dir parts records zones b len ->YS b len dst size) /\
(forall index,FLOOKUP(globals s)(Yae false)=Some(ValWord(Qar.Yv index)) ->
Yay s h index ->(forall b len,YV index b len ->YS b len packet bytes) ->
forall b len,YV index b len ->YS b len dst size)).
Theorem YfqO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra:
mapped s ->YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->YZ s bs tx msg fence first owns ->
Ye3E s bs tx msg owns dst size ->w2n msg+176<=w2n dst ->
(forall h parts records zones index,YcF s h dir parts records zones ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->Yay s h index ->
extra h parts records zones ->
(forall b len,YV index b len ->YS b len packet bytes) ->
Ycr parts records zones packet bytes /\(forall b len,Yea s h dir parts records zones b len ->YS b len dst size) /\
(forall b len,YV index b len ->YS b len dst size)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+size<=w2n a) ->memory t a=memory s a) ->
YdSI t bs pl rows n bo arr tx log buf cell dir floor packet bytes dst size.
Proof.
intros M(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Layout & IndexAway)
Ptr Stop Grow Tables Own Packet Arrange Accounts K Dom Byte Write.
destruct(Arrange h parts records zones index Dir Name Ready Layout IndexAway)as(Registered & DirAway & IndexDst).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
destruct Tables as(hh & os & fs & ws & Hh & Al & Max & Before & TxEnd & Fence & Msg & FF & _ & _ & Bo & Tx & Warm & Gr & ND & Bounds).
change(Yo s hh)in Hh;unfold Yo in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(Full:forall r,List.In r(os++fs) ->Ybb s hp r /\Yat owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(Yg8 s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply(proj1(Full r(in_or_app _ _ _(or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply(proj1(Full r(in_or_app _ _ _(or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
pose proof(Own hp old fresh ws Ptr B T Warm Gr r(in_or_app _ _ _(or_introl I))b len Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(Yun s hp dir parts records zones floor Cat Floor b len Piece).
destruct(YmL s hp dir parts records zones Dir b len Piece)as(_ & _ & End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(IndexDst b len Seg)as Far;destruct(Yc1 s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[|exact IndexAway];split;[exact Registered|split].
++ intros b len Piece;apply DirAway;exact(YvN s t hp top dir parts parts records zones Dir Parts b len Piece).
++ intros r Named Post _ b len Seg;rewrite K,Name in Named;unfold ValWord in Named.
assert(Eq:r=index)by(apply(Ya6 t top top r index(YaO _ _ _ Post)(YaO _ _ _ Ix));congruence).
subst r;exact(IndexDst b len Seg).
Qed.
Theorem YhDf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra:
mapped s ->YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->YZ s bs tx msg fence first owns ->
Ye3E s bs tx msg owns dst size ->w2n msg+176<=w2n dst ->
(forall h parts records zones index,YcF s h dir parts records zones ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->Yay s h index ->
extra h parts records zones ->
(forall b len,YV index b len ->YS b len packet bytes) ->
Ycr parts records zones packet bytes /\(forall b len,Yea s h dir parts records zones b len ->YS b len dst size) /\
(forall b len,YV index b len ->YS b len dst size)) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+size<=w2n a) ->memory t a=memory s a) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Stop Grow Tables Rows Msg Arrange Accounts K Dom Byte Outside.
destruct(YfqO s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes dst size extra
M Catalog H Stop Grow Tables Rows Msg Arrange Accounts K Dom Byte Outside)
as(h & parts & records & zones & old & fresh & index & End & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Registered & _) & IX).
exists h,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact(conj Registered IX).
Qed.
End QchP.

Module Q4L.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QhX.
Import QchP.
Theorem YdKw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:
mapped s ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->YZ s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Top Grow Tables Own Room Accounts Index Dom Byte Write.
refine(YhDf s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes packet bytes
(fun _ parts records zones=>Ycr parts records zones packet bytes)
M Catalog H Top Grow Tables _ Room _ Accounts Index Dom Byte Write).
- intros h os fs warm Hp B T W Gr r I b len Seg;exact(proj2(proj1 Gr r I)packet bytes b len Own Seg).
- intros h parts records zones idx D Name Ready Registered Away;split;[exact Registered|split;[|exact Away]].
destruct Registered as(Cover & Rows & Zones);destruct D as(_ & _ & _ & _ & _ & Cat).
exact(YA7 s h dir parts records zones packet bytes Cat Cover Rows Zones).
Qed.



Import QalP Ql8 Q9b Qbwj Qaq QcP QaA Qsw Qas QEJ ProtectedGlobal Qah Qa2 Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QmF QaR Qv9 QatL.
Theorem Yd6d {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns bytes:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns packet bytes ->96<=bytes ->
mapped s ->Ya s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
YZ s bs tx msg fence first owns ->
YlH s bs pl rows n bo arr tx log buf cell directory floor packet bytes ->
evaluate(Yku,s)=(Some(panSem.Return rv),t) ->
YZ t bs tx msg fence first owns /\
YlH t bs pl rows n bo arr tx log buf cell directory floor packet bytes /\forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Cover Owned End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 5)Yku(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(YafY s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in * by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YbxO s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(YdKw s t bs pl rows n bo arr tx log buf cell directory floor hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End Q4L.

Module QcU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qbo QsS Q4L QaR QhX Qv9 QbM QQ QN QT QhH QEJ QP4 QeG Qap QZ QbF Qaq.
Open Scope N_scope.

Definition Ybr {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes :=
YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet bytes.

Theorem YgJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:
mapped s ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->w2n msg+176<=w2n packet ->table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Group & Catalog)Owned Room[H Top Al Size BG TG Dom Byte Older]Accounts Index.
split.
- exact(YEO s t bs tx msg fence first hp top owns Group H Top Al Size BG TG Dom Byte Older).
- exact(YdKw s t bs pl rows n bo arr tx log buf ws dir floor hp top msg fence first owns packet bytes
M Catalog H Top(proj1 Size)Group Owned Room Accounts Index Dom Byte(fun a bound _=>Older a bound)).
Qed.

Theorem YkEh {F}(s t:state 64 F)child rec rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YG child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YjC s child ->
Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Empty Ev Cur Record Floor Gap Quiet Init Owned Room Run.
pose proof(proj1 Init)as(hp & old & fresh & warm & H & A & High & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(Y8F s t child rec rv hp YqA handler_catalog_keys ltac:(cbn;tauto)
M Empty Ev Cur Record Floor Gap Quiet H A High Run)as(Frame & Keys).
split.
- refine(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Init Owned Room Frame _ _);
apply Keys;cbn;tauto.
- intros b len a Region[_ Bound];pose proof(proj2(proj2(Fits b len Region)));apply(table_older_words _ _ _ _ Frame);lia.
Qed.
End QcU.

Module Qac2.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QasK QeU Qc4 QgC QiI QdJ Qas.
Import QdU Qge QaD.
Theorem Yegt {F}(s t:state 64 F)hp top directory segments records zones floor log:
mapped s ->YcF s hp directory segments records zones ->
Yvr directory records zones floor ->w2n log+YH<=floor ->
Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
YwP s t hp log ->YcF t top directory segments records zones.
Proof.
intros M Dir Floor Journal Ptr Grow Dom Byte Key Frame.
refine(YoN s t hp top directory segments segments records zones Dir M Dom Byte Ptr Grow(or_introl eq_refl)Key _).
pose proof Dir as(_ & _ & _ & _ & _ & Cat).
intros b len Piece a Cell.
pose proof(Yun s hp directory segments records zones floor Cat Floor b len Piece)as Above.
pose proof(YmL s hp directory segments records zones Dir b len Piece)as(_ & _ & End).
unfold YA in Cell;apply Frame;lia.
Qed.
End Qac2.

Module QasT.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import Q18 Qdl QXn Qf8 Qa6 Qba QayO.
Lemma YcAr {F}(s t:state 64 F)bs tx msg fence first owns p len:
YZ s bs tx msg fence first owns ->owns p 64 ->len<=64 ->w2n p+len<=w2n tx ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
YnK s t tx.
Proof.
intros(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & _ & _ & _ & Rows & _ & Group & _)Own Size Low Write.
split;[unfold Yj;apply Write;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|].
intros aw Slot off I;set(spec:=Build_record_table 16 20 24 32).
destruct(Ybg s tx _ _ spec Rows ltac:(right;left;reflexivity))as(xs & q & ys & Eq & (_ & Field) & Width & Str).
change(Yj s tx 16=Word(Yv q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Member)as((Base & W & Wide & Live) & Apart).
assert(Seg:YV q(Yv q)88)by(left;auto).
pose proof(Ycu s hp _ _ _ _ Live Base Wide _ _ Seg)as(_ & _ & End).
unfold Yj;apply Write;assert(off+8<=88)by(cbn in I;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(Apart p 64 _ _ Own Seg);[right|left];lia.
Qed.
End QasT.

Module Qavv.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QhX QzI.
Theorem YkXo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top packet bytes:
mapped s ->YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n hp) ->
Yo s hp ->Yo t top ->w2n hp+24<=w2n top ->w2n hp<=w2n packet ->w2n packet+bytes<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog H Stop Grow Inside Fit Dom Byte Global Name Keep.
pose proof(YhOm s bs pl rows n bo arr tx log buf cell dir floor(w2n hp)packet bytes Catalog Inside)as Pre.
unfold YlH.
eapply(Yddf s t bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>forall b len,Yea s h dir parts records zones b len ->YS b len packet bytes));[exact Pre|exact Dom|exact Byte|exact Global|].
intros h parts records zones old fresh Dir Regions Rows Group Sep Away.
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(YkCA s t hp top dir parts records zones packet bytes Dir M Dom Byte Stop Grow Inside Fit Name
ltac:(intros b len P a[L U];apply Keep;pose proof(YmL s hp dir parts records zones Dir b len P);lia))as(Post & Region).
exists top,(YoK parts hp top),records,zones;split;[lia|split].
- unfold YoA;split;[intros;now left|split;[intros;now left|intros b len Witness;now left]].
- split;[exact Post|split;[|exact Region]].
intros b len a((q & cap & Known & Lower & Upper) & _) [L U];apply Keep;pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia.
Qed.
End Qavv.

Module QahH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC QaA Qsw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qavv QhX Qv9 QaR QlH Qad.
Lemma YaeV {F}(s en:state 64 F)packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns:
mapped s ->YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) ->
YZ en bs tx msg fence first(Yag owns packet stop) /\
YlH en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet).
Proof.
intros M Tables Catalog Layout Span96 Keys.
destruct Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YaKa s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
split;[apply YAW;exact Reservation|].
eapply(YkXo s en bs pl rows n bo arr tx log buf cell dir floor packet stop packet(w2n stop-w2n packet)M _ Heap Top ltac:(lia) (N.le_refl _)ltac:(lia)Dom Byte
(Keys _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (Keys _(or_intror(or_intror(or_introl eq_refl))))Keep).
Unshelve.
pose proof(Ye5D s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)Catalog)
as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
unfold Yo in H,Heap;rewrite Heap in H;injection H as <-.
exists packet,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(Yafo s packet dir parts records zones(w2n packet)Dir(N.le_refl _)).
Qed.
End QahH.

Module Qic.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC QaA Qsw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Lemma YfV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
Yl t=Yl s ->
YZ s bs tx msg fence first owns /\YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YZ t bs tx msg fence first owns /\YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros Frame[Tables(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX)].
assert(Move:forall h reg rs,YcS s h reg rs ->YcS t h reg rs).
{ intros h reg rs G;eapply Yki;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try exact(Yty s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End Qic.

Module QUI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC QaA Qsw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qavv QhX Qv9 QaR QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Lemma Yq8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
Yl t=Yl s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Frame[Tables(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)].
assert(Move:forall h reg rs,YcS s h reg rs ->YcS t h reg rs).
{ intros h reg rs G;eapply Yki;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- _ /\ YzQ _ _ _ _ _ _ =>
split;[exact Packet|eapply Ya2S;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(Yty s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(Yl t));rewrite Frame;assumption end end.
Qed.
End QUI.

Module QaxT.
Import Base.
Import panSem.
Import QY QaI Qa9 QbW QaG Qar QaO Qad QaT.

Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:
List.Forall2 P xs ys ->List.In x xs ->
exists i y,List.nth_error xs i=Some x /\List.nth_error ys i=Some y /\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros[<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i & y & Left & Right & Good);exists(S i),y;auto.
Qed.

Theorem Ya84 {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp spec peer chosen other:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->List.In spec tx_rows ->List.In peer tx_rows ->spec<>peer ->
Yj s tx(record_offset spec)=Word(Yv chosen) ->Ybb s hp chosen ->
Yj s tx(record_offset peer)=Word(Yv other) ->Ybb s hp other ->
Yat(YV other)chosen.
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & Unique & _)
Heap Member Peer Distinct Field Ready Cell Row.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
set(members:=(old++fresh)++warm)in *.
assert(Chosen:forall tag row i r,List.nth_error fresh i=Some row ->
YaP s tx tag row ->Ybb s hp r ->
Yj s tx(record_offset tag)=Word(Yv r) ->row=r /\List.In row members).
{ intros tag row i r At((_ & Bound) & _ & _)Good WordAt.
assert(InRow:List.In row members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact At. }
split;[|exact InRow].
apply(Ya6 s hp hp row r(proj1(proj1 Group row InRow))Good).
rewrite WordAt in Bound;now injection Bound. }
destruct(row_at_index _ _ _ spec Tx Member)as(i & selected & AtSpec & AtSel & Binding).
destruct(row_at_index _ _ _ peer Tx Peer)as(j & kept & AtPeer & AtKept & Other).
destruct(Chosen spec selected i chosen AtSel Binding Ready Field)as(-> & InSel).
destruct(Chosen peer kept j other AtKept Other Row Cell)as(-> & InOther).
apply(proj2 Group chosen other InSel InOther);intro Equal.
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique;apply NoDup_app_remove_l in Unique.
assert(AtChosen:List.nth_error(map Yv fresh)i=Some(Yv chosen)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtOther:List.nth_error(map Yv fresh)j=Some(Yv other)).
{ rewrite List.nth_error_map,AtKept;reflexivity. }
assert(InRange:(i<length(map Yv fresh))%nat).
{ apply List.nth_error_Some;rewrite AtChosen;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)Unique i j InRange);congruence).
subst j;rewrite AtSpec in AtPeer;injection AtPeer as ->;contradiction.
Qed.
End QaxT.

Module QON.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Local Abbreviation setter := (Yh guestFn_htab_set).
Lemma block_set_keeps_records:forallb(fun key=>forallb(entry_ok key YaSq)(functions guestAst) &&
keeps_key key YaSq setter)[strlit "bs";strlit "ts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YA5 {F}(s t:state 64 F)rv: mapped s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->
forall key,List.In key[strlit "bs";strlit "ts";Yae false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros M Run key I;pose proof((proj1(forallb_forall _ _))block_set_keeps_records key I)as B;apply Bool.andb_true_iff in B as[E K];exact(Yao _ _ E(_,s)(proj1 M)K _ _ Run). Qed.
Definition Yaqg {F}(s:state 64 F)tx br owns key:=Yb5(record_key_size br)owns key \/
exists tr src,List.In tr tx_rows /\record_key_size br=record_key_size tr /\Yj s tx(record_offset tr)=Word src /\YhJ s src key.

Lemma YbC1 {F}(s:state 64 F)hp tx br owns key small peers dst fresh:
Yaqg s tx br small key ->Yas dst=record_key_size br ->
(forall b len,small b len ->owns b len) ->
List.Forall2(YaP s tx)tx_rows fresh ->
(forall r,List.In r fresh ->List.In r peers /\Ybb s hp r) ->
Yb5(Yas dst)(Ymx owns peers)key.
Proof.
intros[(Fit & Q)|(tr & src & Tin & Sz & Slot & Key)]Width Cover Rows Member.
- rewrite Width;split;[exact Fit|intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(Cover b len R))C)].
- destruct(Ybg s tx _ _ tr Rows Tin)as(pre & r & post & Eq & ((_ & S) & Size & _)).
destruct(Member r ltac:(rewrite Eq;apply in_elt))as(Peer & Ready).
rewrite Slot in S;injection S as EqSrc;subst src.
exact(YezZ s hp owns peers dst r key Ready Peer ltac:(congruence)Key).
Qed.
Theorem Ydko {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->Yj s bs(record_offset br)=Word dst ->
Yaqg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
forall b len x,owns b len ->YA b len x ->memory t x=memory s x.
Proof.
intros BsO TxO FenceO M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _)Bin D Operand ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Ybg s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YawH s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya6 s hp hp q target(YaO s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybb s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YbC1 s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit & Q).
destruct(YbKg s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YA5 s t ret M Run)as Gl.
exists top,(pre++Ydt target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(YSN t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* assert(After:((pre++Ydt target arrays::post)++fresh)++warm=pre++Ydt target arrays::tail)by(unfold tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.


Theorem Ydkp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhJ s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
forall b len x,owns b len ->YA b len x ->memory t x=memory s x.
Proof.
intros owns M Gr Cat Bin Tin Sz D S Row T K V Run.
refine(Ydko s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br dst key value ret owns _ _ _ M Gr Cat Bin D _ T K V Run).
- left;left;left;left;auto.
- left;left;right;auto.
- left;right;auto.
- right;exists tr,src;auto.
Qed.
End QON.

Module QrE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QSd QT9 QcD QbX QaT QaO QdR Qbm QaI Qar Qbx Qbo Qad QZ Qcq QY QU Qac.
Open Scope N_scope.
Definition storage_before {F}(s:state 64 F)(tx fence:word64):=exists tab,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\Yaj s tx 32 tab /\Yd5 s tab /\
w2n tx+72<=w2n tab /\w2n tab+88<=w2n fence.
Lemma YabG {F}(s:state 64 F)tx fence:storage_before s tx fence ->Y02 s.
Proof. intros(tab & T & Slot & R & _);exists tx,tab;auto. Qed.

Theorem YDb {F}(s t:state 64 F)tx fence:
storage_before s tx fence ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->storage_before t tx fence.
Proof.
intros(tab & Ts & (Dom & Field) & Root & Below & End)D G Keep.
exists tab;split;[now rewrite G|split;[split;[now rewrite D|]|split;[|auto]]].
- unfold Yj in *;rewrite Keep;[exact Field|rewrite Yq by(pose proof(w2n_lt fence);lia);lia..].
- unfold Yd5,Yj in *;rewrite Keep;[exact Root|rewrite Yq by(pose proof(w2n_lt fence);lia);lia..].
Qed.

Theorem Yhom {F}(s t:state 64 F)bs pl rows n bo arr tx log builder fence tab:
YaV s bs pl rows n bo arr tx log builder ->Yo s fence ->
w2n tx+72<=w2n tab ->Yhf tx tab s ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n tx<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->storage_before t tx fence.
Proof.
intros(h & os & fs & Hp & _ & _ & _ & _ & _ & Ts & _ & Tx & _ & Gr & _)H Low(Slot & Root)D G K.
pose proof(eq_trans(eq_sym Hp)H)as E;injection E as <-.
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(unfold tx_rows,spec;cbn[List.In];tauto).
destruct(Ybg s tx _ fs spec Tx Member)as(xs & q & ys & Eq & (Dom & Field) & _).
change(Yj s tx 32=Word(Yv q))in Field;rewrite Slot in Field;injection Field as Addr.
assert(In:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Yc1 s h q(Yv q)88(proj1(proj1 Gr q In))ltac:(left;auto))as(_ & Bound).
apply(YDb s t tx h);[|exact D|exact G|exact K].
exists tab;split;[exact Ts|split;[split;[exact Dom|exact Slot]|split;[exact Root|split;[exact Low|]]]].
now rewrite Addr.
Qed.
End QrE.

Module QWm.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import QAH Q2L QbT Qdp.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QON QmF.
Definition YaLk {F}(s:state 64 F)spec dst:=
List.In(record_offset spec)[8;24;40;56] \/
forall hp row,Yo s hp ->Yv row=dst ->
Ybb s hp row ->Yay s hp row.

Theorem YcJB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->YaLk s spec dst ->
Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & _ & CatalogT & _ & Strong & _)Tin Supported D Fit Query ArgD Key Val Run.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & target & post & Fresh & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(Rq:Yay s hp target).
{ destruct Supported as[Offset|AtTarget];[|apply AtTarget;congruence].
destruct(YawH s tx _ _ spec CatalogT Tin)as(q & I & (_ & Slot) & _).
pose proof(Strong q(in_or_app _ _ _(or_intror I))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot))))as Ready.
assert(q=target)by(apply(Ya6 s hp hp q target(YaO s hp q Ready)Rt);congruence).
now subst q. }
assert(Q:forall x,Yct key(Yas target)x ->exists b len,Ymx owns(front++tail)b len /\YA b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b & len & O & Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YbKg s t hp owns front target tail key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yg8 s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YA5 s t ret M Run)as Gl.
exists top,old,(pre++Ydt target arrays::post),warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre target post arrays);rewrite <-Fresh.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(old++(pre++Ydt target arrays::post))++warm=front++Ydt target arrays::tail)by(unfold front,tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem YhOa {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->
Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof. intros Bs Tx Fence Map Runtime Cat In Offset;apply(YcJB s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence Map Runtime Cat In(or_introl Offset)). Qed.
End QWm.

Module QRV.
Import Base.
Import words.
Import panSem.
Import QD6 QWm QbW Qar QaT Qa9 Qa4 QaO QU QY QaI Qbm Qac Qad Qbx Qaq Qcb.
Open Scope N_scope.

Definition YvT:=Build_record_table 16 20 24 32.
Definition YNS {F}(s:state 64 F)tx fence:=
exists row,Yj s tx 16=Word(Yv row) /\Yay s fence row.

Lemma Yhok {F}(s:state 64 F)bs tx fence:
Y7s s bs tx fence ->YNS s tx fence.
Proof.
intros(os & fs & _ & Tx & Ready).
assert(In:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fs _ Tx In)as(pre & row & post & E & (_ & Field) & _).
exists row;split;[exact Field|apply Ready,in_or_app;right;rewrite E;apply in_elt].
Qed.

Lemma YVK {F}(s t:state 64 F)tx fence:
YNS s tx fence ->memaddrs t=memaddrs s ->be t=be s ->
Yj t tx 16=Yj s tx 16 ->
(forall row,Yj s tx 16=Word(Yv row) ->Yay s fence row ->
forall b len a,YV row b len ->YA b len a ->memory t a=memory s a) ->
YNS t tx fence.
Proof.
intros(row & Field & Ready)D B Slot Keep;exists row;split;[now rewrite Slot|].
pose proof(Keep row Field Ready)as Cells;destruct Ready as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t fence fence _ _ _(table_lanes row)_ Live(N.le_refl _)W eq_refl D B Cells).
Qed.

Lemma YfJq {F}(s:state 64 F)tx fence dst:
YNS s tx fence ->Yj s tx 16=Word dst ->
(forall hp,Yo s hp ->w2n fence<=w2n hp) ->
YaLk s YvT dst.
Proof.
intros(row & Field & Ready)Slot Floor;right;intros hp item Ptr Addr Reusable.
assert(E:item=row).
{ apply(Ya6 s hp fence item row Reusable);[apply YaO;exact Ready|congruence]. }
subst item;destruct Ready as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s s fence hp _ _ _(table_lanes row)_ Live(Floor hp Ptr)W eq_refl eq_refl eq_refl).
intros;reflexivity.
Qed.
End QRV.

Module QbCU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.

Import QON QrE QcD Qac0.
Import pan_commonProps.
Theorem YbW9 {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool)row dst key value ret peer j kept prior:
YZ s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
List.nth_error tx_rows j=Some peer ->(if in_block then True else row<>peer) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->
Yj s tx(record_offset peer)=Word(Yv kept) ->Ybb s prior kept ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall b len a,YV kept b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Member Index Different Slot Field Kept M T K V Run.
destruct(Ybg s tx _ fresh peer Tx(List.nth_error_In _ _ Index))as(xs & q & ys & Eq & (_ & Sl) & _ & Str).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Same:q=kept).
{ apply(Ya6 s hp prior q kept(proj1(proj1 Gr q Iq))Kept);congruence. }
subst kept.
assert(Selected:exists target,List.In target((old++fresh)++warm) /\Yv target=dst /\table_stride target=record_stride row).
{ destruct in_block.
- destruct(Ybg s bs _ old row Block Member)as(pre & target & post & Eq0 & (_ & Cell) & _ & Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;left;rewrite Eq0;apply in_elt|auto].
- destruct(Ybg s tx _ fresh row Tx Member)as(pre & target & post & Eq0 & (_ & Cell) & _ & Size).
rewrite Slot in Cell;injection Cell as E;exists target;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq0;apply in_elt|auto]. }
assert(Distinct:dst<>Yv q).
{ rewrite map_app in ND;apply NoDup_app_remove_r in ND.
destruct in_block.
- destruct(Ybg s bs _ old row Block Member)as(pre & target & post & Old & (_ & Cell) & _).
rewrite Slot in Cell;injection Cell as ->;rewrite Old,<-app_assoc,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv target)ND).
rewrite <-map_app,Same;apply in_map;apply in_or_app;right;apply in_or_app;right;rewrite Eq;apply in_elt.
- destruct(List.In_nth_error _ _ Member)as(i & I).

destruct(YCD _ _ _ i row Tx I)as(u & U & (_ & Su) & _).
destruct(YCD _ _ _ j peer Tx Index)as(v & Vv & (_ & Sv) & _).
rewrite Slot in Su;rewrite Field in Sv;injection Su as ->;injection Sv as ->.
rewrite map_app in ND;apply NoDup_app_remove_l in ND;intro Same.
assert(E:i=j).
{ apply(proj1(List.NoDup_nth_error _)ND i j).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,Vv;cbn;congruence. }
subst i;rewrite Index in I;injection I as <-;apply Different;reflexivity. }
destruct Selected as(target & It & <- & Size).
pose proof(proj1(proj1 Gr target It))as Rt;pose proof(proj1(proj1 Gr q Iq))as Rq.

intros b len a Seg Cell.
destruct Rq as(Base & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Wide _ _ Seg)as(L & Len & Hi).
exact(YjU s t hp target key value ret Rt Ptr Max M T K V Run b len a L Len Hi
(proj1(YeZ _ _)(proj2 Gr target q It Iq Distinct)_ _ Seg)Cell).
Qed.

Import QRV Qcb QlC.
Theorem YiiS {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
(if in_block then True else row<>YvT) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YNS s tx fence ->Yj t tx 16=Yj s tx 16 ->
YNS t tx fence.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YVK s t tx fence Seed D B Field);intros item Cell Ready.
exact(YbW9 s t bs tx msg fence first owns in_block row dst key value ret
YvT 1%nat item fence R Member eq_refl Diff Slot Cell
(YaO s fence item Ready)M T K V Run).
Qed.

Theorem YhVy {F}(s t:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->YNS s tx fence ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
YNS t tx fence.
Proof.
intros(h & os & fs & ws & Hp & _ & _ & Bt & Tf & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _)Own Seed D B Keep.
apply(YVK s t tx fence Seed D B).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(Ya6 s h fence q r Rq(YaO s fence r Ready)).
change(Yj s tx 16=Word(Yv q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Yc1 s fence r b len Ready Seg)as(L & H).
unfold YS in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in *;lia.
Qed.
End QbCU.

Module QBS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.

Import QON QrE QcD Qac0.
Import pan_commonProps.
Import QRV QbCU QD6 QcP Qbo.
Definition YuE {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\YNS s tx fence.

Lemma YbWZ {F}(s t:state 64 F)bs tx msg fence first owns:
YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
YuE s tx fence ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a) ->
YuE t tx fence.
Proof.
intros R Own(S & A)D B G Keep;split.
- pose proof R as(h & os & fs & ws & _ & _ & _ & H & _).
apply(YDb s t tx fence S D G);intros;apply Keep;lia.
- exact(YhVy s t bs tx msg fence first owns R Own A D B Keep).
Qed.

Lemma YaUn {F}(site route:state 64 F)ls tx msg bs fence first packet stop owns:
storage_before site tx fence ->Y7s site bs tx fence ->
YaR site bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame(set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
YuE route tx fence.
Proof.
intros S Cold Own Prefix Frame Room;pose proof Own as(h & os & fs & ws & _ & _ & _ & _ & _ & MF & _).
destruct Frame as[H T A Span BG TG Dom Byte Keep].
refine(YbWZ site route bs tx msg fence first owns
(YAW site bs tx msg fence first owns Own)Prefix
(conj S(Yhok site bs tx fence Cold))Dom Byte TG _).
intros a L Bound;apply Keep;lia.
Qed.

Lemma YcMU {F}(s t:state 64 F)bs tx msg fence first owns h top:
YZ s bs tx msg fence first owns ->YuE s tx fence ->
table_heap_frame s t h top ->YuE t tx fence.
Proof.
intros(h0 & os & fs & ws & Ptr & _ & _ & _ & TxFit & MF & FF & FH & _) (Storage & Account)
[H T A Span BG TG Dom Byte Keep].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- apply(YDb s t tx fence Storage Dom TG);intros;apply Keep;lia.
- apply(YVK s t tx fence Account Dom Byte).
+ unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
+ intros row Field Ready b len a Seg[Lo Hi];apply Keep;destruct(Yc1 s fence row b len Ready Seg);lia.
Qed.
End QBS.

Module QVL.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QTK Qagt Quo QajD QzI QlH QUj.
Import Qe2 Qc9 Qx1 Qg7 Q2K Qda Qdp.
Lemma Yi88 {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len:
(forall p n,YRO s hp tab size stride parts p n ->w2n p+n<=w2n b) ->
Ym3 s hp tab size stride parts(fun _ p=>records p) ->
Ym3 s hp tab size stride(Y8C parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yj s tab 80=Word(n2w cap) ->
Yvl parts tab stride ks ns ord cap ->Yvl(Y8C parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(High:w2n ord+(cap+1)*8<=w2n b).
{ apply Ceiling;exists ks,ns,ord,pos,cap;split;[exact Layout|split;[exact End|split;[exact Min|split;[exact Installed|split;[exact Apart|right;right;right;auto]]]]]. }
destruct Layout as((Lo & Nodes & Order) & Keys & Rel & _);unfold Ynz;repeat split;right;lia. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.

Theorem YeTQ {F}(s:state 64 F)hp tab parts records zones fence bytes:
YcF s hp tab parts records zones ->
(forall p n,Yea s hp tab parts records zones p n ->w2n p+n<=w2n fence) ->
(forall ad k p n,records ad ->zones ad k p n ->w2n p+n<=w2n fence) ->
88<=w2n fence ->24<=bytes ->w2n fence+bytes<=w2n hp ->
let more:=Y8C parts fence bytes in
YcF s hp tab more records zones /\Ycr more records zones fence bytes.
Proof.
intros(H & Name & Base & Bounds & Index & Lists)Reads Zones Lo Wide End more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+ intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+ split;[exact(Yi88 s hp tab 20 24 parts records fence bytes(fun p n P=>Reads p n(or_introl P))Index)|].
refine(YaF2 s s hp hp parts more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
* intros q n Q;exact(proj2(proj2(Bounds q n Q))).
* intros q n x Q Cell;reflexivity.
- split;[exists fence,bytes;split;[right;auto|lia]|split].
+ intros ad I;left;exact(Reads ad 40(or_intror(or_introl(conj I eq_refl)))).
+ intros ad k p n I Z;left;exact(Zones ad k p n I Z).
Qed.
End QVL.

Module QF9.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QVL QbA QqU Qes Qc9 Qe0 Qd2 Qa9 Qpv Qayn QUj QTK.
Lemma Ybwp parts records zones p n q size:
Ycr parts records zones p n ->w2n p<=w2n q ->w2n q+size<=w2n p+n ->
Ycr parts records zones q size.
Proof.
intros((b & cap & Known & Lower & Upper) & Recs & Lists)L U.
split;[exists b,cap;split;[exact Known|lia]|split].
- intros ad I;destruct(Recs ad I);unfold YS in *;lia.
- intros ad k base len I R;destruct(Lists ad k base len I R);unfold YS in *;lia.
Qed.
Lemma YqX {F}(s:state 64 F)hp r b n:
Ybb s hp r ->YV r b n ->w2n(Yv r)<=w2n b.
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _).
destruct Layout as((Lo & Nodes & Ord) & Keys & Rel & _);intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma YH9 {F}(s:state 64 F)msg warm:
List.Forall2(YaP s msg)message_access_rows warm ->
w2n msg+176<=w2n(Y8(memory s)msg 152) ->
w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->
forall r,List.In r warm ->w2n msg+176<=w2n(Yv r).
Proof.
intros W A B;inversion W as[|a r aa rs R Tail];subst.
inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_ & R) & _);destruct Q as((_ & Q) & _).
change(Yj s msg 152=Word(Yv r))in R;change(Yj s msg 160=Word(Yv q))in Q.
unfold Y8 in A,B;unfold Yj in R,Q;rewrite R in A,B;rewrite Q in B;cbn in A,B.
intros x[<-|[<-|[]]];lia.
Qed.
Theorem Yhnu {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:
YZ s bs tx msg fence first owns ->Yo s hp ->
Ycr parts records zones fence(w2n hp-w2n fence) ->
w2n msg+176<=w2n(Y8(memory s)msg 152) ->
w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->
YzQ s hp parts records zones msg.
Proof.
intros(h & os & fs & ws & H & Al & High & Bs & Tx & Low & M & End & Bg & Tg & Rows & Tr & Warm & Gr & _)Ptr Slab A B.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
split;[apply(Ybwp _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(Ybwp _ _ _ _ _ _ _ Slab).
- pose proof(YH9 s msg ws Warm A B r I);pose proof(YqX s hp r p n Ready Seg);lia.
- destruct Ready as(Base & Width & Wide & Live);pose proof(Ycu s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
End QF9.

Module Qfn.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qar QbA Qv9 QaR QF9 QlH QbM Qbx Qa9 Qaq QaA QaG QaL QbW Qc9 Qae QU QbI Qbm QaI.
Open Scope N_scope.
Definition YbA {F}(s:state 64 F)msg:Prop:=
forall hp index,Yo s hp ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
Yay s hp index ->forall b len,YV index b len ->
YS b len msg 176 /\forall warm r p k,List.Forall2(YaP s msg)message_access_rows warm ->
List.In r warm ->Ybb s hp r ->YV r p k ->YS b len p k.
Theorem Yep5 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns:
YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
YZ s bs tx msg fence first owns ->
w2n msg+176<=w2n(Y8(memory s)msg 152) ->
w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->
YbA s msg.
Proof.
intros(h & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & Fence & _)A B hp index Ptr Nm Ri b len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(YH9 s msg warm Warm A B r In).
pose proof(YqX s _ r p k R Piece);lia.
Qed.
End Qfn.

Module Qagv.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qar QbA Qv9 QaR QF9 QlH QbM Qbx Qa9 Qaq QaA QaG QaL QbW Qc9 Qae QU QbI Qbm QaI.
Open Scope N_scope.
Import Qfn QLj Qcb Qar QbW.
Lemma YhOc {F}(s:state 64 F)msg hp h warm other r:
List.Forall2(YaP s msg)message_access_rows warm ->
List.Forall2(YaP s msg)message_access_rows other ->
(forall q,List.In q warm ->Ybb s hp q) ->
List.In r other ->Ybb s h r ->List.In r warm.
Proof.
intros B T R I Live;pose proof(in_map Yv other r I)as Item.
rewrite <-(YcgQ s msg _ _ T),(YcgQ s msg _ _ B)in Item.
apply in_map_iff in Item as(q & Eq & J).
assert(q=r)by(exact(Ya6 s hp h q r(R q J)Live Eq));now subst.
Qed.
Theorem Ydz5 {F}(s:state 64 F)msg hp index warm:
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
Yay s hp index ->List.Forall2(YaP s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybb s hp r) ->
(forall b k,YV index b k ->YS b k msg 176 /\
forall r p n,List.In r warm ->YV r p n ->YS b k p n) ->
YbA s msg.
Proof.
intros Name Ready Warm R Apart h ix H N I b k Seg.
assert(ix=index)by(apply(Ya6 s h hp ix index(YaO s h ix I)(YaO s hp index Ready));rewrite Name in N;now injection N).
subst ix;destruct(Apart b k Seg)as(M & W);split;[exact M|].
intros rs r p n B In Live S;exact(W r p n(YhOc s msg hp h warm rs r Warm B R In Live)S).
Qed.
End Qagv.

Module QaIn.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qad Qar QbA Qv9 QaR QF9 QlH QbM Qbx Qa9 Qaq QaA QaG QaL QbW Qc9 Qae QU QbI Qbm QaI.
Open Scope N_scope.
Import Qfn QLj Qcb Qar QbW.
Import Qagv Qa4 QaL Qbf QbT.
Lemma Ya8g {F}(s:state 64 F)(hp:word 64)top r q b k:
Yay s top q ->Yv q=Yv r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
YV q b k ->YV r b k \/w2n hp<=w2n b.
Proof.
intros(_ & _ & _ & Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min & Ak & An & Ao & End & Shape).
assert(L:exists pos,YdP s(Yv q)(array_keys(table_arrays_at q))(array_nodes(table_arrays_at q))(array_order(table_arrays_at q))pos(Yas q)(table_stride q)(YcT(table_arrays_at q))).
{ destruct Shape as[(Lay & _)|(p & n & ((Lay & _) & _) & _)];eauto. }
destruct L as(pos & (F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Theorem YezN {F}(s t:state 64 F)msg hp top old index warm:
YbA s msg ->Yo s hp ->w2n msg+176<=w2n hp ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv old)) ->Yay s hp old ->
FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv index)) ->Yay t top index ->
Yv index=Yv old ->(index=old \/w2n hp<=w2n(array_keys(table_arrays_at index))) ->
List.Forall2(YaP s msg)message_access_rows warm ->List.Forall2(YaP t msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybb s hp r) ->(forall r,List.In r warm ->Ybb t top r) ->
YbA t msg.
Proof.
intros Before Ptr Limit Nm R Nt Rt Addr Origin Ws Wt Ready Now.
apply(Ydz5 t msg top index warm Nt Rt Wt Now).
intros b k Seg;destruct(Ya8g t hp top old index b k Rt Addr Origin Seg)as[Old|New].
- destruct(Before hp old Ptr Nm R b k Old)as(M & Groups);split;[exact M|intros r p n I S;exact(Groups warm r p n Ws I(Ready r I)S)].
- split;[right;lia|intros r p n I S;right].
destruct(Ready r I)as(L & W & Wide & Live);destruct(Ycu s hp _ _ _ _ Live L Wide p n S);lia.
Qed.
End QaIn.

Module Qm9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbf QaR Qes Qfn QaIn Qar Qaq Qbo Qad Qbx Qa9 QqU Qc4 Qd2 QdJ QiI QOr Qk2 Qab QZ QQ QG QU QaG Qbm QaI Qae Qa4 QmF QjO QbM QY QbW QaA Qcq Qbn QaT QcV Qbb QaO QbI QaL QlH QdU.
Open Scope N_scope.

Theorem Yad5 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YbA s msg ->owns fence(w2n first-w2n fence) ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\YbA t msg.
Proof.
intros OffBound NotAA NotAK M(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)Is Region H Stop Al Span G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as <-.
destruct Tables as(h & os0 & fs0 & ws0 & Ptr & A & Max & Bl & Tr & Fence & Msg & Top & Bs & Ts & Block & Tx & Warm & Gr & ND & Fits).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,YS b k msg 176 ->YA b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S[L U]E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Avoid).
destruct(Ycu s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold YS;lia|exact C]]. }
assert(BoEq:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact B].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Before;lia]|exact T].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(YaP t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->YaP s msg row item ->YaP t msg row item).
{ intros row item[<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold Yj;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite Yq by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,Yq in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:YcS t top owns((old++fresh)++ws0)).
{ apply(Yki s t hp top _ _ Gr(proj1 Span)Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
assert(Full:YZ t bs tx msg fence first owns).
{ exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by(cbn;tauto);assumption. }
assert(Dt:YcF t top dir parts records zones).
{ eapply(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a C;destruct(YmL s hp dir parts records zones Dir b k Piece)as(_ & _ & End).
destruct(proj1 Heat)as(Cover & Rows & Zones).
apply Keep;[destruct C;lia|refine(Away b k a _ C);exact(YA7 s hp dir parts records zones msg 176
(proj2(proj2(proj2(proj2(proj2 Dir)))))Cover Rows Zones b k Piece)]. }
assert(Move:forall r,Yay s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->Yay t top r).
{ intros r(Base & W & Wide & Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:Yay t top index).
{ apply(Move index Ready);intros b k a S C;pose proof(Yc1 s hp index b k Ready S).
apply Keep;[destruct C;lia|exact(Away b k a(proj1(Is hp index H Name Ready b k S))C)]. }
assert(IName:FLOOKUP(globals t)(Yae false)=Some(ValWord(Yv index)))by(rewrite G by(cbn;tauto);exact Name).
split;[|exact(YezN s t msg hp top index index ws0 Is H ltac:(lia)Name Ready IName Ix eq_refl(or_introl eq_refl)
Warm Wt(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))(fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))) ].
assert(HeatT:YzQ t top parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split;[exact Wt|]].
intros r I;split;[exact(proj1(proj1 Gt r(in_or_app _ _ _(or_intror I))))|].
exact(YaiY s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- eapply Yki;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i & Field & Slot)];[now left|right;exists i;split;[exact Field|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Before.
unfold YA;assert(i+8<=72)by(cbn in Field;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exact(conj Packet HeatT).
Qed.

Theorem YHT {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
YbA s msg ->owns fence(w2n first-w2n fence) ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\YbA t msg.
Proof.
apply(Yad5 s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp top 48);lia.
Qed.


Lemma Yyt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owns fence(w2n first-w2n fence) ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\YbA s msg ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\YbA t msg.
Proof.
intros M Mem G Dom Byte Owned(Scan & Ix).
pose proof(proj1 Scan)as(hp & old & fresh & warm & Ptr & Al & Max & _).
assert(Top:Yo t hp)by(unfold Yo;now rewrite G).
exact(YHT s t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
M Scan Ix Owned Ptr Top Al(conj(N.le_refl _)Max) (fun key _=>f_equal(fun g=>FLOOKUP g key)G)Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qm9.

Module QaEa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=YbO.
Local Abbreviation heap_bound s:=(forall hp,Yo s hp ->w2n hp<=w2n Yy).

Import Qmb Qac QL8 QWl QKz.
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu QjN Qci Qbu Qde.
Import Qwk Qly.
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).
Local Abbreviation tables:=(Ybvk bo arr pl rows n bs cells).
Local Abbreviation layout:=(fun s:state 64 F=>inv s /\YpD s bs bo arr).










End Stages.
End QaEa.

Module QZN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import Qby.
Import QZk QbGd Qrk.
Theorem Yhfg {F}(en t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor oldidx idx:
system_builder_geometry en bs tx arr buf floor ->
YEB en bo arr oldidx ->
FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
(forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->
YnG t bo(w2n arr+128)[(56,arr);(64,idx)] ->
YazS t pl rows n bs ->
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->
YbO t bo arr pl rows n bs cell.
Proof.
intros[Buf Order KeyEnd Base Align High Floor]
(h & key & l & owner & old & H & K & L & Cap & Low & Before & End & Gap & Out & Read)
Key Bs J Keys Fields Payload Group Scan.
rewrite Key in K;injection K as <-;rewrite J in L;injection L as <-.
destruct Read as(B & _ & Sponge & _ & _ & Apart & _);rewrite Bs in B;injection B as <-.
assert(CurJ:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite Keys by(cbn[List.In];tauto);exact J).
assert(CurBuf:FLOOKUP(globals t)(strlit "bal_key_buf")=Some(ValWord buf))by(rewrite Keys by(cbn[List.In];tauto);exact Buf).
refine(Yg11 t bs pl rows n bo arr tx log buf cell directory floor Group Scan Payload _ CurJ CurBuf Align Base High Floor KeyEnd).
pose proof Group as(hp & os & fs & Hp & _).
destruct(Yd8u t bs pl rows n bo arr tx log buf hp Group Hp Sponge Apart)as(tab & R).
exists idx,hp,(YE bs),log,bs,tab.
split;[exact Hp|split;[rewrite Keys by(now left);exact Key|split;[exact CurJ|split]]].
- rewrite Keys by(cbn[List.In];tauto);exact Cap.
- exact(conj Low(conj Before(conj End(conj Gap(conj Fields R))))).
Qed.
End QZN.

Module QchQ.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import Qby.
Import QZk QbGd Qrk.
Import QZN Qew Qba Qb4 Qah.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YfcB k:=if bool_decide(k=strlit "bal_key_buf")then YgW else Ydm.
Example system_catalog_key_checks:
forallb(fun k=>forallb(Qah.entry_ok k(YfcB k))(functions guestAst) &&
keeps_key k(YfcB k)body)
[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yluj {F}(en t:state 64 F)rv:
code en=Yi ->evaluate(body,en)=(Some(panSem.Return rv),t) ->
forall k,List.In k[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"] ->
FLOOKUP(globals t)k=FLOOKUP(globals en)k.
Proof.
intros C Run k In;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k In)as Ch.
apply Bool.andb_true_iff in Ch as[Closed Good];exact(Yao _ _ Closed(body,en)C Good _ _ Run).
Qed.
End QchQ.

Module Qh5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import Qby.
Import QZk QbGd Qrk.
Import Qrw QgF Qba QJ Qac QbJ QaS Qad Qbl.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QfG QaR.
Import QaA QbC.
Import Qly QgA QaG QME Qv9 QhX QlH QYP QnZ QvY QchQ Qbt QiK.

Lemma YkXD {F}(s:state 64 F)bs tx msg fence first bo arr owns:
YZ s bs tx msg fence first owns ->owns bo(Yc5 bo arr) ->
YpD s bs bo arr.
Proof.
intros(h & old & fresh & warm & H & A & Max & BL & TL & Fence & MH & End & Bs & Ts & Bind & Tr & W & Group & _)Own.
assert(Member:forall r,List.In r old ->List.In r((old++fresh)++warm))
by(intros r I;apply in_or_app;left;apply in_or_app;now left).
intros hp xs B Ready.
assert(E:xs=old)by(exact(YuV s hp h bs _ xs old B Bind
(fun r I=>YaO s hp r(Ready r I)) (fun r I=>proj1(proj1 Group r(Member r I))))).
subst xs;intros r I b len S;exact(proj2(proj1 Group r(Member r I))bo _ b len Own S).
Qed.

Lemma Yd4 {F}(s:state 64 F)bs tx msg fence first(owns small:word 64->N->Prop):
(forall b len,small b len ->owns b len) ->YZ s bs tx msg fence first owns ->
YZ s bs tx msg fence first small.
Proof.
intros Sub(hp & old & fresh & warm & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Sub b len S)))].
intros r I;destruct(proj1 Gr r I)as(R & Away);split;[exact R|].
intros b len d size S Reg;exact(Away b len d size(Sub b len S)Reg).
Qed.

Lemma YeYQ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp:
Yo s hp ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n hp).
Proof.
intros H(top & parts & records & zones & old & fresh & index & T & D & B & Tr & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Fl & Bound & Regions & _).
unfold Yo in H,T;rewrite H in T;injection T as <-.
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(Yafo s hp dir parts records zones _ D(N.le_refl _)).
Qed.

Definition Yhr4:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf"].
Example wrapper_key_checks:forallb(fun k=>keeps_key k(YfcB k)Ybe)Yhr4=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YkE2 {F}(s t:state 64 F)packet bs pl rows n bo arr tx log buf ws dir floor msg fence first stop owns:
mapped s ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
Yk8 bo arr pl rows n bs(fun c=>c=ws)s ->
system_builder_geometry s bs tx arr buf floor ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns bo(Yc5 bo arr) ->
YZ t bs tx msg fence first(Yag owns packet stop) ->
YlH t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) ->
(forall a,YgB pl bo a ->memory t a=memory s a) ->
Yk8 bo arr pl rows n bs(fun c=>c=ws)t /\YpD t bs bo arr.
Proof.
intros M Run(Out & All)Geo Sk J Cover Gap Tables Scan Keep.
pose proof(All ws eq_refl)as(Payload & (idx & Journal) & _).
pose proof(proj1 Payload)as Bs.
pose proof Tables as(hp & old & fresh & warm & H & A & Max & BsEnd & TxEnd & Fence & Msg & Top & Bt & _).
assert(Names:forall k,List.In k Yhr4 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;pose proof((proj1(forallb_forall _ _))system_catalog_key_checks k I)as C.
apply Bool.andb_true_iff in C as(Closed & _).
exact(Yao _ _ Closed(Ybe,s) (proj1 M)
((proj1(forallb_forall _ _))wrapper_key_checks k I)_ _ Run). }
assert(Pay:YazS t pl rows n bs).
{ destruct Payload as(_ & P & PE & R & RE & Row & Count);split;[exact Bt|].
repeat split;try assumption;unfold Yj;rewrite Keep by(unfold YgB;cbn[List.In];tauto);assumption. }
assert(Fields:YnG t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ pose proof Journal as(h & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & Bound & _ & Fields) & _).
split;[rewrite(Yao _ _(proj1 block_output_name_checked) (Ybe,s)(proj1 M)eq_refl _ _ Run);exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact H|pose proof Geo as[_ _ _ Base _ High _];lia]|]].
intros off v I;destruct(Fields off v I)as(Fit & Dom & Read);split;[exact Fit|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
unfold Yj;rewrite Keep;[exact Read|]. unfold YgB;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto. }
pose proof(Ypw t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop
(Yd4 t bs tx msg fence first _ _(fun b len P=>match P with or_introl x=>or_introl(Cover b len x)|or_intror x=>or_intror x end)Tables))as Gr.
pose proof(YdTf s t bs pl rows n bo arr tx log buf ws dir floor idx idx(w2n hp)msg fence first
Geo Journal Sk Bs J Names Fields Pay Gr(YeYQ t bs pl rows n bo arr tx log buf ws dir floor packet _ hp H Scan))as Cat.
split;[split;[|intros c ->;exact Cat]|exact(YkXD t bs tx msg fence first bo arr _ Tables(or_introl Gap))].
apply(YUf t bo arr pl rows n bs ws _ Cat).
unfold Yj;rewrite Keep by(unfold YgB;cbn[List.In];tauto).
exact(Ya8m s bo arr _ Out).
Qed.
End Qh5.

Module Qbb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC QaA Qsw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.


Import Qavv QhX Qv9 QaR QlH Qad.
Import Q4L Qic QahH Qaa.
Theorem YjWe {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell dir floor fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,let more:=Yag owns packet stop in
let Inv:=fun u=>YZ u bs tx msg fence first more /\
YlH u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)in
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\table_heap_frame s en packet stop /\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\Inv en /\
(Inv mid ->Inv t /\forall a,w2n a+8<=w2n packet ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YbK8 s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room & Layout & Span96 & Keys).
exists en,mid,frame,stop;intros more Inv;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Room|split;[exact Span96|split;[exact Layout|split;[exact Keys|split]]]]]]].
- exact(YaeV s en packet stop bs pl rows n bo arr tx log buf cell dir floor fence first msg owns M Tables Catalog Layout Span96 Keys).
- intros Ret.
destruct(YfV mid post bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first more Post Ret)as(Gr & Cat).
destruct(Yd6d post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell dir floor msg fence first more(w2n stop-w2n packet)
(fun b len Own=>or_introl(Cover b len Own))(or_intror(conj eq_refl eq_refl))ltac:(lia)(path_mapped _ _ _ _ M ResultAt)Out Room Gr Cat Result)as(G & C & Words).
split;[exact(YfV last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final(conj G C))|].
intros a End;change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(Words a End);exact(f_equal(fun x=>memory x a)Post).
Qed.
End Qbb3.

Module QbaS.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbt QEM QtI Ql8 Qi9 Qdv Qnc Qsi QzB QZp QiH Qf0 QaZ QaM QaB Qfe Qam Qbl Qad Qbo QbM QjN QaW QaQ QcE QOW QY QNI QU Qab QZ Qaw Qae QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QahH Qic QaR QhX QcP Qsw QbC.

Theorem YlSi {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->Yj s msg 24=Word ptr ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists route last stop,
reached Ybe s YdI route /\evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last /\Ya route(strlit "msg")msg /\Yj route msg 24=Word ptr /\
Ya route(strlit "out")packet /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
table_heap_frame s route packet stop /\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\YZ route bs tx msg fence first(Yag owns packet stop) /\
YlH route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(YgP _ _ _ _(proj1 Ytt)_ _ _ _ _(reached_root Ybe s)Run)
as(route & last & Path & Visit & Slots & E).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route YqV Yjo s YdI route)in Steps.
destruct(YPy s route YdI msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YaKp(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as <-.
destruct(Yjy _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(YCf s t(ValWord packet)C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YOo s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=Yaa packet(n2w 96))in *.
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YBn key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|
exact(YbN _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
exact(YaeV s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End QbaS.

Module QhK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG Qaf Qaa Qac QU Qbt QeK Qwk QaEa Qh5 Qbb3 QaA QaR QcP QbC Qdv Qi9 Qas Qrk Qsw QhX Qv9 QfG Qck Qbn Qfy Qb5 QaL Qbo Qad QJ Qaz QaD QY Qly QiK Qrw QaQ Qb7.
Import QgA QZ Qby QaW Qaj Qa8.
Import QQ Qab Qam Qae Qde.
Import QbaS Qic.
Import Qaq QbM.
Open Scope N_scope.

Definition YiS pl bo a:=YgB pl bo a \/YA bo 72 a.

Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=Yc5 bo arr)).

Definition YaSO(s:state 64 F)msg ptr tx log buf dir floor fence first :=
Ya s(strlit "msg")msg /\Yra s msg /\Yj s msg 24=Word ptr /\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
system_builder_geometry s bs tx arr buf floor /\
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
YaR s bs tx msg fence first(regions tx log buf fence first) /\
YfN s bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Definition wrapper_packet_origin p(en:state 64 F)msg packet:=
exists site ls ret,let entry:=set_locals ls(dec_clock site)in
reached QG.entry_call start Ydd site /\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One /\
evaluate(Ybe,entry)=(Some(panSem.Return(ValWord packet)),ret) /\lower<=clock ret /\
Ya entry(strlit "msg")msg /\Yo entry packet /\reached Ybe entry p en.







Definition YbjF(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,
let owns:=Yag regions packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin Ycl en msg packet ->reached QG.entry_call start Ycl en ->
evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->
lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->
registered en ->registered mid /\forall a,watch a ->memory mid a=memory en a.




Definition YkC6(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,
let owns:=Yag regions packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->
reached Ybe entry YdI route ->registered route ->registered last /\forall a,watch a ->memory last a=memory route a.




Theorem YkE1(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):
let s:=set_locals ls(dec_clock site)in
mapped start ->reached QG.entry_call start Ydd site ->
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
Ya s(strlit "msg")msg ->Yra s msg ->Yj s msg 24=Word ptr ->
(ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yo s packet ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->YbjF s msg tx log buf dir floor fence first owns watch) ->
YkC6 s msg tx log buf dir floor fence first owns watch ->
exists stop,YZ ret bs tx msg fence first(Yag owns packet stop) /\
YlH ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\
forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process Create.
assert(Visit:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybe s p en ->wrapper_packet_origin p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(YlSi s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)
as(route & last & stop & To & End & Frame & Msg & Target & Out & Room & Span & Layout & Keys & Init).
pose proof(YaN _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)
End ltac:(lia)Msg Target Out Room Span Before Layout Keys To Init)as(Last & Keep).
destruct(YfV last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr & Scan).
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yl ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(YjWe s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns
Cover Ms Named Region Cell Low Tables Cat Run)
as(en & mid & frame & stop & To & Body & Msg & Room & Span & Layout & Keys & Init & Finish).
pose proof(YaN _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop
(Origin _ _ To) (Yn _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End & Keep).
destruct(Finish End)as((Returned & Scan) & Tail).
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.












End Wrapper.
End QhK.

Module Q7n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV7 Qbg QZ QaE Qac Qaa Qae QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Example gas_used_decl:
FLOOKUP Yi(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.




Import Qm9 Qes Qfn QaR Qad Qc5 QhK QfG Qaq.
End Q7n.

Module QMe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Theorem YZN {F} root(start:state 64 F) (P:state 64 F->Prop)leaf allow p:
mapped start ->
(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->YdX root start P q) ->
(forall site f args,allow f=true ->YJ site f args ->YcC root start P site f args) ->
YeM leaf allow p=true ->YdX root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun s:state 64 F=>exists u,mapped u /\P u /\Yx s=Yx u /\memaddrs s=memaddrs u /\be s=be u).
assert(Get:forall s,Live s ->P s)by(intros s(u & Mu & Pu & E & D & B);exact(Move u s Mu E D B Pu)).
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:YdX root start Live p).
{ refine(YaHn root start Live _ leaf _ allow _ M p Check).
- intros x y E D B(u & Mu & Pu & H & A & O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros q Ok x r y At L Run Flow;apply(Pack y(YP _ _ _ _ Run(path_mapped _ _ _ _ M At))).
exact(Leaves q Ok x r y At(Get x L)Run Flow).
- intros site f args Ok Here x body ls rt r y At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack y(YP _ _ _ _ Run(Mx:mapped(set_locals ls(dec_clock x))))).
exact(Calls site f args Ok Here x body ls rt r y At(Get x L)Enter Run Flow). }
intros x r y At Px Run Flow;apply Get;exact(Plan x r y At(Pack x(path_mapped _ _ _ _ M At)Px)Run Flow).
Qed.
End QMe.

Module Qarq.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb QaCw Quu QboV Qln QaP.

Definition Yfew(a1 a2:exp 64):prog 64:=panLang.Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")[a1;a2].
Definition YcNE g1 rest1 g2 er ea:prog 64:=
If g1(Seq(Yfew(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)]))rest1)
(If g2(Yfew(Var Local(strlit "p"))(Var Local(strlit "len")))(Raise er ea)).
Example after_tx_alloc_shape:exists mr ma s1a s1b s2a s2b e1 sh1 sh2 e2 sh3 e3 g1 rest1 g2 er ea st3a st3b eg ega,YY1=
Seq(panLang.Call mr(strlit "memzero")ma)(Seq(panLang.Store s1a s1b)(Seq(panLang.Store s2a s2b)(Dec(strlit "top")sh1 e1
(Dec(strlit "t")sh2 e2(Dec(strlit "nfields")sh3 e3
(Seq(YcNE g1 rest1 g2 er ea)
(Seq(panLang.Store st3a st3b)(Seq(If(Cmp asm.NotEqual(RField 0(Var Local(strlit "top")))(panLang.Const(n2w 1)))(Raise eg ega)panLang.Skip)YatN))))))))
/\QaP.framed(strlit "p")(panLang.Call mr(strlit "memzero")ma)=true /\QaP.framed(strlit "len")(panLang.Call mr(strlit "memzero")ma)=true
/\QaP.framed(strlit "top")rest1=true
/\arena_check YbXo(panLang.Call mr(strlit "memzero")ma)=true /\arena_check YbXo(YcNE g1 rest1 g2 er ea)=true
/\call_global_check heap_key(enabled Ybqd)(panLang.Call mr(strlit "memzero")ma)=true
/\call_global_check heap_key(enabled Ybqd)(YcNE g1 rest1 g2 er ea)=true.
Proof. do 21 eexists;split;[reflexivity|vm_compute;repeat split]. Qed.
Example rlp_decoder_shape:exists er ea sh e,YDz=
Seq(If(Cmp asm.Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))(Raise er ea)panLang.Skip)(Dec(strlit "b0")sh e Ybax).
Proof. do 4 eexists;reflexivity. Qed.

Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_dec {F}mk target(u:state 64 F)k sh e b s:caller_path mk target u(Dec k sh e b)s ->mk(Dec k sh e b)=false ->
exists v,eval s e=Some v /\caller_path mk target u b(set_var k v s).
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma YTA {F}mk target(u s:state 64 F):caller_path mk target u target s ->mk target=true ->u=s.
Proof. intros P Mk;inversion P;subst;congruence. Qed.

Lemma Yhig {F}(s t:state 64 F)a1 a2 st rm:
mapped s ->eval s a1=Some(ValWord st) ->eval s a2=Some(ValWord rm) ->evaluate(Yfew a1 a2,s)=(None,t) ->
exists v,FLOOKUP(locals t)(strlit "top")=Some v /\YcRC st rm v.
Proof.
intros M E1 E2 E;destruct(YaLZ _ _ _ _ _ E)as(b & ls & rt & v & z & (vs & A & L & _) & Run & ->).
cbn[extra.OPT_MMAP]in A;rewrite E1,E2 in A;injection A as <-.
rewrite(proj1 M)in L.
exists v;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(YcSc st rm b ls rt(dec_clock s)z v M L Run)].
Qed.

Lemma Yiw5 {F}(s t:state 64 F)src n g1 rest1 g2 er ea:
mapped s ->Ya s(strlit "p")src ->Ya s(strlit "len")n ->QaP.framed(strlit "top")rest1=true ->
evaluate(YcNE g1 rest1 g2 er ea,s)=(None,t) ->
exists st rm v,FLOOKUP(locals t)(strlit "top")=Some v /\YcRC st rm v /\
((st=src+n2w 1 /\rm=n-n2w 1)%w \/(st=src /\rm=n)).
Proof.
intros M Ps Ls Fr E;unfold YcNE in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g1)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- destruct(Ya3 _ _ _ _ E)as(u & C & R).
assert(E1:eval s(Op asm.Add[Var Local(strlit "p");panLang.Const(n2w 1)])=Some(ValWord(src+n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ps;rewrite Ps;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(E2:eval s(Op asm.Sub[Var Local(strlit "len");panLang.Const(n2w 1)])=Some(ValWord(n-n2w 1)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in Ls;rewrite Ls;cbn;reflexivity. }
destruct(Yhig s u _ _ _ _ M E1 E2 C)as(v & Tv & Fv).
exists(src+n2w 1)%w,(n-n2w 1)%w,v;split;[rewrite(QaP.Ybl _ rest1 Fr _ _ _ R Logic.I);exact Tv|split;[exact Fv|left;split;reflexivity]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g2)as[[[w2]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w2=n2w 0))).
+ destruct(Yhig s t(Var Local(strlit "p"))(Var Local(strlit "len"))src n M Ps Ls E)as(v & Tv & Fv).
exists src,n,v;split;[exact Tv|split;[exact Fv|right;split;reflexivity]].
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s ea);try discriminate E;destruct(_ && _)%bool;discriminate E.
Qed.

Example tx_alloc_keys:prefix_target(Yfy "tx")[strlit "p";strlit "len"]YDz=Some(DecCall(strlit "tx")One(strlit "alloc")[panLang.Const(n2w 400)]YY1).
Proof. reflexivity. Qed.
Example tx_alloc_heap:call_global_check heap_key(enabled Ybqd)(before_mark(Yfy "tx")YDz)=true.
Proof. vm_compute;reflexivity. Qed.
Example slices_marked:Yfy "lst" YatN=true.
Proof. vm_compute;reflexivity. Qed.
Lemma slices_lookup:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Yisf {F}(s:state 64 F)arr c lo hi lo' hi':
YuW s arr c lo hi ->lo'<=lo ->hi<=hi' ->YuW s arr c lo' hi'.
Proof. intros D L H j J;destruct(D j J)as(p & m & Dd & A & B & C);exists p,m;split;[exact Dd|lia]. Qed.
Lemma guard_skip {F} g eid arg(s t:state 64 F):evaluate(If g(Raise eid arg)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|fs|nm fs]|];try discriminate E;destruct(negb(bool_decide(w=n2w 0))).
- rewrite(evaluate_eqn(Raise _ _))in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval s arg);try discriminate E;destruct(_ && _)%bool;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;injection E as <-;reflexivity.
Qed.

 
End Qarq.

Module QarL.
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
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qdv.
Import QaK0 QiZ Qci QO4 QaDg Qc7 Qfe QaP.
Import alignment.
Import list.
Import QbR1 QnV QbD Qc7 Qarq.
Local Opaque evaluate.

Definition narrow(x:varname):bool:=existsb(fun n=>bool_decide(n=x))[strlit "v";strlit "w";strlit "data"].
Definition small(x:varname)(sh:shape):bool:=negb(narrow x) || (panProps.is_wf_shape_nil sh && (size_of_shape sh <=? 24)).
Lemma Yew5:forallb(YbZJ small)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YlaL {F} name sh e p(s t:state 64 F):
evaluate(Dec name sh e p,s)=(None,t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(None,u) /\t=YcP s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body]. destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:B;[|discriminate]. apply bool_decide_spec in B. destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists v,u;auto.
Qed.
Lemma Yg6n {F} name sh f es p(s t:state 64 F):
evaluate(DecCall name sh f es p,s)=(None,t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh /\
evaluate(p,set_var name val(set_locals(locals s)z))=(None,u) /\t=YcP s u name.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Ok;[|discriminate]. apply andb_true_iff in Ok as(O1 & _);apply bool_decide_spec in O1.
destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;repeat split;assumption || reflexivity.
Qed.

Lemma YhdR(ws:list(word_lab 64))addr m m':
mem_stores addr ws ordinaryDomain m=Some m' ->forall a,w2n addr+8*list.LENGTH ws<=w2n a ->m' a=m a.
Proof.
revert addr m;induction ws as[|v ws IH];intros addr m E a Above;cbn[mem_stores]in E.
- injection E as <-;reflexivity.
- unfold mem_store in E;destruct(classical_dec(pred_set.IN addr ordinaryDomain))as[inside|];[|discriminate].
destruct(YBS _ inside)as[_ room];change(w2n addr+8<=33806089704)in room.
cbn[list.LENGTH]in Above.
assert(Next:w2n(addr+byte.bytes_in_word)%w=w2n addr+8).
{ unfold word_add;rewrite w2n_n2w;change(w2n(byte.bytes_in_word:word 64))with 8;rewrite N.mod_small;[lia|change(w2n addr+8<18446744073709551616);lia]. }
rewrite(IH _ _ E a ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM;destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Lemma Yd0b {F}(s t:state 64 F)e value addr v:
mapped s ->eval s e=Some(ValWord addr) ->eval s value=Some v ->evaluate(Store e value,s)=(None,t) ->
globals t=globals s /\forall a,w2n addr+8*list.LENGTH(flatten v)<=w2n a ->memory t a=memory s a.
Proof.
intros M A V E;split;[exact(proj2(Ybi _ _ _ _ E))|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E.
cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection E as <-|discriminate];exact(YhdR _ _ _ _ W).
Qed.

Lemma Y2p {F}(s t:state 64 F)e value:evaluate(Store e value,s)=(None,t) ->exists v,eval s value=Some v.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[a]| |]|];try discriminate E;destruct(eval s value)as[v|];[eauto|discriminate E].
Qed.
Definition YaA4 {F}(pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,
mapped s ->Yuq small s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s tx_key tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->
YaL t hp fp sp /\forall a,w2n tx+400<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.

Lemma YiJK {F} p:Ylk no_reads p=true ->@YaA4 F p.
Proof.
intros Q s t tx hp fp sp M W P O T Room E;pose proof(Yf6 _(@YgZ F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaL;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Lemma Yjsa{A}(l m:list A):list.LENGTH(l++m)=list.LENGTH l+list.LENGTH m.
Proof. induction l as[|x l IH];cbn[list.LENGTH app];[reflexivity|rewrite IH;lia]. Qed.
Lemma YiN1(vs:list(panSem.v 64))(x:panSem.v 64):In x vs ->list.LENGTH(flatten x)<=list.LENGTH(flatten(RStruct vs)).
Proof.
induction vs as[|y vs IH];intros I;[destruct I|];cbn[flatten list.MAP]in *;cbn[List.concat];rewrite Yjsa.
destruct I as[<-|I];[lia|specialize(IH I);lia].
Qed.
Lemma Ygq2 {F}(s:state 64 F)x(v:panSem.v 64):Yuq small s ->narrow x=true ->FLOOKUP(locals s)x=Some v ->list.LENGTH(flatten v)<=24.
Proof.
intros W N X;pose proof(W x v X)as Sm;unfold small in Sm;rewrite N in Sm;cbn[negb orb]in Sm.
apply andb_true_iff in Sm as(Wf & Sz);apply N.leb_le in Sz;rewrite(length_flatten_eq_size_of_shape v Wf);exact Sz.
Qed.
Lemma YiJS {F} off x:off+192<=400 ->narrow x=true ->
@YaA4 F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(Var Local x)).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y2p _ _ _ _ E)as(v & X);change(FLOOKUP(locals s)x=Some v)in X.
destruct(Yd0b s t _(Var Local x)(tx+n2w off)%w v M(Ybc _ _ _ _ T)X E)as(G & Keep).
pose proof(Ygq2 s x v W Nx X)as Len.
split;[unfold YaL;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yq by lia;lia.
Qed.
Lemma YiJQ {F} off x i:off+192<=400 ->narrow x=true ->
@YaA4 F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])(RField i(Var Local x))).
Proof.
intros Off Nx s t tx hp fp sp M W P O T Room E.
pose proof(w2n_lt hp)as Hfit.
destruct(Y2p _ _ _ _ E)as(c & V).
pose proof V as V';cbn[eval]in V';destruct(FLOOKUP(locals s)x)as[d|]eqn:X;[|discriminate V'].
destruct d as[w0|vs|nm fl];try discriminate V'.
destruct(i<?list.LENGTH vs)eqn:Li in V';[injection V' as <-|discriminate V'].
apply N.ltb_lt in Li.
pose proof(Ygq2 s x _ W Nx X)as Len.
assert(LL:N.of_nat(length vs)=list.LENGTH vs)by(clear;induction vs as[|y vs IH];cbn[length list.LENGTH];[reflexivity|rewrite<-IH;lia]).
assert(Ln:(N.to_nat i<length vs)%nat)by lia.
assert(Cl:list.LENGTH(flatten(EL i vs))<=24).
{ rewrite EL_nth by exact Li;pose proof(YiN1 vs _(nth_In vs ARB Ln))as Q;lia. }
destruct(Yd0b s t _ _(tx+n2w off)%w _ M(Ybc _ _ _ _ T)V E)as(G & Keep).
split;[unfold YaL;rewrite G;exact P|].
intros a L1 L2;apply Keep;rewrite Yq by lia;lia.
Qed.
Lemma YiJO {F} p q:QaP.framed tx_key p=true ->decls_good small p=true ->
@YaA4 F p ->@YaA4 F q ->@YaA4 F(Seq p q).
Proof.
intros K D L R s t tx hp fp sp M W P O T Room E;destruct(Ya3 _ _ _ _ E)as(u & Part & End).
destruct(L _ _ _ _ _ _ M W P O T Room Part)as(Pu & Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(QaP.Ybl _ _ K _ _ _ Part Logic.I);exact T).
pose proof(Ye3L small Yew5(p,s)(proj1 M)D W _ _ Part)as Wu.
destruct(R _ _ _ _ _ _(YP _ _ _ _ Part M)Wu Pu O Tu Room End)as(Pt & Ct).
split;[exact Pt|intros a L1 L2;rewrite(Ct a L1 L2);apply Cu;assumption].
Qed.
Lemma YiJH {F} e p q:@YaA4 F p ->@YaA4 F q ->@YaA4 F(If e p q).
Proof.
intros L R s t tx hp fp sp M W P O T Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M W P O T Room E)|apply(R _ _ _ _ _ _ M W P O T Room E)].
Qed.
Lemma field_decl {F} key sh e p:key<>tx_key ->small key sh=true ->@YaA4 F p ->@YaA4 F(Dec key sh e p).
Proof.
intros Ne Sk IH s t tx hp fp sp M W P O T Room E;destruct(YlaL _ _ _ _ _ _ E)as(v & u & _ & Sh & Run & ->).
assert(Wv:Yuq small(set_var key v s))by(apply(Ybr8 small _ key v W);rewrite<-Sh;exact Sk).
apply(IH(set_var key v s)u tx hp fp sp M Wv P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact Room|exact Run].
Qed.
Lemma YiJE {F} key f args:@frame_call F f ->@YaA4 F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M W P O T Room E;destruct(YqM _ _ _ _ _ E)as(vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QsL.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a L1 L2;apply Below;destruct O as(_ & H & H' & _);lia].
Qed.
Lemma YiJv {F} key shape f args q:key<>tx_key ->small key shape=true ->@frame_call F f ->@YaA4 F q ->
@YaA4 F(DecCall key shape f args q).
Proof.
intros Ne Sk Callee IH s t tx hp fp sp M W P O T Room E.
destruct(Yg6n _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Sh & Body & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:QsL.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid))in *.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
assert(Wb:Yuq small bound)by(apply(Ybr8 small _ key val W);rewrite Sh;exact Sk).
destruct(IH bound last tx hp fp sp Mm Wb Q O Tb Room Body)as(Pt & Clean).
split;[exact Pt|intros a L1 L2;change(memory last a=memory s a);rewrite(Clean a L1 L2);apply Below;destruct O as(_ & H & H' & _);lia].
Qed.

Theorem YhZJ {F}:@YaA4 F(before_mark YawL YSW).
Proof.
cbv[YSW YatN YY1 YaMt Ybax prefix_target Yfy YawL YDz Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply YiJK;reflexivity|apply YiJS;[vm_compute;congruence|reflexivity]|
apply YiJQ;[vm_compute;congruence|reflexivity]|
apply YiJO;[reflexivity|vm_compute;reflexivity| |]|apply YiJH|apply field_decl;[discriminate|vm_compute;reflexivity|]|
apply YiJE;first[exact(@Yc7T F)|exact(@YcAn F)|exact(@YbZf F)|exact(@YcDP F)]|
apply YiJv;[discriminate|vm_compute;reflexivity|exact(@YcKc F)|]].
Qed.
End QarL.

Module QazH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QsF QN QT QJ Qaf QQ Qam Qab Qaa Qac Qat Qbr QaV Qd7 Qadw QaL Qao Qae Qad Qiu QbM QX5 Qdl QaY Qah QU QZ QaM Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yivv {F}(s t:state 64 F)r:
mapped s ->evaluate(Yy6,s)=(r,t) ->YaU r ->
exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "daddr")val(set_locals(locals s)z)in
child_run Yy6 s YaUV mid /\
evaluate(YaUV,mid)=(r,last) /\Yl t=Yl last.
Proof.
intros M E Flow;unfold Yy6 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
destruct(evaluate(YaUV,_))as[o last]eqn:Rest in E;injection E as <- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply continuation_run;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as <- <-;destruct(YcG s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.

Lemma YivK {F}(s t:state 64 F)r:
mapped s ->evaluate(YaUV,s)=(r,t) ->YaU r ->
exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")YbXW b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yl mid=Yl z /\
evaluate(YaAQ,s)=(None,mid) /\evaluate(Yj8,mid)=(r,t).
Proof.
intros M E Flow;unfold YaUV in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YaAQ,s))as[o mid]eqn:C in E.
assert(Out:YaU o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
pose proof C as Run;unfold YaAQ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")YbXW b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];injection Run as <- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as <- <-;destruct(YcG s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Import QaIH Qbc.
Theorem Ybd1 {F}(s t:state 64 F)hp r:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(Yy6,s)=(r,t) ->YaU r ->
exists mid last,reached Yy6 s Yj8 mid /\Ya mid(strlit "daddr")hp /\
evaluate(Yj8,mid)=(r,last) /\Yl t=Yl last /\
Yo mid(Yaa hp(n2w 24)) /\w2n hp+24<=w2n(Yaa hp(n2w 24))<=w2n Yy /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s /\be mid=be s /\YdA s mid(w2n hp)20.
Proof.
intros M H Max Eval Flow.
destruct(Yivv s t r M Eval Flow)as(b & ls & rt & val & z & last & En & Alloc & Edge & Tail & End).
destruct(Yae3 s z _ b ls rt val(proj1 M)En Alloc)as(dst & nb & Hd & Arg & -> & Mem & Dom & Byte & Code & Keys & Top & Fit & Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as <-;injection Arg as N;subst nb.
set(entry:=set_var(strlit "daddr")(ValWord hp)(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as Path.
pose proof(path_mapped _ _ _ _ M Path)as Me.
destruct(YivK entry last r Me Tail Flow)as(p & loc & sh & v & fin & mid & Call & Copy & Fr & Copied & Rest).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof Call as(vs & A & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
pose proof(YMn(set_locals loc(dec_clock entry))fin _(proj1 Me)Copy)as G.
assert(Gl:globals mid=globals z)by(exact(eq_trans(f_equal(@globals _ _)Fr)G)).
pose proof(evaluate_invariants _ _ _ _ Copy)as(D & _ & B & _).
assert(Reached:reached Yy6 s Yj8 mid)by(eapply reached_child;[exact Path|exact(seq_right_run _ _ _ _ Copied)]).
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Dst:Ya entry(strlit "daddr")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Named:Ya mid(strlit "daddr")hp)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Copied));exact Dst).
exists mid,last;split;[exact Reached|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yo;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[exact(eq_trans(f_equal(@memaddrs _ _)Fr)(eq_trans D Dom))|split;[exact(eq_trans(f_equal(@be _ _)Fr)(eq_trans B Byte))|]]].
destruct(Ydrc entry mid hp Me Dst ltac:(pose proof(w2n_lt(Yaa hp(n2w 24)));lia)Copied)as(_ & _ & Around).
intros a Away;rewrite(Around a Away);exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QazH.

Module Qaz3.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbv QCx Qag QJ Qaf Qao QN QT.
Import Qdf Qh2.
Import QQ QG Qaa Qac Qab QNI.
Fixpoint site_invariant_check(leaf:prog 64->bool)(callee:prog 64->funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>site_invariant_check leaf callee a &&site_invariant_check leaf callee b
|While _ b=>ordinary_with_bytes b &&site_invariant_check leaf callee b
|Dec _ _ _ b=>site_invariant_check leaf callee b
|DecCall _ _ f _ b=>callee p f &&site_invariant_check leaf callee b
|Call(Some(dst,None))f _=>local_destination dst &&callee p f
|_=>false end.
Section sound.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall s t,Yx t=Yx s ->P s ->P t.
Variables(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Hypothesis leaves:forall p,leaf p=true ->YdX root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YJ p f args ->YcC root start P p f args.
Theorem Ye8p p:site_invariant_check leaf callee p=true ->YdX root start P p.
Proof.
induction p;cbn[site_invariant_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intro;exact(leaves q H)|]end;try discriminate.
- intro Q;apply YdNf;[exact same|auto].
- rewrite andb_true_iff;intros(A & B);apply YadS;auto.
- rewrite andb_true_iff;intros(A & B);apply YeSU;auto.
- rewrite andb_true_iff;intros(K & B);apply Yb6S;[exact same|exact K|auto].
- lazymatch goal with |-context[match ?kind with _=>_ end]=>destruct kind as[[dst[handler|]]|]end;try discriminate.
rewrite andb_true_iff;intros(L & K);apply YaYm;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
- rewrite andb_true_iff;intros(K & Q);apply YaC6;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.
End sound.

Theorem Ya6c {F} root(start:state 64 F)(P:state 64 F->Prop)leaf allow p:
mapped start ->
(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->YdX root start P q) ->
(forall site f args,allow site f=true ->YJ site f args ->YcC root start P site f args) ->
site_invariant_check leaf allow p=true ->YdX root start P p.
Proof.
intros M Move Leaves Calls Check.
set(Live:=fun x:state 64 F=>exists u,mapped u /\P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Live x ->Live y).
{ intros x y G(u & Mu & Pu & Du & Bu & Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At(u & Mu & Pu & Du & Bu & Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:YdX root start Live p).
{ refine(Ye8p root start Live Same _ _ _ _ p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YP _ _ _ _ E Mx)).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Leaves q Leaf x r t At(Get q x At Prior)E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))).
+ exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+ exact(Calls q f args Test Here x b ls rt r t At(Get q x At Prior)Enter E Flow). }
intros x r t At Px E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Run x r t At(Pack x Mx(reached_byte_order _ _ _ _ At)Px)E Flow)as(u & Mu & Pu & Du & Bu & G).
apply(Move u t Mu G);[rewrite Du,(proj2 M),(proj2(YP _ _ _ _ E Mx));reflexivity|
rewrite Bu;exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At))|exact Pu].
Qed.
End Qaz3.

Module QwC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QfT QG QJ Qaf QQ Qao Qak Qab QT QN Qav QeV QaV Qbr Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YkU field:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")(Ynp field).
Definition YaCo field(q:prog 64):bool:=match q with
|panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "htab_set") &&Y8b field args
|_=>false end.
Definition Yepr q:=existsb(fun field=>YaCo field q)[Ysz;block_reads;transaction_code;warm_addresses].
Lemma YacD q:Yepr q=true ->exists field,q=YkU field.
Proof.
intros Pass;apply existsb_exists in Pass as(field & _ & P);exists field.
unfold YaCo in P;repeat match type of P with context[match ?v with _=>_ end]=>destruct v;try discriminate P end.
apply andb_true_iff in P as(Fn & Args);apply bool_decide_spec in Fn;apply YaPn in Args;subst;reflexivity.
Qed.
Lemma YTh {F} tab(s t:state 64 F)r:
code s=Yi ->evaluate(YkU tab,s)=(r,t) ->YaU r ->
exists p ls rt rv z,QJ.entry_call s(strlit "htab_set")(Ynp tab)p ls rt /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\t=set_locals(locals s)z.
Proof.
intros C E Flow.
assert(Norm:normal_or_return r).
{ destruct r as[[| | | |v|tag v|]|];try contradiction;try exact I.
change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yjh(YkU tab,s)C ltac:(destruct tab;vm_compute;reflexivity)_ _ E v eq_refl). }
destruct(YbI _ _ _ _ _ E Norm)as(vs & p & ls & rt & rv & z & A & L & B & -> & End).
exists p,ls,rt,rv,z;split;[exists vs;split;[exact A|split;[exact L|exact(YkY _ _ _ _ E)]]|auto].
Qed.
End QwC.

Module QyY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbo QY QZ.
Open Scope N_scope.

Definition Ysb {F}(s:state 64 F)(msg bs:word 64):=
exists ptr,sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs /\
Yj s msg 24=Word ptr /\Yj s msg 32=Word ptr.

Lemma YagR {F}(s t:state 64 F)msg bs hp stop:
Ysb s msg bs ->table_heap_frame s t hp stop ->w2n msg+176<=w2n hp ->
Ysb t msg bs.
Proof.
intros(ptr & Lo & Hi & A & B)Frame Room;exists ptr;split;[exact Lo|split;[exact Hi|]].
unfold Yj in *;split;rewrite(table_older_words _ _ _ _ Frame);
try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QyY.

Module Qaeq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qav QeV QaV Qbr Qc0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfT QwC QWI QLH QdV QbB QbG QaUq Q1r Qaa QU Qam Qah ProtectedGlobal Qa2 Qbd.
Import Qbi QjZ QbD QEM Qbt QcZ QyY QfU QMt Qaau QzS QvF Q8m Qax QRT QaP Qbz QZ QaJ QY QkO QFs QaE.
Definition YWz(q:prog 64):=match q with
|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "recipient") &&
(bool_decide(name=strlit "is_account_alive") ||bool_decide(name=strlit "ext_code_of"))
|_=>false end.
Definition YeXP:=DecCall(strlit "vz")One(strlit "u256_is_zero")[YbFS]
(Seq(If YbgP Ybt5 panLang.Skip)YFX).
Example recipient_reads_scoped:
forallb(YaE YWz YnV)(functions guestAst)=true /\
scoped_slot(strlit "recipient")YWz YnV YeXP=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Ydsx {F}(en u:state 64 F)ev msg bs q f args:
code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->Ysb en msg bs ->
reached YaF en q u ->YJ q f args ->YWz q=true ->
exists ptr,Ya u(strlit "recipient")ptr /\sourceBase<=w2n ptr /\w2n ptr+20<=w2n bs.
Proof.
intros C Ev D Link(ptr & Low & High & Target & Dest)Visit Here Mark.
rewrite dispatch_reads_message in Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & _)|(p & t & First & Tail)];[contradiction|].
inversion First;subst;pose proof(YeC en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _ |- _=>rewrite Read in E;injection E as <- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(Zero:forall w,eval s YKa=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal YX3(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YX3)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJb s _ 24 v V)as(m & Ptr & T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(Yj en msg 24=Word v)in T;rewrite Target in T;injection T as <-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0054.QMt.YgBL _ _ _ _ _ _ _ _ Zero Here Tail)as(R1 & _).
destruct(Ya5 _ _ _ _ R1)as[(<- & _)|(b & cur & Bind & R2)];[contradiction|].
inversion Bind;subst.
lazymatch goal with Sh:One=shape_of ?x,E:eval _ Ybjt=Some ?x |- _=>
destruct(Ye4 x(eq_sym Sh))as(w & ->);destruct(YJb s _ 32 w E)as(m & Word' & Cell)end.
unfold Ya in M,Word';rewrite M in Word';injection Word' as <-.
change(Yj en msg 32=Word w)in Cell;rewrite Dest in Cell;injection Cell as <-.
exists ptr;split;[|auto];unfold Ya.
rewrite(YbkF(strlit "recipient")YWz YnV(proj1 recipient_reads_scoped)
YeXP(proj2 recipient_reads_scoped) (set_var(strlit "recipient")(ValWord ptr)s)u q C R2 Mark).
apply YaS.
Qed.
End Qaeq.

Module Qama.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QJ Qaf QaP Qax.
Local Opaque Yi evaluate.

Import words.
Import extra.
Import QtD QwC QfT QfU QbL QU QDf QQ QG QbB Qam.
Local Abbreviation addr:=(strlit "addr").
Definition read_mark q:=YaCo QfT.Ysz q ||YaCo block_reads q.
Definition read_helpers:=map strlit["ext_code_of";"is_account_alive";"get_account";"get_account_optional";
"get_pre_state_account";"get_pre_state_account_optional";"record_pre_state_read";"account_has_storage";"account_deployable"].
Definition Yb7P f:=existsb(fun k=>bool_decide(k=f))read_helpers.
Definition YdJX f:=(YnV f || YcNY f) &&negb(Yb7P f).
Definition YeWp(args:list(exp 64)):=match args with
|[Var Local k]=>bool_decide(k=addr) |_=>false end.
Definition YeWv f args:=YdJX f || (Yb7P f &&YeWp args).
Fixpoint read_path_check(p:prog 64) :=
match p with
| Dec name _ _ q=>negb(bool_decide(name=addr)) &&read_path_check q
| Seq a b=>framed addr a &&read_path_check a &&read_path_check b
| If _ a b=>read_path_check a &&read_path_check b
| While _ b=>framed addr b &&read_path_check b
| DecCall name _ f args q=>negb(bool_decide(name=addr)) &&YeWv f args &&read_path_check q
| Call(Some(_,Some _))_ _=>false
| Call _ f args=>YeWv f args
|_=>true end.

Example read_helpers_closed:forallb(YaE read_mark YdJX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YfBT f:=match FLOOKUP Yi f with
|Some([(key,One)],(p,sh))=>bool_decide(key=addr) &&read_path_check p
|_=>false end.
Example read_helpers_checked:forallb YfBT read_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YgMC f:Yb7P f=true ->exists p sh,
FLOOKUP Yi f=Some([(addr,One)],(p,sh)) /\read_path_check p=true.
Proof.
intros Name;unfold Yb7P in Name;apply existsb_exists in Name as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof read_helpers_checked as All;rewrite forallb_forall in All;specialize(All f In).
unfold YfBT in All.
destruct(FLOOKUP Yi f)as[[params[p sh]]|];try discriminate All.
destruct params as[|[key shape]rest];try discriminate All;destruct rest;destruct shape;try discriminate All.
apply andb_true_iff in All as[Eq Check];apply bool_decide_spec in Eq;subst key;eauto.
Qed.
Lemma Ycvk {F}(x:state 64 F)f body ls rt w key:
code x=Yi ->Ya x key w ->Yb7P f=true ->
QJ.entry_call x f[Var Local key]body ls rt ->
read_path_check body=true /\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name(vs & A & L & Tick).
destruct(YgMC f Name)as(p & sh & Fn & Check).
cbn[extra.OPT_MMAP eval]in A;rewrite Word in A;injection A as <-.
rewrite C in L;destruct(YdY f addr _ body ls rt p sh Fn L)as(v & E & Local & ->).
injection E as <-;exact(conj Check Local).
Qed.
Lemma Ykuj {F}(x:state 64 F)f args body ls rt w:
code x=Yi ->Ya x addr w ->Yb7P f=true ->YeWp args=true ->
QJ.entry_call x f args body ls rt ->
read_path_check body=true /\Ya(set_locals ls(dec_clock x))addr w.
Proof.
intros C Word Name Arg;destruct args as[|e rest];[discriminate Arg|].
destruct e;try discriminate Arg.
cbn[YeWp]in Arg;match type of Arg with context[match ?where_ with _=>_ end]=>destruct where_;try discriminate Arg end.
destruct rest;try discriminate Arg.
apply bool_decide_spec in Arg;subst;exact(Ycvk x f body ls rt w addr C Word Name).
Qed.
Lemma YgMy {F}(x:state 64 F)f args body ls rt w:
code x=Yi ->Ya x addr w ->YeWv f args=true ->
QJ.entry_call x f args body ls rt ->
excludes_site read_mark YdJX body=true \/(read_path_check body=true /\Ya(set_locals ls(dec_clock x))addr w).
Proof.
intros C Name E En;apply orb_true_iff in E as[Out|Known].
- left;exact(Yeh _ _ read_helpers_closed _ _ _ _ _ _ C En Out).
- apply andb_true_iff in Known as[H A];right;exact(Ykuj x f args body ls rt w C Name H A En).
Qed.
Theorem YbwV {F} root(start:state 64 F)w:
code start=Yi ->read_path_check root=true ->Ya start addr w ->
forall target s,reached root start target s ->read_mark target=true ->Ya s addr w.
Proof.
intros Code Checked Named target s Reach Observe.
assert(Path:excludes_site read_mark YdJX target=true \/
(read_path_check target=true /\Ya s addr w)).
{ clear Observe;induction Reach as[|p x q y Visit IH Step];[right;auto|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[Check Bound]];[left;exact(YDk _ _ read_helpers_closed _ _ _ _ C Step Closed)|].
destruct Step;cbn[read_path_check]in Check;repeat rewrite andb_true_iff in Check.
- right;split;[tauto|]. unfold Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end.
- right;tauto.
- destruct Check as[[Fr _]Q];right;split;[exact Q|]. unfold Ya in *;rewrite(Ybl _ _ Fr _ _ _ H Logic.I);exact Bound.
- destruct(negb _);right;tauto.
- destruct kind as[[dst[handler|]]|];[discriminate Check| |];eapply YgMy;eauto.
- eapply YgMy;[exact C|exact Bound| |eassumption];tauto.
- right;split;[tauto|exact Bound].
- right;split;[cbn[read_path_check];apply andb_true_iff;tauto|].
unfold Ya in *;rewrite(Ybl _ _(proj1 Check)_ _ _ H2 ltac:(destruct H3 as[->| ->];exact Logic.I));exact Bound.
- discriminate Check.
- right;split;[tauto|]. unfold Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
lazymatch goal with |-context[if decide ?P then _ else _]=>destruct(decide P)as[Eq|];[subst;lazymatch type of Check with context[bool_decide ?S]=>assert(Same:bool_decide S=true)by(apply bool_decide_spec;reflexivity);rewrite Same in Check end;intuition discriminate|exact Bound]end. }
destruct Path as[Closed|[_ Eq]];[pose proof(YaT _ _ read_helpers_closed target s target s(YN _ _ Code _ _ Reach)Closed(reached_root _ _));congruence|exact Eq].
Qed.

Example deploy_read_path:read_path_check(Yh guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
End Qama.

Module QaxU.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qam QsF Qama QJ Qaf QwC QfT Q8m Qax QN QT QbC Qdp QaoK QfU Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YbFo(q:prog 64):=match q with
|DecCall _ _ name[Var Local k]_=>bool_decide(k=strlit "daddr") &&bool_decide(name=strlit "ext_code_of")
|_=>false end.
Example delegated_key_call_check:
forallb(YaE YbFo YnV)(functions guestAst)=true /\
scoped_slot(strlit "daddr")YbFo YnV Yj8=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yiok {F}(copied u:state 64 F)q key:
code copied=Yi ->Ya copied(strlit "daddr")key ->
reached Yj8 copied q u ->YbFo q=true ->Ya u(strlit "daddr")key.
Proof.
intros C Word At Mark;unfold Ya.
rewrite(YbkF(strlit "daddr")YbFo YnV(proj1 delegated_key_call_check)
Yj8(proj2 delegated_key_call_check)copied u q C At Mark);exact Word.
Qed.

Theorem YioF {F}(copied u a:state 64 F)q body ls rt tab key top owns:
code copied=Yi ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n top ->
reached Yj8 copied q u ->YbFo q=true ->
QJ.entry_call u(strlit "ext_code_of")[Var Local(strlit "daddr")]body ls rt ->
reached body(set_locals ls(dec_clock u))(YkU tab)a ->
(tab=Ysz \/tab=block_reads) ->
Ya a(strlit "addr")key /\Yb5 20(Yag owns key top)key.
Proof.
intros C D Al Fit At Mark En It Cases.
pose proof(Yiok copied u q key C D At Mark)as Word.
pose proof(YN _ _ C _ _ At)as Cu.
destruct(Ycvk u(strlit "ext_code_of")body ls rt key(strlit "daddr")Cu Word eq_refl En)as(Check & Bind).
split.
- apply(YbwV body(set_locals ls(dec_clock u))key Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
- split;[pose proof(w2n_lt top);lia|exact(YrT key top owns Al Fit)].
Qed.
End QaxU.

Module QFo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV7 Qbg QZ QaE Qac Qaa Qae QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Import Q7n QMe Qm9 Qes Qfn QaR QhK QfG Qaq QfU Qy7 Qqv QRT QarL Qc5 Qd7 Qadw Qiu QbM QhJ Qa2 Qad Qbx Qa9 QHM QHN.
Import QsF QazH.
Definition YaAS p:=Yk6 p || (YVO p ||Y3e p).
Definition YiwQ f:=Ydst f ||bool_decide(f=strlit "alloc") ||arithmetic_reader 8 f.
Definition outside_copy f:=YiwQ f &&negb(bool_decide(f=strlit "memcpy")).
Definition copy_leaf(p:prog 64):=YTg p &&bool_decide(p=Yy6).



Definition dispatch_names:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].
Definition YcmQ p:=forallb(fun key=>call_global_check key(preserves_key key 4)p)(strlit "heap_ptr"::dispatch_names).
Example fee_names_checked:YcmQ(Yh guestFn_charge_gas)=true /\YcmQ(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YaUW {F}(x z:state 64 F)f args body ls rt r:
code x=Yi ->Yps f=true ->QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->forall key,List.In key(strlit "heap_ptr"::dispatch_names) ->
FLOOKUP(globals z)key=FLOOKUP(globals x)key.
Proof.
intros C Fee(vs & Args & Lookup & Tick)Run key I.
assert(Check:YcmQ body=true).
{ unfold Yps in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- pose proof(Yai x _ _ _ _ _ _ _ _ C(eq_refl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))Lookup)as ->;exact(proj1 fee_names_checked).
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;exact(proj2 fee_names_checked). }
unfold YcmQ in Check;rewrite forallb_forall in Check.
exact(YbD key _(Ybw key 4)body(Check key I)(set_locals ls(dec_clock x))z r C Run).
Qed.

Import Qaz3 Qaeq QaxU.
Definition Yb6q(q:prog 64):=match q with
|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account")
|_=>false end.
Definition Y9Z(q:prog 64):=match q with
|Call _ name[Var Local k]=>bool_decide(name=strlit "warm_address") &&bool_decide(k=strlit "daddr")
|_=>false end.
Definition Y00 q f:=negb(Yyh f) || bool_decide(f=strlit "compute_jumpdests") ||
YWz q ||Yb6q q.
Definition YNV q f:=negb(Yyh f) ||YbFo q ||Y9Z q.
Example dispatch_phase_plans:
site_invariant_check(fun q=>copy_leaf q ||YaAS q)(fun q f=>outside_copy f &&Y00 q f)YaF=true /\
site_invariant_check(fun q=>false ||YaAS q)(fun q f=>outside_copy f &&YNV q f)Yj8=true.
Proof.
vm_compute;split;try reflexivity.
match goal with |-context[?d(?left = ?right)]=>destruct(d(left=right));[reflexivity|congruence]end.
Qed.







Import Qbc Qh5 QbC.
End QFo.

Module Qalu.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QcU QhX.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
(YZ s bs tx msg fence first owns /\
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>if warm then Ycr parts records zones packet bytes /\YzQ s h parts records zones msg
else Ycr parts records zones packet bytes)).

Theorem Yc46(warm:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->registered_by_mode warm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
registered_by_mode warm t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros OldPrefix M(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Extra & IX)H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold Yo in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg[L U];destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Away).
destruct(Ycu s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span(G(strlit "bs")ltac:(cbn;tauto)) (G(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
assert(Dt:YcF t top dir parts records zones).
{ eapply(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop(proj1 Span) (or_introl eq_refl) (G(strlit "bal_accounts")ltac:(cbn;tauto))).
intros b k Piece a[L U];pose proof(Yun s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b k Piece).
destruct(YmL s hp dir parts records zones Dir b k Piece)as(_ & _ & End);apply Keep;lia. }
assert(Move:forall r,Yay s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->Yay t top r).
{ intros r(Base & W & Wide & Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte Kept). }
assert(Ix:Yay t top index).
{ apply(Move index Ready);intros b k a S[L U];pose proof(Yc1 s hp index b k Ready S).
destruct Ready as(Base & W & Wide & Live);pose proof(YgU s hp _ _ _ _ Live Base Wide b k S)as(_ & _ & End);apply Keep;lia. }
assert(ExtraT:(if warm then Ycr parts records zones packet bytes /\YzQ t top parts records zones msg
else Ycr parts records zones packet bytes)).
{ destruct warm;[destruct Extra as(Packet & Heat);split;[exact Packet|]|exact Extra].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YaiY s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply Yki;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.

Qed.





Theorem YgQV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(bytes:N)msg fence first hp top lo(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->Ybr s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ybr t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof. apply(Yc46 false). Qed.
End Qalu.

Module QaiC.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Import QaIn Qagv Qk2.
Theorem Yb02 {F}(s t:state 64 F)msg hp(top:word 64)index warm:
YbA s msg ->Yo s hp ->w2n msg+176<=w2n hp ->w2n hp<=w2n top ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
Yay s hp index ->List.Forall2(YaP s msg)message_access_rows warm ->
(forall r,List.In r warm ->Ybb s hp r) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,YA msg 176 a ->memory t a=memory s a) ->
(forall b k a,YV index b k ->YA b k a ->memory t a=memory s a) ->
(forall r,List.In r warm ->forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->
YbA t msg.
Proof.
intros S Ptr Limit Grow Name Nt Ready Bound Live Dom Byte Msg Ix W.
refine(YezN s t msg hp top index index warm S Ptr Limit Name Ready(eq_trans Nt Name)_ eq_refl(or_introl eq_refl)Bound _ Live _).
- destruct Ready as(L & Fit & Wide & Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(Yfr s t hp top _ _ _(table_lanes index)_ Old Grow Fit eq_refl Dom Byte Ix).
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Msg)|exact Bound].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Live r I)as(L & Fit & Wide & Old);split;[exact L|split;[exact Fit|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes r)_ Old Grow Fit eq_refl Dom Byte(W r I)).
Qed.
End QaiC.

Module QagL.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Import QaIn Qagv Qk2.
Import QaiC Qa6 Qf8.
Theorem YcCB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->Yah bs tx ->w2n key+52<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n key \/w2n key+52<=w2n a ->memory t a=memory s a) ->YbA t msg.
Proof.
intros owns key((h & os & fs & ws & Ph & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & More) &
hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest)Stable(Before & After)Early Names Dom Byte W.
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as <-.
change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
refine(Yb02 s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name ltac:(now rewrite Names)Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L E];apply W;right;lia.
- intros b k a Seg[L E];pose proof(Yc1 s hp index b k Ready Seg);apply W;right;lia.
- intros r I b k a Seg[L E];apply W;destruct(proj2(proj1 Gr r(in_or_app _ _ _(or_intror I)))key 64 b k Own Seg);[right|left];lia.
Qed.
End QagL.

Module QbXu.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QdL QmF Qfn Qah QOr.
Local Abbreviation allocation:=(Yhh false).
Import QaIn Qagv Qk2.
Import QaiC.
Theorem YgQX {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp(top:word 64)lo:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->Yo s hp ->w2n hp<=w2n top ->lo<=w2n bs ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->memory t a=memory s a) ->
YbA t msg.
Proof.
intros owns(Rt & h & parts & records & zones & old & fresh & index & Ph & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest)S H Grow Low IxLo Before Hi Nt Dom Byte Keep.
destruct Rt as(h0 & os & fs & ws & P0 & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & More).
unfold Yo in H,Ph,P0;rewrite H in Ph,P0;injection Ph as <-;injection P0 as <-.
assert(Buf:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybp;right;right;right;right;right;auto. }
refine(Yb02 s t msg hp top index ws S H ltac:(lia)Grow Name Nt Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a[L U];apply Keep;try lia;right;lia.
- intros b k a Seg[L U];pose proof(Yc1 s hp index b k Ready Seg).
apply Keep;try lia;destruct(Scratch buf 64 b k(conj eq_refl eq_refl)Seg);[right|left];lia.
- intros r I b k a Seg[L U];destruct(proj1 Gr r(in_or_app _ _ _(or_intror I)))as((Base & W & Wide & Live) & Avoid).
destruct(Ycu s hp _ _ _ _ Live Base Wide b k Seg)as(Lb & Min & End).
pose proof(Avoid _ _ _ _ Prefix Seg)as Pos;unfold YS in Pos;change(w2n(n2w 88:word 64))with 88 in Pos.
apply Keep;try lia;destruct(Avoid _ _ _ _ Buf Seg);[right|left];lia.
Qed.
End QbXu.

Module Qa2Z.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qfn QbXu.
Theorem YaFa input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YbA en msg ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YbA last msg.
Proof.
intros owns D start At Nib lo L F I U P Inv Before HiBuf Stable Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YgQX en last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp lo Inv Stable Hp(N.le_refl _)L I Before HiBuf _ Dom Byte _).
- exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- intros a Low End _;exact(Old a Low End).
Qed.
End Qa2Z.

Module QakR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Import QA8 Qcp QcG QyS QcI Qdg Qd8.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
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
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.

Import QiB.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import Qpq Qtg QhG.
Import Qxk Q3z Qw3 Qee Qff QaL Qa0 Qj6 Qpp QtS QaV.
Import list.
Import extra.
Import Qaiz QA8 Qam QY.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs QG Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Import Qae QBn QbK QvL Qai QbG Qww Qs1 QfO Qtg.
Import QiN QBt QO2 Qbv QN5 Qi9 QaQ Qaj Qaz0 QfU Qaw QZ Qad Qau.
Import SourceSemantics.
Import Qxf Qcl Qaw QaV Qaa Qqv QacV Qj6.


Import QcG Qd8 QcL QfO.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq QZ.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qtl.
Import Qf0 QaZ Qir QaT.
Import QhN Qcv Qbe QN5 QbU Qd1 Qbv Qao Qaf Qag Qbw Qjb.
Import QiM QauB QqC Qbb QhG QbD.
Import QaD2.
Import QaIf Qy7.
Import Qam QY Qct Qby QaQ Qavj QTv Qez Qba Qcs QhV Qss Qab QO2 Qt4 Qdy.
Import Qai.

Import Qcp Qev Qx0 Qah.
Import Base.
Import Qlj QN9 Qcn QcX Qmd Qcs Qcp Qcm QaN Qai QaS Qah Qax Qfl QQ QG QJ Qaf QN QT Qbi Qab Qaa Qaj Qau Qad Qaw Qae Qan Qdj QaAf QAY.
Import Qxk.
Import panLang.

Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
 
Local Transparent evaluate Yi guestAst.










Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YfjV {F} mark parent(wrapper u:state 64 F)q:
Ypz mark parent ->excludes_site(YhI mark(Yi6 mark))(fun _=>true)root_read=true ->
mark root_read=false ->collect_sites(Yi6 mark)root_read=[] ->code wrapper=Yi ->
reached root_read wrapper q u ->mark q=true ->
exists x,reached root_read wrapper parent x /\child_run parent x q u.
Proof.
intros((D & P) & Only & _)Good Off Empty C At Mark.
destruct(Ygb mark _ _ D P root_read wrapper u q C Good Off At Mark)
as(b & x & Visit & Edge & [Here|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(Yc9 _ _ _ _ _ C Visit Here)as I.
unfold YeS in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(Ya23(Yi6 mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YhqE {F}(wrapper caller:state 64 F)base call tail name n mark seqmark allocmark:
let seq:=Seq call tail in let bind:=Ya63 name n seq in
Ypz mark seq ->Ypz seqmark bind ->
excludes_site(YhI mark(Yi6 mark))(fun _=>true)root_read=true ->
excludes_site(YhI seqmark(Yi6 seqmark))(fun _=>true)root_read=true ->
mark root_read=false ->seqmark root_read=false ->mark call=true ->seqmark seq=true ->
allocmark bind=true ->(forallb(YaE allocmark Qct.writer_family)(functions guestAst)=true) ->
collect_sites(Yi6 mark)root_read=[] ->collect_sites(Yi6 seqmark)root_read=[] ->YBT root_read=true ->
tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yy ->reached root_read wrapper call caller ->
exists dst,Ya caller name dst /\w2n base<=w2n dst /\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table S1 S2 FloorCheck Neq Diff Fit C Base Limit At.
destruct(YfjV mark seq wrapper caller call Parent Ex Off S1 C At Hit)as(mid & Visit & Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(YfjV seqmark bind wrapper mid seq Grand Gex Goff S2 C Visit Ghit)as(en & Alloc & Step).
destruct(Yo8 allocmark root_read wrapper en bind(w2n base)Table C FloorCheck(ex_intro _ base(conj Base(conj(N.le_refl _)Limit)))Alloc Mark)as(hp & Pointer & Low & Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,Ya63 in Step;inversion Step;subst;
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & A & L & _);injection A as <- end.
all:unfold lookup_code in L;rewrite Ce,Yet in L;destruct(_ && _)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>
destruct(YdK st z(n2w n)rv Ce eq_refl Call)as(dst & Old & Room & End & -> & _)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as <-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.

Theorem Yi0h {F}(wrapper caller:state 64 F)base:
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yy ->reached root_read wrapper YI0 caller ->
exists dst,Ya caller(strlit "h")dst /\w2n base<=w2n dst /\w2n dst+32<=w2n Yy.
Proof.
apply(YhqE wrapper caller base YI0 hash_tail(strlit "h")32 hash_site Yb0g YbHE);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.
Theorem YimE {F}(wrapper caller:state 64 F)base:
code wrapper=Yi ->Yo wrapper base ->
w2n base<=w2n Yy ->reached root_read wrapper Yvd caller ->
exists dst,Ya caller(strlit "a")dst /\w2n base<=w2n dst /\w2n dst+56<=w2n Yy.
Proof.
apply(YhqE wrapper caller base Yvd decode_tail(strlit "a")56 YGl Ybqc YbXk);
first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|reflexivity|vm_compute;discriminate].
Qed.

 
Local Transparent evaluate Yi guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque Yi.


Local Opaque Yi.











Open Scope N_scope.



























Open Scope N_scope.
Local Opaque evaluate Yi guestAst.






Example only_witness_hash_sr:forallb(YaE YaIT YnV)(functions guestAst)=true /\excludes_site YaIT YnV root_read=true.
Proof. split;[exact(proj1 only_dispatch_hash)|vm_compute;reflexivity]. Qed.
Lemma YhqI {F}(en s:state 64 F)p args:code en=Yi ->reached root_read en p s ->
YJ p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(YaT _ _(proj1 only_witness_hash_sr)_ _ _ _ C(proj2 only_witness_hash_sr)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with YaIT ?p=false=>change(negb(hash_site p)=false)in Good end;
exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem YlPI {F}(start en:state 64 F)base addr p args initial:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root_read en ->
Yo en base ->w2n base<=w2n Yy ->w2n addr+8<=w2n base ->
w2n YF<=w2n addr ->YJ p(strlit "keccak256")args ->
YcC root_read en(Yl7 addr initial)p(strlit "keccak256")args.
Proof.
intros M Base WRoot Hp HiBase Bound Above Here s b ls rt r t At Own Enter Run Flow.
pose proof WRoot as Root.
set(frame:=Yij addr initial).
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
pose proof(YhqI en s p args(YN _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y5Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YmM 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Yi0h en s base(YN _ _(proj1 M)_ _ Root)Hp HiBase At)as(out & Out & Fresh & Fit).
change(w2n out+32<=scratchStart)in Fit.
destruct(YbQs start s YI0 M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n YF<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YalT=Some vs)in A;cbn[YalT extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yt1,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Yazs entry t Yc3 Yc2 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold YxZ,Yh8,YnM;repeat split;intros a Cell Over;change(a=addr)in Cell;subst a;lia.
Qed.

 
Local Transparent evaluate Yi guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque Yi.


Local Opaque Yi.











Open Scope N_scope.



























Open Scope N_scope.
Local Opaque evaluate Yi guestAst.






Theorem YlPn {F}(start wrapper s:state 64 F)base p args b ls rt:
code start=Yi ->reached QG.entry_call start root_read wrapper ->Yo wrapper base ->w2n base<=w2n Yy ->reached root_read wrapper p s ->
YJ p(strlit "decode_account_from_leaf")args ->
QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
exists dst,Ya(set_locals ls(dec_clock s))(strlit "acct_out")dst /\ w2n base<=w2n dst /\ w2n dst+56<=w2n Yy.
Proof.
intros C Wrapper Hp Fit Within Here Enter;pose proof(Yn _ _ _ _ _ _ Wrapper Within)as At.
assert(Mark:YGl p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl C At Mark)as ->.
destruct(YimE wrapper s base(YN _ _ C _ _ Wrapper)Hp Fit Within)as(dst & A & Low & End).
cbn[YJ]in Here;destruct Here as[_ <-].
destruct Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ At),Fn in Lookup.
cbn[decode_args extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "a")))with(FLOOKUP(locals s)(strlit "a"))in Args;rewrite A in Args.
destruct(eval s(RField 1(Var Local(strlit "leaf"))));try discriminate Args.
destruct(eval s(RField 2(Var Local(strlit "leaf"))));try discriminate Args.
injection Args as Vals.
rewrite <-Vals in Lookup.
destruct(_ && _)%bool in Lookup;[|discriminate Lookup].
exists dst;split;[|auto].
change(FLOOKUP ls(strlit "acct_out")=Some(ValWord dst)).
apply(f_equal(fun opt=>match opt with Some(_, (l,_))=>FLOOKUP l(strlit "acct_out")|None=>None end))in Lookup.
symmetry;exact Lookup.
Qed.

Theorem Yhqy {F}(start wrapper s:state 64 F)base lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start root_read wrapper ->Yo wrapper base ->w2n base<=w2n Yy ->
reached root_read wrapper Yvd s ->lower<=clock s ->
exists hp fp sp,YaL s hp fp sp /\ YbK hp fp sp /\ w2n base<=w2n hp.
Proof.
intros M B U P Wrapper Hp Fit Within Time.
assert(A:Y7 s).
{ refine(YkX YGl start s Yvd lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Wrapper Within)Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Yo8 YGl root_read wrapper s Yvd(w2n base)decoder_call_allocations(YN _ _(proj1 M)_ _ Wrapper)ltac:(vm_compute;reflexivity) (ex_intro _ base(conj Hp(conj(N.le_refl _)Fit)))Within eq_refl)as(h & H & L & _).
destruct A as(hp & fp & sp & V & O);destruct V as(Ptr & Fp & Sp).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-;exists h,fp,sp;split;[exact(conj H(conj Fp Sp))|auto].
Qed.
Theorem YlPl input ctxt s0 k(en last:state 64 _)base a lower result site args initial:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root_read en ->Yo en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->
YJ site(strlit "decode_account_from_leaf")args ->
YcC root_read en(Yl7 a initial)site(strlit "decode_account_from_leaf")args.
Proof.
intros D start Root Hp Hi Bound U P Run Cut Here u b ls rt r t Visit Prior Enter Exec Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
destruct(YlPn start en u base site args b ls rt(proj1 M)Root Hp Hi Visit Here Enter)as(out & Out & Low & End).
assert(Mat:YGl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(Y5Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
pose proof(YwH _ _ _ _ Visit)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(Yhqy start en u base lower M(Yad _ _ _ D)U P Root Hp Hi Visit ltac:(lia))as(h & fp & sc & Ptr & Ord & Floor).
assert(Cell:memory t a=memory u a).
{ refine(YeMi start u t Yvd args b ls rt r a out M(Yad _ _ _ D)All Here Enter(YZB input ctxt s0 k D)Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ Exec Flow).
exists h,fp,sc;split;[exact Ptr|split;[exact Ord|lia]]. }
unfold Yl7 in *;rewrite Cell;exact Prior.
Qed.

 
Local Transparent evaluate Yi guestAst.








Open Scope N_scope.
Local Opaque evaluate Yi.











Definition YcFX f:=bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "decode_account_from_leaf").
Definition Yd5H f:=bool_decide(f=strlit "key_to_nibbles").
Example witness_row_check_sr:YeM Yk6(call_frame_check YcFX Yd5H 16 16)root_read=true.
Proof. vm_compute;reflexivity. Qed.
Definition YlTs:=Eval vm_compute in grow_preparation 14[strlit "ws_get_account_optional"].
Definition Yd6w f:=existsb(fun g=>bool_decide(f=g))YlTs.


Definition Yhrg {F}(s:state 64 F)(a:word 64):=
(forall p f args,YcFX f=true ->YJ p f args ->
YcC root_read s(Yl7 a(memory s a))p f args) /\
(forall p st f args b ls rt,reached root_read s p st ->YJ p f args ->Yd5H f=true ->
QJ.entry_call st f args b ls rt ->YeI b(set_locals ls(dec_clock st))a).
Lemma YC4 {F}(s t:state 64 F)a rv:code s=Yi ->Yhrg s a ->
evaluate(root_read,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros C(Sem & Spatial)Run.
assert(P:YdX root_read s(Yl7 a(memory s a))root_read).
{ apply(YxF root_read s(Yl7 a(memory s a)) (Yws a(memory s a))Yk6(call_frame_check YcFX Yd5H 16 16));[| |exact witness_row_check_sr].
- intros q Pure u o z Site In E _;apply(Yws a(memory s a)u z);[|exact In].
exact(Ydf _(@YgZ F)q Pure u z o(YN _ _ C _ _ Site)E).
- intros p f args Good Here;exact(Yehg YcFX Yd5H 16 root_read s a C(memory s a)Sem Spatial 16 p f args Good Here). }
exact(P s _ t(reached_root _ _)eq_refl Run I).
Qed.



 
Local Transparent evaluate Yi guestAst.







Open Scope N_scope.





Local Opaque evaluate.

















Local Opaque Yi.


Local Opaque Yi.











Open Scope N_scope.


















Lemma YlPQ {F}(en s:state 64 F)p args:
code en=Yi ->reached root_read en p s ->YJ p(strlit "key_to_nibbles")args ->args=Ya00.
Proof.
intros C At Here;pose proof(YaT Yawm YnV(proj1 dispatch_key_arguments)
root_read en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yawm]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YNf)|_=>false end)=false)in Good;
apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K & N) & G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Lemma YhqS {F}(en s:state 64 F)site args b ls rt buf addr:
code en=Yi ->reached root_read en site s ->YJ site(strlit "key_to_nibbles")args ->
QJ.entry_call s(strlit "key_to_nibbles")args b ls rt ->FLOOKUP(globals s)YaD=Some(ValWord buf) ->
w2n buf+64<=w2n addr ->YeI b(set_locals ls(dec_clock s))addr.
Proof.
intros C At Here(vs & A & L & Tick)Buf Floor;pose proof(YlPQ en s site args C At Here)as ->.
change(FLOOKUP(globals s)YNf=Some(ValWord buf))in Buf.
cbn[Ya00 extra.OPT_MMAP eval]in A;rewrite Buf in A;destruct(FLOOKUP(locals s)(strlit "key_hash32"))as[v|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_key_to_nibbles,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply(YdHz _ buf(n2w 32)addr);try reflexivity;change(w2n buf+64<=w2n addr);lia.
Qed.
Example witness_nibble_key_sr:forallb(Qah.entry_ok YaD Yd6w)(functions guestAst)=true /\keeps_key YaD Yd6w root_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst Yi.
Theorem YDn input ctxt s0 k en last base nib a lower result:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root_read en ->Yo en base ->w2n base<=w2n Yy ->w2n a+8<=w2n base ->
FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n a ->w2n YF<=w2n a ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(root_read,en)=(Some(panSem.Return result),last) ->lower<=clock last ->Yhrg en a.
Proof.
intros D start Root Hp Limit Room Nib Below Sponge U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
split.
- intros p f args Sem Here;unfold YcFX in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f.
+ exact(YlPI start en base a p args(memory en a)M(Yad _ _ _ D)Root Hp Limit Room Sponge Here).
+ exact(YlPl input ctxt s0 k en last base a lower result p args(memory en a)D Root Hp Limit Room U P Run Time Here).
- intros p st f args b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yam YaD Yd6w(proj1 witness_nibble_key_sr)_ _ _ _ C(proj2 witness_nibble_key_sr)At))as K.
apply(YhqS en st p args b ls rt nib a C At Here Enter);[rewrite K;exact Nib|exact Below].
Qed.



 
Local Transparent evaluate Yi guestAst.










Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Local Example witness_decode_keeps_cache_pointer_sr:
keeps_key(strlit "ws")Ynx root_read=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ye1J input ctxt s0 k sys en last lower hp base ws item ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys root_read en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
Yo en base ->w2n hp<=w2n base<=w2n Yy ->
Yba start ws ->YbR en hp ws item ->
evaluate(root_read,en)=(Some(panSem.Return ret),last) ->lower<=clock last ->
exists stop,Yo last stop /\ w2n base<=w2n stop<=w2n Yy /\ YbR last stop ws item /\
(forall lo hi,YFu en ws hp lo hi ->YFu last ws hp lo hi) /\
YT7 start en last hp.
Proof.
intros D start Sys Visit Prior Saved H(Fit & Max)Workspace Cache Run Time.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(YN _ _ C _ _ At)as Ce.
pose proof Workspace as(Sponge & _ & _ & (nib & Startup & Room)).
assert(Ptr:FLOOKUP(globals en)YaD=Some(ValWord nib)).
{ rewrite(YjS input ctxt s0 k sys root_read en D Sys Visit);exact Startup. }
destruct(Yhk root_read en last(w2n base)ret Ce eq_refl eq_refl eq_refl
(ex_intro _ base(conj H(conj(N.le_refl _)Max)))Run)as(stop & Stop & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Yao _ _(proj1 decoder_keeps_ws) (root_read,en)Ce
witness_decode_keeps_cache_pointer_sr _ _ Run)as WsKeep.
assert(Wide:YT7 start en last hp).
{ split;[exact Dom|split;[exact Byte|]].
intros addr(Front & Below & (saved_nib & Binding & Old)).
rewrite Startup in Binding;injection Binding as <-.
apply(YC4 en last addr ret Ce);[|exact Run].
exact(YDn input ctxt s0 k en last base nib addr lower ret
D At H Max ltac:(lia)Ptr Old Front Prior Saved Run Time). }
assert(Keep:forall addr,w2n ws<=w2n addr ->w2n addr+8<=w2n hp ->memory last addr=memory en addr).
{ intros addr Above Below;apply(proj2(proj2 Wide)).
split;[lia|split;[exact Below|exists nib;split;[exact Startup|lia]]]. }
exists stop;split;[exact Stop|split;[exact Bounds|split]].
- exact(YDK en last hp stop ws item Cache ltac:(lia)Dom Byte WsKeep Keep).
- split;[|exact Wide].
intros lo hi Forest;exact(Yaou en last ws hp lo hi Forest WsKeep Keep).
Qed.
End QakR.

Module QajF.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import QakR.
Example witness_registration_names:forallb(fun key=>forallb(Qah.entry_ok key Yq1)(functions guestAst) &&
keeps_key key Yq1 after_block_read && keeps_key key Yq1(Yh guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode(warm:bool)body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(bytes:N)nib rv(owns:word 64->N->Prop):
(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(YC4 en last x rv C);[|exact Run].
apply(YDn input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(Yhk body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:Yf4 en).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity)_ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yc46 warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix(path_mapped _ _ _ _ M At)Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g Yq1 body=true)by(destruct Kind as[->| ->];assumption).
exact(Yao _ _ G(body,en)C K _ _ Run).
Qed.

Theorem Y65 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)nib rv(owns:word 64->N->Prop):
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof. apply(account_witness_mode true after_block_read);now left. Qed.

Theorem YcGB input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_tables last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intro owns;apply(Y65 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv owns).
left;left;left;unfold Ybp;right;right;right;right;right;auto.
Qed.
End QajF.

Module QQA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo QaU Qez QbB QaB.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Local Opaque functions keeps_key Qah.entry_ok YC7 forallb.
Import QPq Qcs QiO QhV.
Import Qaz.
Import QCG QbR Qzu.
Local Transparent Yi.
Import Qlj Qdj.
Theorem YkW input ctxt s0 k init en p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq init ->reached Yaq init p en ->
FLOOKUP(globals en)YaD=FLOOKUP(globals(YcA start))YaD.
Proof.
intros D start Init At.
assert(C:code start=Yi)by(change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)).
destruct output_workspace_checks as(_ & _ & _ & Closed & Root & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad Init)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _ C _ _ Reach)Stable(Yn _ _ _ _ _ _ Sub At))).
exact(Y3z input ctxt s0 k st D Reach).
Qed.
End QQA.
