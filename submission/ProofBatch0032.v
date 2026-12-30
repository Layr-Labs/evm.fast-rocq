From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0031 ProofBatch0024 ProofBatch0008 ProofBatch0004 ProofBatch0005 ProofBatch0028 ProofBatch0007 ProofBatch0023 ProofBatch0010 ProofBatch0029 ProofBatch0017 ProofBatch0003 ProofBatch0026 ProofBatch0006 ProofBatch0018 ProofBatch0009 ProofBatch0011 ProofBatch0001 ProofBatch0022 ProofBatch0030 ProofBatch0025 ProofBatch0015 ProofBatch0019 ProofBatch0016 ProofBatch0012 ProofBatch0013.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QbcU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qb1y.
Import QbmJ Qs8 Qb1z.
Definition Ybtz {F} tag(s:state 64 F):Prop:=match tag with
|Unknown=>True|Bytes=>exists w,Ya s(strlit "klen")w /\w2n w<=32
|Nibbles=>exists ptr n,FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ptr;ValWord n]) /\w2n n<=64
|InsertEntry=>exists n,Ya s(strlit "klen")n /\Ya s(strlit "level")(n2w 0) /\w2n n<=64 end.
Local Opaque Yi evaluate.
Lemma YhZ7 {F} (s u:state 64 F)tag key f args b ls sh v:
code s=Yi ->Ybtz tag s ->entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
Ybtz(Ydhe tag key f args)(set_var key v(set_locals(locals s)u)).
Proof.
intros C K(vs & Args & Look & _)E;destruct tag;cbn[Ydhe];try exact I.
destruct(_ && _)%bool eqn:Check;[|exact I].
apply andb_true_iff in Check as[Mark As];apply andb_true_iff in Mark as[Key Fn].
apply bool_decide_spec in Key,Fn;apply Yg0e in As;subst key f args.
destruct K as(len & L & Small);cbn[nibble_args List.map OPT_MMAP eval]in Args;rewrite L in Args.
destruct(FLOOKUP(locals s)(strlit "m"))as[m|],(FLOOKUP(locals s)(strlit "key"))as[k|];try discriminate Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],
(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as B Ls Sh;subst b ls sh.
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(B:Ya entry(strlit "klen")len)by(unfold entry,Ya;cbn[locals set_locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YlbE entry u len v B Small E)as(ptr & n & -> & Bound).
exists ptr,n;split;[cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma Yimh {F} (s:state 64 F)tag key val:Ybtz tag s ->
Ybtz(Ydhf tag key)(set_var key val s).
Proof.
destruct tag;cbn[Ydhf];try exact(fun _=>I).
intros(ptr & n & P & B);destruct(bool_decide _)eqn:K;[exact I|].
exists ptr,n;split;[|exact B];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Ne];[subst key;assert(T:bool_decide(strlit "nk"=strlit "nk")=true)by(apply bool_decide_spec;reflexivity);congruence|exact P].
Qed.
End QbcU.

Module QaK4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qb1y.
Import QbmJ Qs8 Qb1z.
Import QG QcfB QbcU QaCX QaNL Qdx QQ.
Local Opaque evaluate.
Lemma YjmX f ps b sh:FLOOKUP Yi f=Some(ps,(b,sh)) ->check_keys(Ya4n f)b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,sh)) ->check_keys(Ya4n f)b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_keys_checked as A.
rewrite forallb_forall in A;exact(A _ L).
Qed.
Local Opaque Yi.
Lemma Ygfn {F} (s:state 64 F)f args b ls sh:
code s=Yi ->QJ.entry_call s f args b ls sh ->check_keys(Ya4n f)b=true.
Proof.
intros C(vs & _ & Look & _);unfold lookup_code in Look;rewrite C in Look.
destruct(FLOOKUP Yi f)as[[ps[p rt]]|]eqn:D;[|discriminate Look].
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;exact(YjmX _ _ _ _ D).
Qed.
Lemma YjmS {F} (start s:state 64 F)tag kind f args b ls sh:
code start=Yi ->reached QG.entry_call start(Call kind f args)s ->
Ybtz tag s ->YdhT tag f args=true ->QJ.entry_call s f args b ls sh ->
Ybtz(Ya4n f)(set_locals ls(dec_clock s)).
Proof.
intros C Site K Ok Args;unfold Ya4n;destruct(bool_decide(f=strlit "mpt_set"))eqn:S.
- apply bool_decide_spec in S;subst f;exact(Ygcp start s kind args b ls sh C Site Args).
- destruct(bool_decide(f=strlit "_mpt_insert_node"))eqn:I;[|exact Logic.I].
apply bool_decide_spec in I;subst f;unfold YdhT in Ok.
change(match tag with Nibbles=>same_args args YdWw|_=>false end=true)in Ok.
destruct tag;try discriminate Ok;apply Yg0e in Ok;subst args.
destruct K as(ptr & n & P & Size);destruct(Yk8o s ptr n b ls sh P Args(YN _ _ C _ _ Site))as(_ & Len & Zero).
exists n;auto.
Qed.
Definition YksW {F} p(s:state 64 F):=exists tag,check_keys tag p=true /\Ybtz tag s.
Theorem Ygci {F} (start:state 64 F)p s:code start=Yi ->
reached QG.entry_call start p s ->YksW p s.
Proof.
intros C R;induction R.
- exists Unknown;split;reflexivity.
- destruct IHR as(tag & Syn & K).
pose proof(YN _ _ C _ _ R)as Code.
destruct H;cbn[check_keys]in Syn;apply andb_true_iff in Syn as[_ Syn].
+ exists(Ydhf tag x);split;[exact Syn|apply Yimh;exact K].
+ exists tag;apply andb_true_iff in Syn;tauto.
+ exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+ exists tag;destruct(negb _);apply andb_true_iff in Syn;tauto.
+ exists(Ya4n f);split;[eapply Ygfn;eassumption|].
eapply(YjmS start s tag kind f args body ls rt C R K);[|exact H].
destruct kind as[[dst[[exc[key h]]|]]|];try exact Syn;apply andb_true_iff in Syn;tauto.
+ pose proof(Ygfn s f args body ls rt Code H)as Ch.
exists(Ya4n f);split;[exact Ch|destruct(Ya4n f);try discriminate Syn;exact I].
+ exists Unknown;exact(conj Syn I).
+ exists Unknown;exact(conj Syn I).
+ exists Unknown;apply andb_true_iff in Syn;split;[tauto|exact I].
+ exists(Ydhe tag key f args);destruct(Ya4n f);try discriminate Syn;split;[exact Syn|].
exact(YhZ7 s u tag key f args body ls rt val Code K H H0).
Qed.
Theorem YdPc {F} (start s:state 64 F):code start=Yi ->
reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->
Ybtz InsertEntry s.
Proof.
intros C Site;destruct(Ygci start _ s C Site)as(tag & Syn & K).
assert(Sound:forall p,check_keys tag p=true ->YeBp p=true ->match tag with InsertEntry=>true|_=>false end=true).
{ intros p Q Sig;destruct p;cbn[check_keys]in Q;apply andb_true_iff in Q as[Mark _];rewrite Sig in Mark;exact Mark. }
pose proof(Sound _ Syn body_marked)as Mark;destruct tag;try discriminate Mark;exact K.
Qed.
End QaK4.

Module Qa88.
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
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Definition YbJ3(p:prog 64):=match p with
|DecCall k _ f[Op asm.Add[Var Local a;Var Local b]]_=> bool_decide(k=strlit "buf") && bool_decide(f=strlit "alloc") &&
bool_decide(a=strlit "hl") && bool_decide(b=strlit "payload")
|_=>false end.
Definition Ygn8 k f(args:list(exp 64)):=bool_decide(k=strlit "hl") && bool_decide(f=strlit "rlp_list_header_len") &&
same_args args[Var Local(strlit "payload")].
Fixpoint check_header fresh(p:prog 64):bool:=
(if YbJ3 p then fresh else true) &&
match p with
| Seq a b|If _ a b=>check_header false a && check_header false b
| While _ b|Dec _ _ _ b=>check_header false b
| DecCall k _ f args b=>check_header(Ygn8 k f args)b
| Call(Some(_,Some(_,(_,h))))_ _=>check_header false h
| _=>true end.






Local Opaque Yi.
End Qa88.

Module Qbd9.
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
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.








Definition payload_room {F} root(start:state 64 F):=forall s,reached root start YaVo s ->mapped s ->
forall n,Ya s(strlit "payload")n ->w2n n+9<dimword 64.
End Qbd9.

Module Qdh9.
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
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.
Import Qbd9.
Section HeaderPost.
Context {F:Type}.
Variable post:state 64 F->Prop.
Hypothesis installed:forall(s u:state 64 F)k f args b ls rt val,
code s=Yi ->Ygn8 k f args=true ->QJ.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
post(set_var k val(set_locals(locals s)u)).






End HeaderPost.
End Qdh9.

Module QboF.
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
Import QbmJ QaK4 Ql6 QG Qag7.
Import alist.
Import Qa88 Qaf.
Local Opaque Yi.
Import Qbd9.
Import Qdh9.
Import lemmas.




Lemma YiJ1 {F} (s:state 64 F)a b:Ya s(strlit "hl")a ->Ya s(strlit "payload")b ->
eval s Ya4f=Some(ValWord(a+b)%w).
Proof. intros A B;unfold Ya4f;cbn[eval extra.OPT_MMAP];rewrite A,B;
change(Some(@ValWord 64(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
End QboF.

Module Qa6o.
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
Import Qag7 Qm0 Ql6 QboF.
Import lemmas.
Definition Yaxr:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local YxJ]YaVo.
End Qa6o.

Module QaA0.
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
Import QfI QaY Qa0 Qjs Qd3 QcJ Qnm Qlt Qag Qjl.
Definition Ywk:=match Yj0 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq p _))))=>p|_=>panLang.Skip end.
Definition Ygrf:=[strlit "_node_needs_rlp"].
Lemma YcAx {F} p(s t:state 64 F)r:arithmetic_body(reader_env Ygrf)p=true ->
code s=Yi ->evaluate(p,s)=(r,t) ->memory t=memory s.
Proof.
intros Q C E;refine(f_equal fst(YRz _(YaAf Ygrf _)p Q s t r C E));vm_compute;reflexivity.
Qed.
Lemma Yk2s {F} (s t:state 64 F):
evaluate(While YauW child_step,s)=(None,t) ->exists i,Ya t(strlit "i")i.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t Fuel E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YauW)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active.
- destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Ywh child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction || discriminate E. }
pose proof(evaluate_clock _ _ _ _ Step)as Bound;cbn[clock dec_clock set_clock]in Bound.
exact(IH(clock mid)ltac:(lia)mid t eq_refl E).
- injection E as <-;unfold YauW,Yd2V,YdmT in G;cbn[local_arg eval extra.OPT_MMAP]in G.
destruct(FLOOKUP(locals s)(strlit "i"))as[[[i]| |]|]eqn:L;try discriminate G;exists i;exact L.
Qed.

Theorem Ycan {F} (s t:state 64 F)top a:
code s=Yi ->Ya s(strlit "top")top ->a<>(top+n2w 16)%w ->
evaluate(Ywk,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Code Top Away E.
destruct(YbfW _ _ _ _ _ E)as[Ext|Other].
- destruct(YbfW _ _ _ _ _ Ext)as[Take|Skip];[|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as <-;reflexivity].
destruct(Ya3 _ _ _ _ Take)as(u & Store & Tail).
lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(YcAx p u t None eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Store)Code)Tail)end.
exact(proj2(proj2(YbE s u _(panLang.Const(n2w 1))_(n2w 1) (Ybc s _ top(n2w 16)Top)eq_refl Store))a Away).
- destruct(YbfW _ _ _ _ _ Other)as[Take|Skip];[|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as <-;reflexivity].
destruct(YdH _ _ _ _ _ _ Take)as(v & u & Read & Run & ->).
destruct(Ya3 _ _ _ _ Run)as(mid & Loop & Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(While YauW child_step,entry)=(None,mid))in Loop.
destruct(Yk2s entry mid Loop)as(i & Idx).
assert(T:Ya mid(strlit "top")top).
{ unfold Ya;rewrite(Ybl(strlit "top")(While YauW child_step)eq_refl _ _ _ Loop I).
unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top. }
change(memory u a=memory s a);rewrite(proj2(proj2(YbE mid u _(Var Local(strlit "i"))_ i(Ybc mid _ top(n2w 16)T)Idx Store))a Away).
rewrite(YcAx(While YauW child_step)entry mid None eq_refl Code Loop);reflexivity.
Qed.

Import Qe5 QZ QaJ.
End QaA0.

Module Qn6.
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
Import Qm0 Qlt Qag.
Import Qo1 Qag7.
Import Qnm Qa6o QcJ.
Import QoA.
Import Qex QaY Qna Qol QaA0 QiC.
Lemma YbGR:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.



Definition Yamb:=match Ywk with If _ _ p=>p|_=>panLang.Skip end.
End Qn6.

Module QnI.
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
Definition Yats := match Yh guestFn__node_rlp_fill with
| DecCall _ _ _ _(DecCall _ _ _ _(Seq a(Seq b(Seq c(Seq d _))))) =>
Seq a(Seq b(Seq c d))
| _ => panLang.Skip end.

Example setup_keeps_scratch :
call_global_check(strlit "scratch_ptr") (preserves_key(strlit "scratch_ptr")16)Yats=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yc0K {F} (s t:state 64 F)fr node hp:
code s=Yi ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n Yy ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
evaluate(Yats,s)=(None,t) ->
YmP(set_var YbF(ValWord fr)t)fr[fr] /\
memory t(fr+n2w 8)%w=panSem.Word node /\Ya t(strlit "fr")fr.
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
pose proof(YbD _ _(Ybw _ 16)Yats setup_keeps_scratch s t _ C Run)as Scratch.
assert(FrT:Ya t(strlit "fr")fr)by(unfold Ya;rewrite(Ybl(strlit "fr")Yats eq_refl _ _ _ Run Logic.I);exact Fr).
destruct(Ya3 _ _ _ _ Run)as(x & A & R1).
destruct(Ya3 _ _ _ _ R1)as(y & B & R2).
destruct(Ya3 _ _ _ _ R2)as(u & D & Call).
destruct(header_store s x _ fr 0(panLang.Const(n2w 0)) (n2w 0)Fr eq_refl A)as(Lx & Gx & Mx).
assert(Fx:Ya x(strlit "fr")fr)by(unfold Ya;rewrite Lx;exact Fr).
assert(Nx:Ya x(strlit "node")node)by(unfold Ya;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8(Var Local(strlit "node"))node Fx Nx B)as(Ly & Gy & My).
assert(Fy:Ya y(strlit "fr")fr)by(unfold Ya;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16(panLang.Const(n2w 0)) (n2w 0)Fy eq_refl D)as(Lu & Gu & Mu).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & Args & Look & Exec & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as <-.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh)))in Look.
unfold lookup_code in Look;rewrite Cu,YbUy in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(FE:Ya entry(strlit "fr")fr)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(Ydjt entry z hp fr ret Cu HE Fit FE Exec)as Rest.
assert(End:w2n fr+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Lo:w2n Yy<=w2n fr)by(exact Low).
assert(Cells:forall off,off=0 \/off=8 ->memory z(fr+n2w off)%w=memory u(fr+n2w off)%w).
{ intros off Alt;apply Rest;try(unfold YaPS;right;rewrite Yq by lia;lia);
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Sep:forall i j,i<48 ->j<48 ->i<>j ->(fr+n2w i)%w<>(fr+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Root:memory z fr=panSem.Word(n2w 0)).
{ rewrite <-((proj1 WORD_ADD_0)fr)at 1;rewrite Cells by auto;rewrite Mu,My,Mx.
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 0 16 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 0 8 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _);congruence. }
assert(Child:memory z(fr+n2w 8)%w=panSem.Word node).
{ rewrite Cells by auto;rewrite Mu,My.
destruct(decide _)as[Bad|_];[exfalso;exact(Sep 8 16 ltac:(lia)ltac:(lia)ltac:(lia)Bad)|].
destruct(decide _);congruence. }
split;[|exact(conj Child FrT)].
split;[exact(eq_trans Scratch Sp)|split;[exact Low|split]].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[intro Eq;rewrite Eq in Low;change(2952790016<=0)in Low;lia|exact(conj Root Room)]].
Qed.
End QnI.

Module Qm1.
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
Import QnI Qaw Q9K.
Definition Yd4j f:=bool_decide(f=strlit "alloc" \/ f=strlit "scratch_alloc").
Definition walk_helpers:=fold_left Yp4 YcQd Yd4j.
Lemma YlIV {F}:@YMP F Yd4j.
Proof.
intros f H;apply bool_decide_spec in H;destruct H as[->| ->];[apply YbTH|].
intros vs pc ls sh Look s t ret M Arenas Run.
destruct(YdY _ _ _ _ _ _ _ _ YyY Look)as(n & _ & Arg & ->).
exact(YbyL(set_locals ls s)t n ret Arenas(proj1 M)Arg Run).
Qed.
Lemma Ydej {F}:@YMP F walk_helpers.
Proof. exact(@YbeR F _ _(@YlIV F)). Qed.
Example walk_arenas_checked:arena_check walk_helpers Yj0=true /\arena_check walk_helpers Yats=true.
Proof. vm_compute;auto. Qed.
Theorem YbSj {F}:@YaFp F Yj0.
Proof. exact(YvL _ Ydej _(proj1 walk_arenas_checked)). Qed.
Theorem Yc66 {F}:@YaFp F Yats.
Proof. exact(YvL _ Ydej _(proj2 walk_arenas_checked)). Qed.
End Qm1.

Module Qpe.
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
Import QnI.
Definition YkTW:=match Yats with Seq _(Seq _(Seq _ p))=>p|_=>panLang.Skip end.
Theorem Yjdn {F} (s t:state 64 F):code s=Yi ->
evaluate(YkTW,s)=(None,t) ->exists node,Ya s(strlit "node")node.
Proof.
intros C Call;destruct(YbI _ _ _ _ _ Call Logic.I)as
(vs & p & ls & rt & ret & z & Args & Look & Run & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "fr");Var Local(strlit "node")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "fr"))as[f|];[|discriminate].
destruct(FLOOKUP(locals s)(strlit "node"))as[n|]eqn:N;[|discriminate];injection Args as <-.
unfold lookup_code in Look;rewrite C,YbUy in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k & u & R & _).
lazymatch type of R with eval ?st _=_=>set(entry:=st)in R end.
assert(V:FLOOKUP(locals entry)(strlit "node")=Some n).
{ unfold entry;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
cbn[eval extra.OPT_MMAP]in R;rewrite V in R;destruct n as[[w]| |];try discriminate R.
exists w;exact N.
Qed.
End Qpe.

Module Qoh.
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
Import QnI.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Definition Yak9:=match Yh guestFn__node_rlp_fill with
|DecCall _ _ _ _(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Definition YKD:=match Yak9 with
|Seq _(Seq _(Seq _(Seq _(Dec _ _ _ p))))=>p|_=>panLang.Skip end.




Import Qaw.
End Qoh.

Module Qp9.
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
Definition YaW1(p:prog 64):=match p with
|Seq(While _(Dec k _ _ _))_=>bool_decide(k=strlit "nd")
|_=>false end.

Theorem YiMG {F} (s dest:state 64 F):
mapped s ->Y7 s ->
caller_path YaW1 YKD dest(Yh guestFn__node_rlp_fill)s ->
Y7 dest /\exists q node,YmP dest q[q] /\memory dest(q+n2w 8)%w=panSem.Word node.
Proof.
intros Map Arenas P;pose proof(proj1 Map)as C;pose proof Arenas as(hp & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & _).
destruct(YaCW _ _ _ _ _ _ _ _ _ eq_refl P)
as(p & ls & sh & rv & u & (vs & [= <-] & L & _) & Mark & Tail).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(YaCW _ _ _ _ _ _ _ _ _ eq_refl Tail)
as(pc & locals0 & rt & v & z & (vs & [= <-] & Look & _) & Alloc & Run).
unfold lookup_code in Look;change(code(set_var _ _ _))with(code s)in Look;rewrite C,YyY in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz.
pose proof(YP _ _ _ _ Alloc Map)as MapZ.
lazymatch type of Alloc with evaluate(_,?st)=_=>pose proof(YbyL st z(n2w 48)_ Arenas C eq_refl Alloc)as ArenaZ end.
apply(Yya(n2w 48)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p0 & low & Gp & Gf & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=Ypx(n2w 48)sp)in *;specialize(Room Order);change(w2n q+48<=w2n sp)in Room.
lazymatch type of Run with caller_path _ _ _ _ ?st=>set(entry:=st)in Run end.
assert(Q:Ya entry(strlit "fr")q).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact Hp. }

lazymatch type of Run with caller_path _ _ _(Seq ?a ?b)_=>destruct(YacM _ _ _ _ a b eq_refl Run)as(x & A & P1)end.
lazymatch type of P1 with caller_path _ _ _(Seq ?a ?b)_=>destruct(YacM _ _ _ _ a b eq_refl P1)as(y & B & P2)end.
lazymatch type of P2 with caller_path _ _ _(Seq ?a ?b)_=>destruct(YacM _ _ _ _ a b eq_refl P2)as(u & D & P3)end.
lazymatch type of P3 with caller_path _ _ _(Seq ?a ?b)_=>destruct(YacM _ _ _ _ a b eq_refl P3)as(last & Call & P4)end.
assert(Setup:evaluate(Yats,entry)=(None,last)).
{ eapply Qoh.normal_sequence;[exact A|eapply Qoh.normal_sequence;[exact B|eapply Qoh.normal_sequence;[exact D|exact Call]]]. }
pose proof(evaluate_code_invariant _ _ _ _ A)as Cx;pose proof(evaluate_code_invariant _ _ _ _ B)as Cy;pose proof(evaluate_code_invariant _ _ _ _ D)as Cu.
destruct(Yjdn u last(eq_trans Cu(eq_trans Cy(eq_trans Cx(eq_trans Cz C))))Call)as(node & Orig).
assert(Node:Ya entry(strlit "node")node).
{ unfold Ya in *;rewrite(proj1(Ybi _ _ _ _ D)),(proj1(Ybi _ _ _ _ B)),(proj1(Ybi _ _ _ _ A))in Orig;exact Orig. }
destruct(Yc0K entry last q node hp(eq_trans Cz C)Q Node S H Fit
ltac:(lia)ltac:(lia)Setup)as(Packed & Child & Fr).
pose proof(Yab0 YaW1 YKD dest last YbF One(Var Local(strlit "fr"))YKD q eq_refl Fr P4)as Final.
pose proof(YdFO YaW1 YKD _ _ eq_refl Final)as Eq.
subst dest;split;[exact(Yc66 entry last None MapZ ArenaZ Setup Logic.I)|];exists q,node;exact(conj Packed Child).
Qed.
End Qp9.

Module Qatr.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import Qdl.
Import QtR QMr Qdw.
Import QSJ QDR.
Import QboE.
Import QnG QpN.
Definition YUm(dst:word 64):=N.max(w2n dst)(heapEnd+31).
Definition reached_copy_cursor {F} (s:state 64 F) (dst len:word 64):=
exists x,w2n dst+x<=YUm dst /\Ya s(strlit "dst")dst /\Ya s(strlit "n")len /\Ya s(strlit "i")(n2w x).
Lemma YfwM {F} g p d dst len:
Ycem p=true ->store_body p=true ->
counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d<=32 ->YUm dst<dimword 64 ->
forall(s t:state 64 F),mapped s ->reached_copy_cursor s dst len ->evaluate(While g p,s)=(None,t) ->
reached_copy_cursor t dst len /\eval t g=Some(ValWord(n2w 0)).
Proof.
intros Head Ordinary Step Dst Len Stride Fit s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> t M Cursor E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]eqn:Guard;try discriminate E.
destruct(negb _)eqn:Go;[|apply Bool.negb_false_iff in Go;apply bool_decide_spec in Go;subst w;injection E as <-;auto].
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Yapp p(dec_clock s)Ordinary)as Done;rewrite Body in Done;destruct r;contradiction || discriminate E. }
destruct Cursor as(x & Limit & D & Nn & I).
destruct(YetX p(dec_clock s)u Head(proj2 M)Body)as(w' & A & Inside).
rewrite(YcO1(dec_clock s)dst(n2w x)D I)in A;injection A as <-;rewrite Yq in Inside by lia.
assert(New:reached_copy_cursor u dst len).
{ exists(x+d);split;[unfold YUm;lia|].
pose proof(Yor _ p _ Dst(dec_clock s)_ D)as D';pose proof(Yor _ p _ Len(dec_clock s)_ Nn)as N';pose proof(Yor _ p _ Step(dec_clock s)_ I)as I'.
rewrite Body in D',N',I';cbn[Yuo]in D',N',I';rewrite(proj1 WORD_ADD_0)in D',N';rewrite word_add_n2w in I';auto. }
pose proof(evaluate_clock _ _ _ _ Body)as Fuel;change(clock u<=clock s-1)in Fuel.
exact(IH(clock u)ltac:(lia)u eq_refl t(YP _ _ _ _ Body M)New E).
Qed.

Definition Ycju {F} dst len p:=@YboH F p /\forall(s t:state 64 F),mapped s ->
reached_copy_cursor s dst len ->evaluate(p,s)=(None,t) ->reached_copy_cursor t dst len.
Lemma YeHG {F} g p d dst len:Ycem p=true ->store_body p=true ->
counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->
0<d<=32 ->YUm dst<dimword 64 ->@Ycju F dst len(While g p).
Proof.
intros H O I D Nn S Fit;split;[apply YaUc,O|intros s t M C E;exact(proj1(YfwM _ _ _ _ _ H O I D Nn S Fit _ _ M C E))].
Qed.
Lemma YjSo {F} dst len g p q:@Ycju F dst len p ->@Ycju F dst len q ->
@Ycju F dst len(If g(Seq p q)Skip).
Proof.
intros(Np & P) (Nq & Q);split.
- intros s t v E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[|rewrite evaluate_eqn in E;discriminate E].
destruct(Ydl _ _ _ _ _ Np E)as(u & _ & B);exact(Nq _ _ _ B).
- intros s t M C E;destruct(YpI _ _ _ _ E)as[(v & _ & _ & Both)| ->];[|exact C].
destruct(Ya3 _ _ _ _ Both)as(u & A & B);exact(Q _ _(YP _ _ _ _ A M)(P _ _ M C A)B).
Qed.

Theorem Ybpv {F} (s t:state 64 F)dst len ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->YUm dst<dimword 64 ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
w2n dst+w2n len<=YUm dst.
Proof.
intros M D Len Fit E;change(Yh guestFn_memcpy)with(Y2b(strlit "i")(strlit "n")YAh)in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero & final & [= <-] & Body & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
assert(C:reached_copy_cursor start dst len).
{ exists 0;split;[unfold YUm;lia|unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto]. }
set(i:=strlit "i");set(n:=strlit "n").
assert(Wide:@Ycju F dst len(If(alignment_test YAh)(Seq(chunk i n 32(wide_block YAh))(chunk i n 8(word_block YAh)))Skip)).
{ apply YjSo;[apply(YeHG _ _ 32)|apply(YeHG _ _ 8)];try reflexivity;try exact Fit;lia. }
destruct Wide as(No & Wide);destruct(Ydl _ _ _ _ _ No Body)as(u & Phase & Rest).
pose proof(Wide start u M C Phase)as Cu;pose proof(YP _ start _ _ Phase M)as Mu.
assert(Bytes:@Ycju F dst len(chunk i n 8(byte_block YAh)))by(apply(YeHG _ _ 8);try reflexivity;try exact Fit;lia).
destruct Bytes as(NoByte & Bytes);destruct(Ydl _ _ _ _ _ NoByte Rest)as(z & Phase2 & Last).
pose proof(Bytes _ _ Mu Cu Phase2)as Cz;pose proof(YP _ _ _ _ Phase2 Mu)as Mz.
destruct(Ydl _ _ _ _ _(YaUc _(last_byte YAh)eq_refl)Last)as(v & LastLoop & _).
destruct(YfwM(chunk_guard i n 1 false) (last_byte YAh)1 dst len eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(lia)Fit z v Mz Cz LastLoop)
as((x & Bound & _ & Nv & Iv) & Exit).
change(eval v(Cmp asm.Lower(Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0)))in Exit;cbn[eval]in Exit;rewrite Iv,Nv in Exit;cbn[ValWord asm.word_cmp]in Exit;rewrite word_lo_w2n,w2n_n2w,N.mod_small in Exit by lia.
destruct(x <? w2n len)eqn:Less;[discriminate Exit|apply N.ltb_ge in Less;lia].
Qed.
End Qatr.

Module Qb1A.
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
Import QN QT QU Qwi Qzp QbN Qfb QaY QaF Qbc QA2 QcE QdQ QZ QaX Qav QaKt Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import Qakt QKa Qb1h.
Fixpoint be_width(fuel:nat) (w:word 64):N:=match fuel with
|O=>0|S rest=>if bool_decide(w=n2w 0)then 0 else 1+be_width rest(word_lsr w 8)end.
Lemma YiEb {F} (fuel:nat):forall(s t:state 64 F)w n,
Ya s(strlit "v")w ->Ya s(strlit "n")(n2w n) ->w2n w<256^(N.of_nat fuel) ->
evaluate(YbCH,s)=(None,t) ->Ya t(strlit "n")(n2w(n+be_width fuel w)).
Proof.
induction fuel as[|fuel IH].
{ intros s t w n W Count B Run;assert(Z:w=n2w 0)by(apply word_eq_w2n;change(w2n w=0);change(w2n w<1)in B;lia);subst w.
unfold YbCH in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body YaXl eval]in Run;rewrite W in Run;change((@None(result 64),s)=(None,t))in Run;injection Run as <-;cbn[be_width];rewrite N.add_0_r;exact Count. }
intros s t w n W Count Bound E;unfold YbCH in E;rewrite evaluate_eqn in E;cbn[evaluate_body YaXl eval]in E;rewrite W in E;cbn[ValWord asm.word_cmp]in E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as <-;cbn[be_width];rewrite Z,N.add_0_r;exact Count.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
assert(Nz:0<w2n w)by(destruct(N.eq_dec(w2n w)0)as[Q|];[assert(w=n2w 0)as Eq by(apply word_eq_w2n;exact Q);apply(proj2(bool_decide_spec _))in Eq;congruence|lia]).
assert(Small:w2n(word_lsr w 8)<256^(N.of_nat fuel)).
{ rewrite w2n_lsr;apply N.Div0.div_lt_upper_bound;rewrite Nat2N.inj_succ,N.pow_succ_r' in Bound;exact Bound. }
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(b:=Seq(Ya9y(strlit "v"))(Ya2i guestFn_rlp_be_len))in *.
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(YY6 b eq_refl _ _ _ Body);destruct r;contradiction || discriminate E. }
pose proof(Ye7C(strlit "v") (Ya2i guestFn_rlp_be_len) (dec_clock s)w W eq_refl)as V;fold b in V;rewrite Body in V.
pose proof(Yor(strlit "n")b 1 eq_refl(dec_clock s) (n2w n)Count)as Inc;rewrite Body in Inc;cbn[Yuo]in Inc;rewrite word_add_n2w in Inc.
cbn[be_width];rewrite Z,N.add_assoc;exact(IH u t _(n+1)V Inc Small E).
Qed.

Local Opaque be_width.
Theorem Yerv {F} (s t:state 64 F)w ret:
Ya s(strlit "v")w ->evaluate(Yh guestFn_rlp_be_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(be_width 8 w)).
Proof.
intros W E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & [= <-] & Run & ->).
destruct(Ydl _ _ _ _ _(fun a b w=>Ybb5 _(Seq(Ya9y(strlit "v"))(Ya2i guestFn_rlp_be_len))a b w eq_refl)Run)as(u & Loop & Ret).
set(start:=set_var(strlit "n")(ValWord(n2w 0))s)in *.
assert(V:Ya start(strlit "v")w)by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Nn:Ya start(strlit "n")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YiEb 8 start u w 0 V Nn(w2n_lt w)Loop)as L;change(Ya u(strlit "n")(n2w(be_width 8 w)))in L;remember(be_width 8 w)as size in *.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite L in Ret;destruct(_ <=? _)in Ret;[injection Ret as -> _|discriminate Ret];reflexivity.
Qed.
End Qb1A.

Module Qaeb.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qakt Qat.
Import Qb1A.
Local Opaque be_width.
Definition Yj4(w:word 64):=if asm.word_cmp asm.NotLower(n2w 55)w then 1 else 1+be_width 8 w.
Lemma length_guard {F} (s:state 64 F)w:Ya s(strlit "n")w ->
eval s(Cmp asm.NotLower(Const(n2w 55))(loc "n"))=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)w then n2w 1 else n2w 0)).
Proof. intro Nn;cbn[eval loc];rewrite Nn;reflexivity. Qed.
Lemma YfU3 {F} (s t:state 64 F)len ret:
code s=Yi ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_rlp_header_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(Yj4 len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_header_len body evaluate_body]in E;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?guard]=>assert(G:eval s guard=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0)))by exact(length_guard s len Nn);rewrite G in E end;unfold Yj4;destruct(asm.word_cmp asm.NotLower(n2w 55)len);cbn[ValWord]in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as <- _;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & L & Measure & End & _).
cbn[OPT_MMAP eval]in Args;rewrite Nn in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(V:Ya entry(strlit "v")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yerv entry z len val V Measure)as ->;set(n:=be_width 8 len)in *.
lazymatch type of End with evaluate(_,?st)=_=>set(resumed:=st)in * end.
assert(R:eval resumed(Op asm.Add[Const(n2w 1);loc "ll"])=Some(ValWord(n2w(1+n)))).
{ unfold resumed;cbn[eval OPT_MMAP loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(@ValWord 64(n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
exact(proj1(Yly _ _ _ _ _ R End)).
Qed.
Theorem YcPH {F} (s t:state 64 F)len ret:code s=Yi ->Ya s(strlit "payload_len")len ->
evaluate(Yh guestFn_rlp_list_header_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(Yj4 len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_list_header_len body evaluate_body OPT_MMAP eval]in E;rewrite Nn in E;cbn[OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "rlp_header_len")=Some([(strlit "n",One)],(Yh guestFn_rlp_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool in E;[|discriminate E].
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh _,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_rlp_header_len,entry))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
apply(YfU3 entry u len ret C);[unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Run].
Qed.
End Qaeb.

Module QawB.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import QaP Qb1A Qaeb Qfk.
Local Opaque be_width.
Lemma Yi2p {F} prefix key(s t:state 64 F)n ret:
Ya s(strlit "ll")(n2w n) ->evaluate(YdXJ prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+n)).
Proof.
intros L E;destruct(Y9I _ _ _ _ _ _ E)as(u & Store & Rest).
destruct(YaB(YbMO key)Ycd7 u t ret eq_refl Rest)as(z & Copy & Ret).
assert(Lz:Ya z(strlit "ll")(n2w n)).
{ unfold Ya;rewrite(Ybl(strlit "ll") (YbMO key)eq_refl _ _ _ Copy Logic.I).
rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;
repeat match type of Store with context[match ?v with _=>_ end]=>destruct v in Store;try discriminate Store end;
injection Store as <-;exact L. }
refine(proj1(Yly z t _ _ ret _ Ret)).
cbn[eval loc OPT_MMAP];rewrite Lz;change(Some(ValWord((n2w 1:word 64)+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Lemma YjEa {F} prefix key(s t:state 64 F)w ret:
code s=Yi ->Ya s key w ->
evaluate(Ycsr prefix key,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(1+be_width 8 w)).
Proof.
intros C W Long.
destruct(Ya8 _ _ _ _ _ _ _ _ Long)as(vs & pc & ls & sh & len & mid & last & Args & Look & Measure & Write & ->).
change(OPT_MMAP(eval s)[Var Local key]=Some vs)in Args;cbn[OPT_MMAP loc eval]in Args;rewrite W in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yerv entry mid w len V Measure)as ->.
lazymatch type of Write with evaluate(_,?st)=_=>apply(Yi2p prefix key st last(be_width 8 w)ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Write]end.
Qed.
Theorem Yhsv {F} (s t:state 64 F)len ret:
code s=Yi ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_rlp_write_header,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Yj4 len)).
Proof.
intros C Nn E;rewrite evaluate_eqn in E;cbn[Yh guestFn_rlp_write_header body evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if asm.word_cmp asm.NotLower(n2w 55)len then n2w 1 else n2w 0)))by exact(length_guard s len Nn);rewrite G in E end.
unfold Yj4;destruct(asm.word_cmp asm.NotLower(n2w 55)len);cbn[ValWord]in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(evaluate(Seq(StoreByte _ _)_,s))as[[r|]u]eqn:Short;[injection E as -> ->|].
+ destruct(Y9I _ _ _ _ _ _ Short)as(z & _ & R);rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;injection R as <- _;reflexivity.
+ exfalso;destruct(QaY.Ya3 _ _ _ _ Short)as(z & _ & R);rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;discriminate R.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
exact(YjEa(Op asm.Add[loc "base";Const(n2w 55);loc "ll"]) (strlit "n")s t len ret C Nn E).
Qed.
End QawB.

Module Qagp.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QT QN Qfk Qakt.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.

Import Qbc QawB Qaeb Qb1A Ql6.
Theorem YiEp {F} (s t:state 64 F)dst len ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "payload_len")len ->w2n dst+9<=dimword 64 ->
evaluate(Yh guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(Yj4 len)) /\Ybq1 s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body OPT_MMAP eval]in Tail;rewrite D,L in Tail;cbn[OPTION_BIND]in Tail.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0)in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(Yh _,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_rlp_write_header,entry))as[[r|]z]eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _)in Tail;[discriminate Tail|injection Tail as -> <-].
split;[apply(Yhsv entry z len ret C)|apply(Yc6Q entry z dst len ret C)];try assumption;
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma Yece fuel w:be_width fuel w<=N.of_nat fuel.
Proof. revert w;induction fuel as[|fuel IH];intro w;[reflexivity|cbn[be_width];rewrite Nat2N.inj_succ;destruct(bool_decide _);[lia|specialize(IH(word_lsr w 8));lia]]. Qed.
Lemma YaOo len:1<=Yj4 len<=9.
Proof. unfold Yj4;pose proof(Yece 8 len);change(N.of_nat 8)with 8 in *;destruct(asm.word_cmp _ _ _);lia. Qed.
End Qagp.

Module QawC.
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
Import Qb1A Qaeb Qagp.
Definition YbnN(n first:word 64):=bool_decide(n=n2w 1) && (first<+n2w 128)%w.
Definition Yqo(n first:word 64):=if YbnN n first then 1 else Yj4 n+w2n n.
Local Opaque Yj4.
Lemma Yerw {F} (s t:state 64 F)n first ret:
code s=Yi ->Ya s(strlit "n")n ->Ya s(strlit "first_byte")first ->
evaluate(Yh guestFn_rlp_bytes_encoded_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(Yqo n first)).
Proof.
intros C Nn Fb E;let p:=eval hnf in(Yh guestFn_rlp_bytes_encoded_len)in change(evaluate(p,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>assert(G:eval s g=Some(ValWord(if YbnN n first then n2w 1 else n2w 0)))by
(cbn[eval extra.OPT_MMAP];rewrite Nn,Fb;unfold YbnN;cbn[ValWord asm.word_cmp];
destruct(bool_decide(n=n2w 1)),((first<+n2w 128)%w);reflexivity);rewrite G in E end.
unfold Yqo;destruct(YbnN n first);cbn[ValWord]in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;injection E as <- _;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & u & Args & Look & Call & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nn in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "rlp_header_len")=Some([(strlit "n",One)],(Yh guestFn_rlp_header_len,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(YdY _ _ _ _ _ _ _ _ D Look)as(v & [= <-] & Arg & ->).
pose proof(YfU3(set_locals ls(dec_clock s))z n val C Arg Call)as ->;set(h:=Yj4 n)in *.
apply Yuw in End;cbn[eval extra.OPT_MMAP set_var set_locals locals]in End;rewrite !FLOOKUP_UPDATE in End.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n))in Nn.
cbn in End;rewrite Nn in End;change(Some(@ValWord 64(n2w h+(n+n2w 0))%w)=Some ret)in End.
injection End as <-;rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity.
Qed.
End QawC.

Module QapQ.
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
Import Qb1A Qaeb Qagp.
Import QawC QbN QaY.
Definition Ya4l {F} (s:state 64 F)key(n first:word 64):=
if(n2w 0<+n)%w then eval s(LoadByte(Var Local key))=Some(ValWord first)else first=n2w 0.
Lemma YjD7 {F} (s mid:state 64 F)n first:
Ya s(strlit "n")n ->Ya4l s(strlit "p")n first ->
let entry:=set_var(strlit "fb")(ValWord(n2w 0))s in
evaluate(If(Cmp asm.Lower(panLang.Const(n2w 0))(Var Local(strlit "n")))
(Assign Local(strlit "fb")(LoadByte(Var Local(strlit "p"))))Skip,entry)=(None,mid) ->
Ya mid(strlit "fb")first.
Proof.
intros Nn H entry Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval entry set_var set_locals locals]in Run;
rewrite FLOOKUP_UPDATE,Nn in Run;cbn[ValWord asm.word_cmp]in Run.
destruct(decide(strlit "fb"=strlit "n"))in Run;[discriminate|];cbn[ValWord]in Run.
unfold Ya4l in H;destruct((n2w 0<+n)%w).
- change(evaluate(Assign Local(strlit "fb")(LoadByte(Var Local(strlit "p"))),entry)=(None,mid))in Run.
destruct(YcU _ _ _ _ Run)as(v & Read & ->).
assert(R:eval entry(LoadByte(Var Local(strlit "p")))=Some(ValWord first)).
{ cbn[eval entry set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H. }
rewrite R in Read;injection Read as <-;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(evaluate(Skip,entry)=(None,mid))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-.
subst first;unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YfU7 {F} (s t:state 64 F)n first ret:
code s=Yi ->Ya s(strlit "n")n ->Ya4l s(strlit "p")n first ->
evaluate(Yh guestFn_rlp_value_encoded_len,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(Yqo n first)).
Proof.
intros C Nn First E;destruct(returned_decl _ _ _ _ _ _ _ E)as(fb & u & [= <-] & Body & _).
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>destruct(Ydl p _ _ _ _
(fun a b w R=>Ywh p eq_refl a b(Some(panSem.Return w))R)Body)as(mid & A & End);
assert(Nm:Ya mid(strlit "n")n)by(unfold Ya;rewrite(Ybl(strlit "n")p eq_refl st mid None A I);
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nn)end.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A)C).
rewrite evaluate_eqn in End;cbn[evaluate_body extra.OPT_MMAP eval]in End;rewrite Nm in End.
pose proof(YjD7 s mid n first Nn First A)as Fst;rewrite Fst in End;cbn[option.OPTION_BIND]in End.
assert(D:FLOOKUP Yi(strlit "rlp_bytes_encoded_len")=Some([(strlit "first_byte",One);(strlit "n",One)],(Yh guestFn_rlp_bytes_encoded_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in End;rewrite Cm,D in End;destruct(_ && _)%bool in End;[|discriminate End].
destruct(clock mid=?0)in End;[discriminate End|];rewrite fix_clock_evaluate in End.
lazymatch type of End with context[evaluate(Yh _,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Yh guestFn_rlp_bytes_encoded_len,entry))as[[r|]z]eqn:Call in End;try destruct r;try discriminate End.
destruct(negb _)in End;[discriminate End|injection End as -> _];apply(Yerw entry z n first ret Cm);[| |exact Call].
all:
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QapQ.

Module Qaxn.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Lemma Yhsw {F} (s t:state 64 F)dst len ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
evaluate(Ycb9,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(Yj4 len+w2n len)).
Proof.
intros C D Len E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yhsv entry mid len h C Nn Header)as ->;set(width:=Yj4 len)in *.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in * end.
destruct(YaB Ycb8 _ bound last ret eq_refl Tail)as(u & Copy & Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w width))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:forall key,FLOOKUP(locals u)key=FLOOKUP(locals bound)key)by(intro key;apply(Ybl key Ycb8 eq_refl _ _ _ Copy Logic.I)).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite !L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
exact(proj1(Yly u last _ _ _ V Ret)).
Qed.



Theorem YfU6 {F} (s t:state 64 F)dst len first ret:
code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->Ya4l s(strlit "src")len first ->
evaluate(YLl,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(Yqo len first)).
Proof.
intros C D Len First E;rewrite evaluate_eqn in E;cbn[YLl Yh guestFn_rlp_encode_bytes body evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;cbn[ValWord asm.word_cmp]in E.
unfold Yqo,YbnN;destruct(bool_decide(len=n2w 1))eqn:One.
2:{ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn Skip)in E;exact(Yhsw s t dst len ret C D Len E). }
apply bool_decide_spec in One;subst len;change(eval s(LoadByte(Var Local(strlit "src")))=Some(ValWord first))in First.
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
rewrite(evaluate_eqn(Dec _ _ _ _))in E;cbn[evaluate_body]in E;rewrite First in E;destruct(bool_decide _)in E;[|discriminate E].
set(bound:=set_locals(locals s |+ (strlit "b",ValWord first))s)in *.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval ?st ?g]=>assert(G:eval st g=Some(ValWord(if(first<+n2w 128)%w then n2w 1 else n2w 0)))by
(cbn[eval bound set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);rewrite G in E end.
destruct((first<+n2w 128)%w);cbn[ValWord]in E.
- change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,bound)]=>destruct(evaluate(p,bound))as[[r|]u]eqn:Arm end.
+ injection E as -> <-;assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
exact(proj1(Ye1m _ _ _ _ _ Db Arm)).
+ destruct(Ya3 _ _ _ _ Arm)as(z & _ & Impossible);rewrite evaluate_eqn in Impossible;discriminate Impossible.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in E;cbn iota in E;rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
lazymatch type of E with evaluate(_,?st)=_=>set(resumed:=st)in * end.
apply(Yhsw resumed t dst(n2w 1)ret C);[| |exact E].
all:unfold resumed,bound,Ya;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s)(strlit "b"));rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM,?FLOOKUP_UPDATE;exact D || exact Len.
Qed.
End Qaxn.

Module Q2I.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Definition YabJ(dst:word 64):=N.max(w2n dst+9)(heapEnd+31).
Lemma YfGc {F} (s t:state 64 F)dst len h:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "h")(n2w h) ->
Ya s(strlit "n")len ->h<=9 ->w2n dst+128<dimword 64 ->
evaluate(Ycb8,s)=(None,t) ->w2n dst+h+w2n len<=YabJ dst /\locals t=locals s /\globals t=globals s /\YdA s t(w2n dst+h)(w2n len).
Proof.
intros M D H Len Small Fit E;pose proof(proj1 M)as C;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(A:eval s(Op asm.Add[loc "dst";loc "h"])=Some(ValWord(dst+n2w h)%w))by
(cbn[eval loc OPT_MMAP];rewrite D,H;change(Some(ValWord(dst+(n2w h+n2w 0))%w)=Some(ValWord(dst+n2w h)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
change(OPT_MMAP(eval s)[Op asm.Add[loc "dst";loc "h"];loc "src";loc "n"]=Some vs)in Args.
cbn[OPT_MMAP]in Args;rewrite A in Args;destruct(eval s(loc "src"))as[src|]in Args;[|discriminate Args].
change(eval s(loc "n")=Some(ValWord len))in Len;rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:Ya entry(strlit "dst")(dst+n2w h)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w(w2n len)))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity).
assert(Start:w2n(dst+n2w h)%w=w2n dst+h)by(apply Yq;lia).
assert(Physical:heapEnd+128<dimword 64)by(vm_compute;reflexivity).
assert(End:w2n(dst+n2w h)%w+w2n len<=YUm(dst+n2w h)%w).
{ apply(Ybpv entry z _ len val M Base);[rewrite n2w_w2n in Nn;exact Nn|unfold YUm;rewrite Start;lia|exact Call]. }
unfold YUm in End;rewrite Start in End;split;[unfold YabJ;lia|].
split;[reflexivity|split;[exact(YMn entry z _ C Call)|]].
rewrite <-Start;apply(YVH entry z _(w2n len)val Base Nn);[lia|rewrite Start;lia|exact Call].
Qed.
Lemma YfGd {F} (s t:state 64 F)dst len ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
w2n dst+128<dimword 64 ->evaluate(Ycb9,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k /\w2n dst+k<=YabJ dst /\ret=ValWord(n2w k) /\globals t=globals s /\YdA s t(w2n dst)k.
Proof.
intros M D Len Fit E;pose proof(proj1 M)as C;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yc6Q entry mid dst len h C Base Nn ltac:(lia)Header)as(width & Small & -> & G & Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in * end.
destruct(YaB Ycb8 _ bound last ret eq_refl Tail)as(u & Copy & Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w width))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped bound)by exact(YP _ entry _ _ Header M).
destruct(YfGc bound u dst len width Mb Db Hb Nb(proj2 Small)Fit Copy)as(End & L & G' & Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(Yly u last _ _ _ V Ret)as(-> & ->).
exists(width+w2n len);split;[lia|split;[lia|split;[reflexivity|split;[exact(eq_trans G' G)|]]]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by(destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.


Theorem YbWu {F} (s t:state 64 F)dst len ret:
mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+128<dimword 64 ->
evaluate(YLl,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k /\w2n dst+k<=YabJ dst /\ret=ValWord(n2w k) /\globals t=globals s /\YdA s t(w2n dst)k.
Proof.
intros M D Len Fit E;eapply(Yee6 s t dst len ret);[exact D|exact Len| | |exact E].
- intros(R & G & Mem);exists 1;split;[lia|split;[unfold YabJ;lia|auto]].
- intros u Cu Dom Du Nu G Mem Run;assert(Mu:mapped u)by(split;[rewrite Cu;apply M|rewrite Dom;apply M]).
destruct(YfGd u t dst len ret Mu Du Nu Fit Run)as(k & Lo & Hi & R & Gu & Outside).
exists k;split;[exact Lo|split;[exact Hi|split;[exact R|split;[congruence|intros a H;rewrite <-Mem;exact(Outside a H)]]]].
Qed.
End Q2I.

Module QaxL.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Qaxn Q2I.
Lemma Yh7B {F} (write written:state 64 F)dst len first emitted:
mapped write ->Ya write(strlit "dst")dst ->Ya write(strlit "n")len ->Ya4l write(strlit "src")len first ->
w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->evaluate(YLl,write)=(Some(panSem.Return emitted),written) ->
globals written=globals write /\YdA write written(w2n dst)(Yqo len first).
Proof.
intros Map D Nn First Fit Size Written.
destruct(YbWu write written dst len emitted Map D Nn Fit Written)as(k & _ & Cap & Ret & G & Area).
rewrite(YfU6 write written dst len first emitted(proj1 Map)D Nn First Written)in Ret.
injection Ret as Eq;assert(Bk:k<dimword 64)by(unfold YabJ in Cap;change heapEnd with 33806089704 in Cap;change(dimword 64)with 18446744073709551616 in *;lia).
assert(Bs:Yqo len first<dimword 64)by(unfold Yqo;destruct(YbnN len first);[change(1<18446744073709551616);lia|pose proof(YaOo len);lia]).
rewrite !N.mod_small in Eq by assumption;rewrite Eq;auto.
Qed.
End QaxL.

Module Qaoo.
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
Import Qag7.
Definition YLv:=strlit "off".


Definition Yc4S:=match YaVo with
|DecCall _ _ _ _(Seq _(Dec _ _ _(Seq(If _ _(Dec _ _ _(Seq p _)))_)))=>p|_=>panLang.Skip end.
Definition write_guard:=Cmp Less(named "j")(panLang.Const(n2w 16)):exp 64.
Definition YaYY:=match Yc4S with While _ p=>p|_=>panLang.Skip end.
Lemma offset_add {F} (s t:state 64 F)key n m:Ya s YLv(n2w n) ->Ya s key(n2w m) ->
evaluate(Assign Local YLv(Op Add[Var Local YLv;Var Local key]),s)=(None,t) ->
Ya t YLv(n2w(n+m)).
Proof.
intros Nn Mm E;destruct(YcU _ _ _ _ E)as(v & A & ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Nn,Mm in A.
change(Some(@ValWord 64(n2w n+(n2w m+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0),word_add_n2w in A;injection A as <-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qaoo.

Module QauW.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Definition Yp9 {F} (s:state 64 F) (src n first:word 64):=
if(n2w 0<+n)%w then eval s(LoadByte(panLang.Const src))=Some(ValWord first)else first=n2w 0.

Lemma YeqL {F} (s t:state 64 F)key dest source size tail dst ptr len first:
mapped s ->eval s dest=Some(ValWord dst) ->eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->
Yp9 s ptr len first ->w2n dst+128<dimword 64 ->w2n len+9<dimword 64 ->
evaluate(DecCall key One(strlit "rlp_encode_bytes")[dest;source;size]tail,s)=(None,t) ->
exists write last,let width:=Yqo len first in
evaluate(tail,write)=(None,last) /\t=YcP s last key /\globals write=globals s /\
locals write=locals s |+ (key,ValWord(n2w width)) /\mapped write /\be write=be s /\
YdA s write(w2n dst)width.
Proof.
intros Map D P Nn First Room Size Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & last & A & L & Exec & Tail & End).
cbn[extra.OPT_MMAP]in A;rewrite D,P,Nn in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:Ya entry(strlit "dst")dst /\Ya entry(strlit "src")ptr /\Ya entry(strlit "n")len).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Keys as(Dst & Src & Len).
assert(Obs:Ya4l entry(strlit "src")len first).
{ unfold Ya4l,Yp9 in *;destruct((n2w 0<+len)%w);[cbn[eval];rewrite Src|];exact First. }
pose proof(YfU6 entry z dst len first v(proj1 Map)Dst Len Obs Exec)as ->.
destruct(Yh7B entry z dst len first _ Map Dst Len Obs Room Size Exec)as(G & Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
exact(conj Tail(conj End(conj G(conj eq_refl(conj(YP _ entry z _ Exec Map) (conj(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec))))Frame)))))).
Qed.
End QauW.

Module Qapj.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Definition YbrA:exp 64:=Op asm.Add[Var Local(strlit "buf");Var Local YLv].
Definition Ydhb key:prog 64:=Assign Local YLv(Op asm.Add[Var Local YLv;Var Local key]).
Definition Yeqg key src len:=DecCall key One(strlit "rlp_encode_bytes")[YbrA;src;len](Ydhb key).
Lemma YcNk {F} (s:state 64 F)buf off:Ya s(strlit "buf")buf ->Ya s YLv(n2w off) ->
eval s YbrA=Some(ValWord(buf+n2w off)%w).
Proof.
intros B O;cbn[YbrA eval extra.OPT_MMAP];rewrite B,O.
change(Some(@ValWord 64(buf+(n2w off+n2w 0))%w)=Some(ValWord(buf+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YfSL {F} (s t:state 64 F)key source size buf off ptr len first:
key<>YLv ->mapped s ->Ya s(strlit "buf")buf ->Ya s YLv(n2w off) ->
eval s source=Some(ValWord ptr) ->eval s size=Some(ValWord len) ->Yp9 s ptr len first ->
w2n buf+off+128<dimword 64 ->w2n len+9<dimword 64 ->
evaluate(Yeqg key source size,s)=(None,t) ->
Ya t YLv(n2w(off+Yqo len first)) /\globals t=globals s /\
YdA s t(w2n buf+off)(Yqo len first).
Proof.
intros K Map B O P Nn First Room Size Run.
assert(At:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yq;lia).
destruct(YeqL s t key YbrA source size(Ydhb key) (buf+n2w off)%w ptr len first
Map(YcNk s buf off B O)P Nn First ltac:(rewrite At;lia)Size Run)
as(st & fin & Adv & -> & G & L & _ & _ & Frame).
assert(Old:Ya st YLv(n2w off)).
{ unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(W:Ya st key(n2w(Yqo len first))).
{ unfold Ya;rewrite L,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(offset_add st fin key off(Yqo len first)Old W Adv)as Updated.
destruct(YcU _ _ _ _ Adv)as(v & Read & ->).
split;[apply YcI;assumption|split;[exact G|rewrite At in Frame;exact Frame]].
Qed.
End Qapj.

Module QapR.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Definition Yle n:exp 64:=panLang.Load One(increment(strlit "node")(n2w n)).
Definition YjrV:=Yeqg(strlit "w2")(Yle 48)(Yle 56).
Definition Ybu2:=match buffer_tail with
|Seq _(Dec _ _ _(Seq(If _ p _)_))=>p|_=>panLang.Skip end.
Definition Yd9q:=match Ybu2 with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.


Lemma Y5x {F} (s t:state 64 F)ptr len first:memaddrs t=memaddrs s ->be t=be s ->
memory t(byte_align ptr)=memory s(byte_align ptr) ->
Yp9 s ptr len first ->Yp9 t ptr len first.
Proof.
intros D B M;unfold Yp9;destruct((n2w 0<+len)%w);[|auto].
cbn[eval ValWord];unfold mem_load_byte;rewrite D,B,M;auto.
Qed.
Lemma Y1k {F} (s t:state 64 F)node slot:Ya s(strlit "node")node ->
Ya t(strlit "node")node ->memaddrs t=memaddrs s ->
memory t(node+n2w slot)%w=memory s(node+n2w slot)%w ->eval t(Yle slot)=eval s(Yle slot).
Proof.
intros N T D M;unfold Yle;cbn[eval is_wf_shape];rewrite(Ybc _ _ _ _ N),(Ybc _ _ _ _ T).
cbn[ValWord mem_load mem_load_f];rewrite D,M;reflexivity.
Qed.
End QapR.

Module QazB.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Theorem YjrC {F} (s t:state 64 F)node buf off compact clen cf value vlen vf:
mapped s ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->
Ya s(strlit "buf")buf ->Ya s YLv(n2w off) ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
Yp9 s compact clen cf ->Yp9 s value vlen vf ->
eval s(Yle 48)=Some(ValWord value) ->eval s(Yle 56)=Some(ValWord vlen) ->
let start:=w2n buf+off in let key_size:=Yqo clen cf in let val_size:=Yqo vlen vf in
start+key_size+128<dimword 64 ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->
(forall a,In a[(node+n2w 48)%w;(node+n2w 56)%w] \/((n2w 0<+vlen)%w=true /\a=byte_align value) ->
w2n a+8<=start \/start+key_size<=w2n a) ->
evaluate(Ybu2,s)=(None,t) ->
Ya t YLv(n2w(off+key_size+val_size)) /\globals t=globals s /\
YdA s t start(key_size+val_size).
Proof.
intros Map Node Kind Buf Off Compact Length CFirst VFirst Ptr Size start ks vs Room CS VS Disjoint Run.
assert(KAt:w2n(buf+n2w off)%w=start)by(unfold start;apply Yq;lia).
destruct(YeqL s t(strlit "w")YbrA(Var Local(strlit "cbuf")) (Var Local(strlit "clen"))
Yd9q(buf+n2w off)%w compact clen cf Map(YcNk _ _ _ Buf Off)Compact Length
CFirst ltac:(rewrite KAt;lia)CS Run)as(st & last & Tail & -> & G & L & Ms & Endian & Frame).
change(YdA s st(w2n(buf+n2w off)%w)ks)in Frame;rewrite KAt in Frame.
destruct(Ya3 _ _ _ _ Tail)as(mid & Adv & Choice).
assert(Old:Ya st YLv(n2w off))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Off).
assert(Emit:Ya st(strlit "w")(n2w ks))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(offset_add st mid(strlit "w")off ks Old Emit Adv)as New.
destruct(YcU _ _ _ _ Adv)as(v & _ & ->).
lazymatch type of Choice with evaluate(_,?mid)=_=>set(current:=mid)in * end.
assert(Keys:Ya current(strlit "k")(n2w 1) /\Ya current(strlit "buf")buf /\Ya current(strlit "node")node).
{ unfold current,Ya;cbn[set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;auto. }
destruct Keys as(K & B & N).
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite K in Choice.
change(evaluate(YjrV,current)=(None,last))in Choice.
assert(D:memaddrs current=memaddrs s)by(exact(eq_trans(proj2 Ms)(eq_sym(proj2 Map)))).
assert(Fields:forall i,In i[48;56] ->eval current(Yle i)=eval s(Yle i)).
{ intros i I;apply(Y1k s current node i Node N D);apply Frame;apply Disjoint;left.
destruct I as[<-|[<-|[]]];cbn;auto. }
assert(First:Yp9 current value vlen vf).
{ destruct((n2w 0<+vlen)%w)eqn:Positive.
- apply(Y5x s current value vlen vf D Endian);[apply Frame,Disjoint;auto|exact VFirst].
- unfold Yp9 in *;rewrite Positive in *;exact VFirst. }
destruct(YfSL current last(strlit "w2") (Yle 48)(Yle 56)buf(off+ks)value vlen vf
ltac:(discriminate)Ms B New(eq_trans(Fields 48 ltac:(cbn;auto))Ptr) (eq_trans(Fields 56 ltac:(cbn;auto))Size)
First ltac:(unfold start in Room;lia)VS Choice)as(Done & G2 & Far).
split;[apply YcI;[discriminate|exact Done]|split;[change(globals last=globals s);exact(eq_trans G2 G)|]].
intros a Away;change(memory last a=memory s a);rewrite Far by(unfold start in Away;lia);apply Frame;lia.
Qed.
End QazB.

Module Qaze.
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
Import QaB Qfk QaF Qag7 QaJ.
Definition Ykkp:=match buffer_tail with Seq _(Dec _ _ _(Seq _ final))=>final|_=>panLang.Skip end.
Lemma YeT9 {F} (s t:state 64 F)node buf off ret:
Ya s(strlit "node")node ->Ya s(strlit "buf")buf ->Ya s(strlit "off")off ->
evaluate(Ykkp,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\memory t(node+n2w 16)%w=panSem.Word off /\
(forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Buf Off E;change(evaluate(Seq(panLang.Store(increment(strlit "node")(n2w 8))(Var Local(strlit "buf")))
(Seq(panLang.Store(increment(strlit "node")(n2w 16))(Var Local(strlit "off")))(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB(panLang.Store(increment(strlit "node")(n2w 8))(Var Local(strlit "buf")))_ _ _ _ eq_refl E)as(u & Store & Tail).
destruct(YaB(panLang.Store(increment(strlit "node")(n2w 16))(Var Local(strlit "off")))_ _ _ _ eq_refl Tail)as(v & Write & End).
pose proof(proj1(Ybi _ _ _ _ Store))as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Ou:eval u(Var Local(strlit "off"))=Some(ValWord off))by(cbn[eval];rewrite Lu;exact Off).
destruct(YbE s u(increment(strlit "node")(n2w 8))(Var Local(strlit "buf"))_ buf(Ybc _ _ _ _ Node)Buf Store)as(_ & Cached & Outside).
destruct(YbE u v(increment(strlit "node")(n2w 16))(Var Local(strlit "off"))_ off(Ybc _ _ _ _ Nu)Ou Write)as(_ & Size & Rest).
destruct(Yly v t(panLang.Const(n2w 0))_ ret eq_refl End)as(-> & ->);split;[reflexivity|].
cbn[empty_locals set_locals memory].
split;[rewrite Rest;[exact Cached|intro Same;apply Ydg in Same;change(dimword 64)with 18446744073709551616 in *;lia]|split;[exact Size|]].
intros a A B;rewrite Rest by exact B;apply Outside;exact A.
Qed.
End Qaze.

Module Qazf.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR Qfk Qaze.
Definition YbYZ:=match buffer_tail with Seq h _=>h|_=>panLang.Skip end.
Theorem Yetj {F} (s t:state 64 F)buf payload:code s=Yi ->
Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->w2n buf+9<=dimword 64 ->
evaluate(YbYZ,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\YdA s t(w2n buf)(Yj4 payload).
Proof.
intros C B P Room E;destruct(YbI _ _ _ _ _ E Logic.I)
as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "buf");Var Local(strlit "payload")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite B,P in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
set(bindings:=FEMPTY |++ [(strlit "dst",ValWord buf);(strlit "payload_len",ValWord payload)]).
assert(Known:lookup_code(code s)(strlit "rlp_encode_list_header")[ValWord buf;ValWord payload]=
Some(pc,(ls,sh)) ->(pc= Yh guestFn_rlp_encode_list_header /\ls=bindings /\sh=One)).
{ unfold lookup_code;rewrite C,Fn;destruct(_ && _)%bool;[intros[= <- <- <-];repeat split;reflexivity|discriminate]. }
change(lookup_code(code s)(strlit "rlp_encode_list_header")[ValWord buf;ValWord payload]=Some(pc,(ls,sh)))in L.
destruct(Known L)as[-> [-> ->]];unfold bindings in Run.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "dst")buf /\Ya entry(strlit "payload_len")payload).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct(YiEp entry z buf payload ret C(proj1 Keys)(proj2 Keys)Room Run)
as(-> & n & Bound & Ret & G & Frame).
injection Ret as Eq;rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;pose proof(YaOo payload);lia).
split;[reflexivity|split;[exact G|rewrite Eq;exact Frame]].
Qed.
End Qazf.

Module Qazg.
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
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Definition YaXJ(node compact value clen vlen a:word 64):=
In a[(node+n2w 48)%w;(node+n2w 56)%w] \/
((n2w 0<+clen)%w=true /\a=byte_align compact) \/((n2w 0<+vlen)%w=true /\a=byte_align value).
Theorem Yghk {F} (s t:state 64 F)node buf payload compact clen cf value vlen vf ret:
mapped s ->Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->
Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w(Yj4 payload)) ->Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
Yp9 s compact clen cf ->Yp9 s value vlen vf ->
eval s(Yle 48)=Some(ValWord value) ->eval s(Yle 56)=Some(ValWord vlen) ->
(forall a,YaXJ node compact value clen vlen a ->w2n a+8<=w2n buf) ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->
let hw:=Yj4 payload in let ks:=Yqo clen cf in let vs:=Yqo vlen vf in
w2n buf+hw+ks+128<dimword 64 ->evaluate(buffer_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\memory t(node+n2w 8)%w=panSem.Word buf /\
memory t(node+n2w 16)%w=panSem.Word(n2w(hw+ks+vs)) /\
forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->
(w2n a+8<=w2n buf \/w2n buf+(hw+ks+vs)<=w2n a) ->memory t a=memory s a.
Proof.
intros Map Node Kind Buf Hl Pay Comp Len CF VF Ptr Size Sep CS VS hw ks vs Room E.
destruct(Ydl YbYZ _ s t ret(fun a b v R=>Ywh YbYZ eq_refl a b(Some(panSem.Return v))R)E)as(u & Header & Rest).
destruct(Yetj s u buf payload(proj1 Map)Buf Pay ltac:(lia)Header)as(L & G & HF).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(off & fin & Read & Body & ->).
change(FLOOKUP(locals u)(strlit "hl")=Some off)in Read;rewrite L,Hl in Read;injection Read as <-.
lazymatch type of Body with evaluate(Seq ?p _,?st)=_=>set(entry:=st)in *;
destruct(Ydl p _ entry fin ret(fun a b v R=>Ywh p eq_refl a b(Some(panSem.Return v))R)Body)as(mid & Choose & Publish)end.
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "buf")buf /\
Ya entry YLv(n2w hw) /\Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold entry,Ya,YLv;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;auto 8. }
destruct Keys as(N & K & B & Off & C & Cl).
pose proof(YP _ _ _ _ Header Map)as Mu.
pose proof(evaluate_invariants _ _ _ _ Header)as(D & _ & Byte & _).
assert(First:forall ptr n first,Yp9 s ptr n first ->
((n2w 0<+n)%w=true ->YaXJ node compact value clen vlen(byte_align ptr)) ->Yp9 entry ptr n first).
{ intros addr n first Initial Before;destruct((n2w 0<+n)%w)eqn:Positive.
- apply(Y5x s entry addr n first D Byte);[apply HF;left;apply Sep,Before;reflexivity|exact Initial].
- unfold Yp9 in *;rewrite Positive in *;exact Initial. }
assert(Field:forall i,In i[48;56] ->eval entry(Yle i)=eval s(Yle i)).
{ intros i I;apply(Y1k s entry node i Node N D);apply HF;left;apply Sep;left;destruct I as[<-|[<-|[]]];cbn;auto. }
rewrite evaluate_eqn in Choose;cbn[evaluate_body eval]in Choose;rewrite K in Choose.
change(evaluate(Ybu2,entry)=(None,mid))in Choose.
destruct(YjrC entry mid node buf hw compact clen cf value vlen vf Mu N K B Off C Cl
(First _ _ _ CF ltac:(unfold YaXJ;auto)) (First _ _ _ VF ltac:(unfold YaXJ;auto))
(eq_trans(Field 48 ltac:(cbn;auto))Ptr) (eq_trans(Field 56 ltac:(cbn;auto))Size)Room CS VS
ltac:(intros a A;left;assert(P:YaXJ node compact value clen vlen a)by(unfold YaXJ;tauto);specialize(Sep a P);lia)Choose)
as(Written & _ & Payload).
assert(NM:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")Ybu2 eq_refl _ _ _ Choose Logic.I);exact N).
assert(BM:Ya mid(strlit "buf")buf)by(unfold Ya;rewrite(Ybl(strlit "buf")Ybu2 eq_refl _ _ _ Choose Logic.I);exact B).
destruct(YeT9 mid fin node buf(n2w(hw+ks+vs))ret NM BM Written Publish)as(-> & Buffer & Count & Cache).
split;[reflexivity|split;[exact Buffer|split;[exact Count|]]].
intros a X Y A;change(memory fin a=memory s a);rewrite Cache by assumption.
rewrite Payload by lia;apply HF;lia.
Qed.
End Qazg.
