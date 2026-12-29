From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0035 ProofBatch0039 ProofBatch0033 ProofBatch0072 ProofBatch0059 ProofBatch0026 ProofBatch0037 ProofBatch0005 ProofBatch0004 ProofBatch0023 ProofBatch0006 ProofBatch0042 ProofBatch0044 ProofBatch0022 ProofBatch0034 ProofBatch0024 ProofBatch0038 ProofBatch0001 ProofBatch0015 ProofBatch0060 ProofBatch0013 ProofBatch0046 ProofBatch0052 ProofBatch0036 ProofBatch0043 ProofBatch0030 ProofBatch0051 ProofBatch0007 ProofBatch0047 ProofBatch0054 ProofBatch0009 ProofBatch0019 ProofBatch0016 ProofBatch0055 ProofBatch0056 ProofBatch0027 ProofBatch0003 ProofBatch0057 ProofBatch0011 ProofBatch0058 ProofBatch0012 ProofBatch0045 ProofBatch0010 ProofBatch0063 ProofBatch0066 ProofBatch0029 ProofBatch0071 ProofBatch0068 ProofBatch0053 ProofBatch0025 ProofBatch0049 ProofBatch0031 ProofBatch0028 ProofBatch0041 ProofBatch0069 ProofBatch0070 ProofBatch0061 ProofBatch0050 ProofBatch0040 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0065 ProofBatch0064 ProofBatch0062 ProofBatch0020 ProofBatch0067.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module QIo.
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
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QDJ QHO Qch QAq QbD.
Import QauX QEL QbB QGe.
Definition YdNE:=Yh guestFn_u256_mulmod.
Definition YdNG:=match YdNE with Seq g _=>g|_=>panLang.Skip end.
Definition YbKi i:exp 64:=RField i(Var Local(strlit "m")).
Lemma YgBF {F}(s t:state 64 F):
evaluate(YdNG,s)=(None,t) ->YNW s(strlit "m").
Proof.
change YdNG with(If(Cmp asm.Equal(Op asm.Or[YbKi 0;YbKi 1;YbKi 2;YbKi 3])(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
destruct(eval s(YbKi 0))as[a|]eqn:A;[|discriminate E].
destruct(eval s(YbKi 1))as[b|]eqn:B;[|discriminate E].
destruct(eval s(YbKi 2))as[c|]eqn:C;[|discriminate E].
destruct(eval s(YbKi 3))as[d|]eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0))as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0))as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0))as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0))as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex)end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.

Definition Ybwk(n:N):prog 64:=panLang.Call None(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const(n2w n);Var Local(strlit "m")].
Definition Ycwt(n:N)(p:prog 64):=match p with
|panLang.Call None f[_;panLang.Const w;Var Local k]=>bool_decide(f=strlit "digits_divmod" /\w=n2w n /\k=strlit "m")|_=>false end.
Definition YgG9(short:bool):=[seq_second;declaration_tail]++
if short then[seq_first;conditional_yes;binding_tail;seq_second;seq_second]
else[seq_second;binding_tail;seq_second;seq_second].
Example product_tail_routes short:let n:=if short:bool then 4 else 16 in
unique_route(YgG9 short)(Ycwt n)YdNE(Ybwk n) /\branch_slot_route(strlit "m")(YgG9 short)YdNE=true.
Proof. destruct short;vm_compute;repeat split;reflexivity. Qed.
Theorem Ycxq {F} short(start s:state 64 F):
code start=Yi ->reached QG.entry_call start(Ybwk(if short:bool then 4 else 16))s ->
YNW s(strlit "m").
Proof.
intros C At;destruct(product_tail_routes short)as(U & Slot).
destruct(Ye9 _ _ _ _ _ _ U C At)as(v & V & Path).
pose proof(YcgZ _ _ _ _ _ _ _ U Slot(YN _ _ C _ _ V)Path)as Same.
destruct Path as(q & u & [= <-] & Edge & _).
assert(Selected:evaluate(YdNG,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(YgBF _ _ Selected)as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn[eval]in D |- *;rewrite Same;exact D|exact X]].
Qed.
End QIo.

Module QDu.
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
Import Qa0 QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QDJ QHO Qch QAq QbD.
Import QGe QEL QEG QIb Qao QaU.
Import Qdq QauX QIo QbH QFS.
Inductive pack_variant:=short_product|low_product|high_product.
Definition YeOC:=match YdNE with Seq _ b=>b|_=>panLang.Skip end.
Definition YeOE:=match YeOC with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition YeOD k:=match k with
|short_product=>[seq_first;conditional_yes;binding_tail;seq_second;seq_first]
|low_product=>[seq_second;binding_tail;seq_first]
|high_product=>[seq_second;binding_tail;seq_second;seq_first]end.
Fixpoint lexical_at ds p:=match ds with[]=>p|d::rest=>match descend d p with Some b=>lexical_at rest b|None=>panLang.Skip end end.
Definition YbMv k:=lexical_at(YeOD k)YeOE.
Definition YeTB k(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[_;panLang.RStruct(RField i(Var Local x)::_)]=>bool_decide(f=strlit "u256_to_digits" /\
x=strlit(match k with short_product=>"p"|_=>"f" end) /\i=match k with high_product=>4|_=>0 end)
|_=>false end.
Example product_pack_routes k:
unique_route(declaration_tail::YeOD k)(YeTB k)YeOC(YbMv k) /\
branch_slot_route(strlit "u")(YeOD k)YeOE=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem Ykh0 {F} k(start s:state 64 F)ws:
code start=Yi ->reached QG.entry_call start(YbMv k)s ->
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->Ya s(strlit "u")(ws+n2w 424)%w.
Proof.
intros C At W;destruct(product_pack_routes k)as(U & Slot).
destruct(Ye9 _ _ _ _ _ _ U C At)as(v & V & Way).
pose proof(YN _ _ C _ _ V)as Cv;pose proof(Yd3 _ _ _ _ _ Way)as R.
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _ Cv
(eq_refl:keeps_key Yg3 YJm YeOC=true)R))in W.
destruct Way as(q & u & D & Edge & Steps);change(Some YeOE=Some q)in D;injection D as <-.
pose proof(YcgZ _ _ _ _ _ _ _(proj2 U)Slot(Ye5 _ _ _ _ Cv Edge)Steps)as Same.
unfold Ya;rewrite Same;inversion Edge;subst.
match goal with A:eval ?st ?e=Some ?val|-_=>change(eval st(Yab1 424)=Some val)in A;rewrite(Yaiq st ws 424 W)in A;injection A as <- end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QDu.

Module QIV.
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
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QDJ QHO Qch QAq QbD.
Import QIo QGe QEL QEG QIb Qao QaU.
Definition YdU0 f:=existsb(fun k=>bool_decide(f=strlit k))["digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fn_mul";"mul64x64";"nlz32";"trap_with";"u256_divmod";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_to_digits";"udivmod"].
Definition Yc7R(p:prog 64):=YaXF p ||(Ycwt 4 p||Ycwt 16 p).
Definition Ydv0(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")&&negb(Yc7R p)|_=>false end.
Example scalar_divisor_catalogue:
forallb(YaE Ydv0 YdU0)(functions guestAst)=true /\
excludes_site Ydv0 YdU0 Yaeh=true /\
YeS(Ycwt 4)QG.entry_call=[Ybwk 4] /\
YeS(Ycwt 16)QG.entry_call=[Ybwk 16].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yixz tab(body:prog 64)inp(m:word64)d pc ls rt:
FLOOKUP tab(strlit "digits_divmod")=Some(YbPp,(body,Comb[One;One;One;One])) ->
lookup_code tab(strlit "digits_divmod")[inp;ValWord m;d]=Some(pc,(ls,rt)) ->
FLOOKUP ls(strlit "d")=Some d.
Proof. intros Fn L;unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate];reflexivity. Qed.
Lemma Yclt {F}(st:state 64 F)key n pc ls rt:
code st=Yi ->QJ.entry_call st(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const(n2w n);Var Local key]pc ls rt ->
YNW st key ->YNW(set_locals ls(dec_clock st))(strlit "d").
Proof.
intros C(vs & Args & Look & _) (j & x & J & Read & Nz).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals st)(strlit "u"));[|discriminate].
destruct(FLOOKUP(locals st)key)as[d|]eqn:D;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(YbPp,(QAq.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Yixz _ _ _ _ _ _ _ _ Fn Look)as Den.
exists j,x;split;[exact J|split;[|exact Nz]];cbn[eval]in Read |- *;rewrite D in Read;cbn[set_locals locals];rewrite Den;exact Read.
Qed.
Theorem YkZ4 {F}(start en u:state 64 F):
code start=Yi ->reached QG.entry_call start Yaeh en ->
reached Yaeh en QAq.scan_body u ->YNW u(strlit "d").
Proof.
intros C Root R;pose proof(YN _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI false)(fun _=>false)(fun f=>bool_decide(f=Y3b false))Decls Parents _ en u _ Ce
(eq_refl:excludes_site(YhI(YafI false)(fun _=>false))(fun _=>true)Yaeh=true)eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(Yn _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All & Safe & Four & Wide);pose proof(YaT _ _ All _ _ _ _ Ce Safe At)as Good.
assert(Sel:Yc7R p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with Ydv0 ?q=false=>change(negb(Yc7R q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc9 _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=Y3b false /\ YbLA=args)in Call;destruct Call as[_ <-].
exact(Yclt st(strlit "b")8 _ _ _(YN _ _ C _ _ Full)Entry(YdO0 _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(Yc9 _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];
destruct Call as[_ <-];[exact(Yclt st(strlit "m")4 _ _ _(YN _ _ C _ _ Full)Entry(Ycxq true _ _ C Full))|
exact(Yclt st(strlit "m")16 _ _ _(YN _ _ C _ _ Full)Entry(Ycxq false _ _ C Full))].
Qed.
End QIV.

Module QIW.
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
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QDJ QHO Qch QAq QbD.
Definition YbzQ(args:list(exp 64)):=match args with
|[_;panLang.Const w;_]=>w2n w<=?16 |_=>false end.
Definition YgcK(p:prog 64):=match p with
|panLang.Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "digits_divmod") && negb(YbzQ args)
|_=>false end.
Example digit_counts_checked:forallb(YaE YgcK(fun _=>true))(functions guestAst)=true /\
excludes_site YgcK(fun _=>true)Yaeh=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yfce {F}(s:state 64 F)args vs:YbzQ args=true ->OPT_MMAP(eval s)args=Some vs ->
exists inp m d,vs=[inp;ValWord m;d] /\ w2n m<=16.
Proof.
destruct args as[|a[|b[|d[|x rest]]]];try discriminate;destruct b;try discriminate.
cbn[YbzQ OPT_MMAP eval];intros Cap V;apply N.leb_le in Cap.
destruct(eval s a),(eval s d);try discriminate;injection V as <-;eauto.
Qed.
Lemma Yeox tab(body:prog 64)inp(m:word64)d pc ls rt:
FLOOKUP tab(strlit "digits_divmod")=Some(YbPp,(body,Comb[One;One;One;One])) ->
lookup_code tab(strlit "digits_divmod")[inp;ValWord m;d]=Some(pc,(ls,rt)) ->
exists buf,FLOOKUP ls(strlit "u")=Some(ValWord buf) /\FLOOKUP ls(strlit "m")=Some(ValWord m).
Proof.
intros Fn L;unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool eqn:Sh;[injection L as <- <- <-|discriminate].
apply andb_true_iff in Sh as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(Ye4 inp(eq_sym Shape))as[buf ->]. exists buf;split;reflexivity.
Qed.
Theorem YkZ3 {F}(en u:state 64 F):code en=Yi ->
reached Yaeh en QAq.scan_body u ->exists buf m,Ya u(strlit "u")buf /\Ya u(strlit "m")m /\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI false)(fun _=>false)(fun f=>bool_decide(f=Y3b false))Decls Parents _ en u _ C
(eq_refl:excludes_site(YhI(YafI false)(fun _=>false))(fun _=>true)Yaeh=true)eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & (vs & Args & Lookup & _) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All & Root);pose proof(YaT _ _ All _ _ _ _ C Root At)as Good.
assert(Count:YbzQ args=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];
change(negb(YbzQ args)=false)in Good;now apply negb_false_iff in Good. }
destruct(Yfce st args vs Count Args)as(inp & m & d & -> & Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(YbPp,(QAq.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YN _ _ C _ _ At)in Lookup.
destruct(Yeox _ _ _ _ _ _ _ _ Fn Lookup)as(buf & U & L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import Qdq QEL.
Theorem Yk0d {F}(en z:state 64 F)ws a rv:
mapped en ->FLOOKUP(globals en)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a ->
(forall u,reached Yaeh en(Yh guestFn_u256_to_digits)u ->
exists p,Ya u(strlit "p")p /\w2n p+64<=w2n ws+640) ->
(forall u,reached Yaeh en QAq.scan_body u ->YNW u(strlit "d")) ->
evaluate(Yaeh,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(Yk0e en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(YkZ3 en u(proj1 M)R)as(buf & m & U & L & Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)Yg3=Some(ValWord ws)).
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _(proj1 M)
(eq_refl:keeps_key Yg3 YJm Yaeh=true)R));exact W.
Qed.
End QIW.

Module QEa.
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
Import Qa0 QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QDJ QHO Qch QAq QbD.
Import QIo QGe QEL QEG QIb Qao QaU.
Import QDu QIV QIa Qdq QIW Qx7 QZ.
Definition YcHj(p:prog 64):=Ybqs p || existsb(fun k=>YeTB k p)[short_product;low_product;high_product].
Definition Ydv1(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_digits")&&negb(YcHj p)|_=>false end.
Example scalar_pack_catalogue:
forallb(YaE Ydv1 YdU0)(functions guestAst)=true /\
excludes_site Ydv1 YdU0 Yaeh=true /\
(forall k,YeS(YeTB k)QG.entry_call=[YbMv k]).
Proof. split;[vm_compute;reflexivity|split;[reflexivity|intros[];vm_compute;reflexivity]]. Qed.
Lemma YdKn {F}(s:state 64 F)e f p pc ls rt:code s=Yi ->
QJ.entry_call s(strlit "u256_to_digits")[e;f]pc ls rt ->eval s e=Some(ValWord p) ->
Ya(set_locals ls(dec_clock s))(strlit "p")p.
Proof.
intros C(vs & A & L & _)E;cbn[OPT_MMAP]in A;rewrite E in A;destruct(eval s f);[injection A as <-|discriminate].
assert(D:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(Y8x _ _ _ _ D _ _ _ _ L)as(_ & ->);reflexivity.
Qed.
Lemma YcqL {F}num(start st:state 64 F)args ls rt ws:
code start=Yi ->reached QG.entry_call start(Yaxb num)st ->FLOOKUP(globals st)Yg3=Some(ValWord ws) ->
YJ(Yaxb num)(Y3b true)args ->QJ.entry_call st(Y3b true)args(Ybqu true)ls rt ->
w2n ws+640<dimword 64 ->exists p,Ya(set_locals ls(dec_clock st))(strlit "p")p /\w2n p+64<=w2n ws+640.
Proof.
intros C At W[_ <-]Ent Fit;pose proof(YgL4 num start st ws C At W)as Ptr.
exists(ws+n2w(Ybqr num))%w;split;[eapply YdKn;[exact(YN _ _ C _ _ At)|exact Ent|exact Ptr]|].
destruct num;rewrite Yq by(cbn[Ybqr];lia);cbn[Ybqr];lia.
Qed.
Lemma Yc2F {F}k(start st:state 64 F)args ls rt ws:
code start=Yi ->reached QG.entry_call start(YbMv k)st ->FLOOKUP(globals st)Yg3=Some(ValWord ws) ->
YJ(YbMv k)(Y3b true)args ->QJ.entry_call st(Y3b true)args(Ybqu true)ls rt ->
w2n ws+640<dimword 64 ->exists p,Ya(set_locals ls(dec_clock st))(strlit "p")p /\w2n p+64<=w2n ws+640.
Proof.
intros C At W Call Ent Fit;pose proof(Ykh0 k start st ws C At W)as Ptr.
destruct k;destruct Call as[_ <-].
1,2:exists(ws+n2w 424)%w;split;[eapply YdKn;[exact(YN _ _ C _ _ At)|exact Ent|exact Ptr]|rewrite Yq by lia;lia].
exists((ws+n2w 424)+n2w 64)%w;split;[|rewrite !Yq by(rewrite ?Yq by lia;lia);lia].
eapply YdKn;[exact(YN _ _ C _ _ At)|exact Ent|].
change(eval st(Op asm.Add[Var Local(strlit "u");panLang.Const(n2w 64)])=Some(ValWord((ws+n2w 424)+n2w 64)%w)).
cbn[eval OPT_MMAP];unfold Ya in Ptr;rewrite Ptr;reflexivity.
Qed.
Theorem YgMe {F}(start en z:state 64 F)ws a rv:
mapped start ->reached QG.entry_call start Yaeh en ->
FLOOKUP(globals en)Yg3=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(Yaeh,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(Yk0d en z ws a rv Me W Room);[|intros u R;exact(YkZ4 start en u(proj1 M)Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI true)(fun _=>false)(fun f=>bool_decide(f=Y3b true))Decls Parents _ en u _ Ce
(eq_refl:excludes_site(YhI(YafI true)(fun _=>false))(fun _=>true)Yaeh=true)eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(Yn _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All & Safe & Pack);pose proof(YaT _ _ All _ _ _ _ Ce Safe At)as Good.
assert(Sel:YcHj p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];
lazymatch type of Good with Ydv1 ?q=false=>change(negb(YcHj q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)Yg3=Some(ValWord ws))by
(rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _ Ce(eq_refl:keeps_key Yg3 YJm Yaeh=true)At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc9 _ _ _ _ _(proj1 M)Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]];
[exact(YcqL false start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)|exact(YcqL true start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k & _ & P);pose proof(Yc9 _ _ _ _ _(proj1 M)Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(Yc2F k start st args ls rt ws(proj1 M)Full Wst Call Entry Fit).
Qed.
End QEa.

Module QJk.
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
Import Qa0 QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QDJ QHO Qch QAq QbD.
Import QGe QEL QEG QIb Qao QaU.
Import Qdq QauX QIo QbH QFS.
Import QDu.
Inductive add_site:=add_pack|add_high_one|add_high_zero.
Definition Yd8F:=lexical_at[seq_second;binding_tail;declaration_tail;seq_second] (Yh guestFn_u256_addmod).
Definition Yd8K:=match Yd8F with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition Yd8I k:=match k with add_pack=>[seq_first]|add_high_one=>[seq_second;seq_first]|add_high_zero=>[seq_second;seq_second;seq_first]end.
Definition YcGY k:=lexical_at(Yd8I k)Yd8K.
Definition add_mark k(p:prog 64):=match k,p with
|add_pack,panLang.Call(Some(None,None))f[Var Local ptr;Var Local arg]=>bool_decide(f=strlit "u256_to_digits" /\ptr=strlit "u" /\arg=strlit "sum")
|add_high_one,panLang.Store(Op asm.Add[Var Local ptr;Const off])(Const v)=>bool_decide(ptr=strlit "u" /\off=n2w 64 /\v=n2w 1)
|add_high_zero,panLang.Store(Op asm.Add[Var Local ptr;Const off])(Const v)=>bool_decide(ptr=strlit "u" /\off=n2w 72 /\v=n2w 0)
|_,_=>false end.
Example add_site_routes k:
unique_route(declaration_tail::Yd8I k)(add_mark k)Yd8F(YcGY k) /\branch_slot_route(strlit "u")(Yd8I k)Yd8K=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YfnA {F} k(start s:state 64 F)ws:
code start=Yi ->reached QG.entry_call start(YcGY k)s ->
FLOOKUP(globals s)Yg3=Some(ValWord ws) ->Ya s(strlit "u")(ws+n2w 424)%w.
Proof.
intros C At W;destruct(add_site_routes k)as(U & Slot).
destruct(Ye9 _ _ _ _ _ _ U C At)as(v & V & Way).
pose proof(YN _ _ C _ _ V)as Cv;pose proof(Yd3 _ _ _ _ _ Way)as R.
rewrite(proj2(Yam _ _ workspace_table_checked _ _ _ _ Cv
(eq_refl:keeps_key Yg3 YJm Yd8F=true)R))in W.
destruct Way as(q & u & D & Edge & Steps);change(Some Yd8K=Some q)in D;injection D as <-.
pose proof(YcgZ _ _ _ _ _ _ _(proj2 U)Slot(Ye5 _ _ _ _ Cv Edge)Steps)as Same.
unfold Ya;rewrite Same;inversion Edge;subst.
match goal with A:eval ?st ?e=Some ?val|-_=>change(eval st(Yab1 424)=Some val)in A;rewrite(Yaiq st ws 424 W)in A;injection A as <- end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QJk.

Module QJs.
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
Import QN QT QJ Qaf Qfo Qt2 QAm QpY QdF.
Import alignment.
Import QDx QDa Qlt Qoa Qaw Qw3 Qff Qee QaL.
Import QIU QnH QHH QpY Qfo Qt2.
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Import Qa0 QiM Qdj QbR Qqz QaS Qf1 Qlb QcI QbO Qaj Qau Qah Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai QgF Qad ProtectedGlobal Qbk.
Import QHO Qch QAq QbD.

Import QIo QGe QEL QEG QIb Qao QaU.
Import QDu QIa Qdq Qx7 QZ.
Import QDJ QIW QIV QEa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QJk.
Definition Ygyf(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Y3b true)|_=>false end.
Example six_pack_sites:YeS Ygyf QG.entry_call=
[Yaxb false;Yaxb true;YcGY add_pack;YbMv short_product;YbMv low_product;YbMv high_product].
Proof. vm_compute;reflexivity. Qed.
Theorem Yjdu {F}(start u:state 64 F)ws:code start=Yi ->
reached QG.entry_call start(Ybqu true)u ->FLOOKUP(globals u)Yg3=Some(ValWord ws) ->
w2n ws+640<dimword 64 ->exists p,Ya u(strlit "p")p /\w2n p+64<=w2n ws+640.
Proof.
intros C R W Fit;destruct(digits_body_origin true)as(Mark & _ & Decls & Parents & _).
destruct(Ygb(YafI true)(fun _=>false)(fun f=>bool_decide(f=Y3b true))Decls Parents QG.entry_call start u _ C eq_refl eq_refl R Mark)
as(p & st & At & _ & [Bad|(f & args & ls & rt & Name & Call & Entry & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:Ygyf p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity).
pose proof(Yc9 _ _ _ _ _ C At Mk)as In;rewrite six_pack_sites in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YcqL false start st args ls rt ws C At W Call Entry Fit).
- exact(YcqL true start st args ls rt ws C At W Call Entry Fit).
- pose proof(YfnA add_pack start st ws C At W)as Ptr;destruct Call as[_ <-].
exists(ws+n2w 424)%w;split;[eapply YdKn;[exact(YN _ _ C _ _ At)|exact Entry|exact Ptr]|rewrite Yq by lia;lia].
- exact(Yc2F short_product start st args ls rt ws C At W Call Entry Fit).
- exact(Yc2F low_product start st args ls rt ws C At W Call Entry Fit).
- exact(Yc2F high_product start st args ls rt ws C At W Call Entry Fit).
Qed.
End QJs.

Module QJI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK Qah QAN Qpj Qhn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QFF QJj QGX QGe QaZ Qbz Qch QaU Qax QbB QcR QG Qyq QEL QAq QEG QI1 QFS QIt QGd QFD Qa0 QQ QGq QaP Qx7 Qab Qr5 QHh Qcr.
Import QtW.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition wroots:=[strlit "process_message_call"].


Section WSites.
Context {F:Type}(r:funname)(start:state 64 F).
Hypothesis Ir:In r wroots.
Hypothesis C:code start=Yi.








End WSites.
End QJI.

Module Qro.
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
Import Parameters SourceSemantics.
Import QN QU Qad QQ Qaw Qfx Q8D Qaix Q51 QaBv QaFN QaHN QbMK Qb74 QbqF QaK0 QaFw Qaon QaEo Qa7 Q48 Qat QpH QcE QZ Qcw Qa3 Qi8 QjK Qcr QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Open Scope N_scope.
Local Opaque Yi evaluate.

 
Definition is_store(p:prog 64):bool:=match p with panLang.Store _ _=>true|_=>false end.
Definition Yblx(p:prog 64):bool:=forallb(fun q=>negb(is_store q))(subs p).
Lemma Yhdh {F} p(e:state 64 F)de dv x:Yblx p=true ->lreach p e(panLang.Store de dv)x ->False.
Proof.
intros Sf L;pose proof(lreach_sub _ _ _ _ L)as I;unfold Yblx in Sf;rewrite forallb_forall in Sf.
specialize(Sf _ I);discriminate Sf.
Qed.
Lemma store_leaf {F} a b(e:state 64 F)de dv x:lreach(panLang.Store a b)e(panLang.Store de dv)x ->de=a /\dv=b /\x=e.
Proof.
intros L;assert(G:forall q y,lreach(panLang.Store a b)e q y ->q=panLang.Store a b /\y=e).
{ induction 1 as[|p s q u R IH C];[split;reflexivity|destruct IH as[-> ->];inversion C]. }
destruct(G _ _ L)as[E ->];injection E as -> ->;auto.
Qed.
Lemma eq_guard {F}(s:state 64 F)k x c g:Ya s k x ->
eval s(Cmp Equal(Var Local k)(panLang.Const c))=Some(ValWord g) ->g=if bool_decide(x=c)then n2w 1 else n2w 0.
Proof. intros H G;cbn[eval]in G;unfold Ya in H;rewrite H in G;cbn in G;injection G as <-;reflexivity. Qed.


Lemma bd_true(P:Prop){d:Decision P}:P ->bool_decide P=true.
Proof. apply bool_decide_spec. Qed.
Lemma one_nz:(n2w 1:word 64)<>n2w 0.
Proof. intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E. Qed.


Lemma YcBi(v:panSem.v 64):shape_of v=One ->exists y,v=Val y.
Proof. destruct v;cbn;try discriminate;eauto. Qed.
Lemma flatten_one(a dst:word 64)v:(exists y,v=Val y) ->a<>dst ->misses_words a dst(flatten v).
Proof. intros[y ->]D;exact(conj D I). Qed.




Lemma Ylop p q:Yblx p=true ->In q(subs p) ->Yblx q=true.
Proof.
unfold Yblx;intros S I;apply forallb_forall;intros r Ir;rewrite forallb_forall in S;exact(S _(YdbK _ _ _ I Ir)).
Qed.
Definition kok(k:varname)(p:prog 64):bool:=match p with
| Seq a b=>keeps_local k a || Yblx b
| Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(x=k)) || Yblx b
| While _ b=>keeps_local k b
| panLang.Call(Some(_,Some(_,(key,h))))_ _=>negb(bool_decide(key=k)) || Yblx h
| _=>true end.
Lemma YdWE {F}(s:state 64 F)x v k:x<>k ->FLOOKUP(locals(set_var x v s))k=FLOOKUP(locals s)k.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|reflexivity]. Qed.
Lemma YjAD {F} k root(x:state 64 F)q y:forallb(kok k)(subs root)=true ->lreach root x q y ->
Yblx q=true \/FLOOKUP(locals y)k=FLOOKUP(locals x)k.
Proof.
intros Ok;induction 1 as[|p s q u R IH L];[right;reflexivity|].
pose proof(proj1(forallb_forall _ _)Ok _(lreach_sub _ _ _ _ R))as Kp.
destruct IH as[Sf|Hs];[left;exact(Ylop _ _ Sf(lchild_sub _ _ _ _ L))|].
destruct L;cbn[kok]in Kp.
- destruct(bool_decide(x0=k))eqn:B;cbn in Kp;[left;exact Kp|right;rewrite YdWE;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate]].
- right;exact Hs.
- destruct(keeps_local k p)eqn:Kl;cbn in Kp;[right|left;exact Kp].
rewrite(YeV k(p,s)Kl _ _ H(or_introl eq_refl));exact Hs.
- right;exact Hs.
- right;exact Hs.
- right;rewrite(YeV k(p,dec_clock s)Kp _ _ H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity));exact Hs.
- destruct(bool_decide(key=k))eqn:B;cbn in Kp;[left;exact Kp|right].
rewrite YdWE;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate].
- destruct(bool_decide(key=k))eqn:B;cbn in Kp;[left;exact Kp|right].
rewrite YdWE;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate].
Qed.


Definition Yloo {F}(s u:state 64 F)de dv:=locals u=locals s /\globals u=globals s /\code u=code s /\
(forall y,(forall dst v,eval s de=Some(ValWord dst) ->eval s dv=Some v ->misses_words y dst(flatten v)) ->memory u y=memory s y).
Lemma Y6N {F}(s u:state 64 F)de dv:evaluate(panLang.Store de dv,s)=(None,u) ->Yloo s u de dv.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[vv|]eqn:De;[|discriminate];destruct vv as[wl| |];try discriminate;destruct wl as[dst].
destruct(eval s dv)as[v|]eqn:Dv;[|discriminate].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|discriminate];injection E as <-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
intros y Miss;exact(YBi y dst _ _ _ _(Miss dst v De Dv)M).
Qed.


Lemma Yhxf {F}(s:state 64 F)k r c dst:Ya s k r ->
eval s(Op Add[Var Local k;panLang.Const c])=Some(ValWord dst) ->dst=(r+(c+n2w 0))%w.
Proof. intros H E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in H;rewrite H in E;cbn in E;injection E as <-;reflexivity. Qed.
End Qro.

Module QyI.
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
Import Parameters SourceSemantics.
Import QN QU Qad QQ Qaw Qfx Q8D Qaix Q51 QaBv QaFN QaHN QbMK Qb74 QbqF QaK0 QaFw Qaon QaEo Qa7 Q48 Qat QpH QcE QZ Qcw Qa3 Qi8 QjK Qcr QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qro.
Open Scope N_scope.
Local Opaque Yi evaluate.



Lemma Yb2S {F}(s:state 64 F)k r c v:Ya s k r ->
eval s(panLang.Load One(Op Add[Var Local k;panLang.Const c]))=Some v ->v=Val(memory s(r+(c+n2w 0))%w).
Proof.
intros H E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in H;rewrite H in E;cbn in E.
destruct(classical_dec _);[injection E as <-;reflexivity|discriminate].
Qed.
Lemma op_val {F}(s:state 64 F)op es v:eval s(Op op es)=Some v ->exists y,v=Val y.
Proof.
intros E;cbn[eval]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;
try discriminate E;try(injection E as <-;eexists;reflexivity).
all:destruct(wordLang.word_op _ _);cbn in E;[injection E as <-;eexists;reflexivity|discriminate E].
Qed.
Lemma assign_eval {F}(s t:state 64 F)k e:evaluate(Assign Local k e,s)=(None,t) ->exists val,eval s e=Some val /\t=set_var k val s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|];[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate].
injection E as <-;exists val;split;reflexivity.
Qed.
Lemma slot_word(slot:BinNums.N):slot<16 ->((n2w 32+(n2w slot*n2w 8+n2w 0))%w:word 64)=n2w(32+8*slot).
Proof.
intros _;rewrite word_mul_n2w,!word_add_n2w;f_equal;lia.
Qed.








Lemma add0w(c:BinNums.N):((n2w c+n2w 0)%w:word 64)=n2w c.
Proof. rewrite word_add_n2w,N.add_0_r;reflexivity. Qed.
Ltac nz0:=try rewrite !add0w in *.
Ltac neq_tac:=let E:=fresh in intro E;apply(f_equal w2n)in E;
rewrite ?Yq in E by(match goal with |- w2n ?x+_<_=>pose proof(w2n_lt x)end;lia);
repeat match goal with x:word64 |- _=>lazymatch goal with _:w2n x<dimword 64 |- _=>fail | _=>pose proof(w2n_lt x)end end;lia.
Ltac sfree L:=exfalso;refine(Yhdh _ _ _ _ _ _ L);vm_compute;reflexivity.
End QyI.

Module QJA.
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
Import Parameters SourceSemantics.
Import QN QU Qad QQ Qaw Qfx Q8D Qaix Q51 QaBv QaFN QaHN QbMK Qb74 QbqF QaK0 QaFw Qaon QaEo Qa7 Q48 Qat QpH QcE QZ Qcw Qa3 Qi8 QjK Qcr QbU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae QT Qro QyI.
Open Scope N_scope.
Local Opaque Yi evaluate.

Lemma hw_other {F}(s:state 64 F)x val k r:x<>k ->Ya s k r ->Ya(set_var x val s)k r.
Proof. intros D H;unfold Ya;rewrite YdWE by exact D;exact H. Qed.
Lemma hw_new {F}(s:state 64 F)x r:Ya(set_var x(ValWord r)s)x r.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Lemma slot_addr {F}(s:state 64 F)kb ki b i dst:Ya s kb b ->Ya s ki i ->
eval s(Op Add[Var Local kb;panLang.Const(n2w 32);Panop Mul[Var Local ki;panLang.Const(n2w 8)]])=Some(ValWord dst) ->
dst=(b+(n2w 32+(i*n2w 8+n2w 0)))%w.
Proof. intros H I E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in H,I;rewrite H,I in E;cbn in E;injection E as <-;reflexivity. Qed.



 











 
End QJA.

Module QJJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcP Qbo QQ ProtectedGlobal Qad Qaa.
Import QdO QfF.
Import Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qbv Qao Qbg Qa6 Qab Qaf.
Import Qd6 QeO QbF QaK Qkt QaH Qay Qbr.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF QbV Qa2 Qh9 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV QaV Qae Qaw Qat QbL Qbz Qa3 QrP Qob QmJ QqL Qak QhY QeN Qhw Qbe QrD Qrz QgM QqO Qam Qag Qp4 QhI QeT Qql QrH QcZ Qbq QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD Qbw QdP QbU Qq9 Qln Qw6 Qw9 Qcw QnV QmX QCY Qh7 QnU Qah QAN.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK QDh.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition fsrc(f:funname)(args:list(exp 64)):option N:=
if bool_decide(f=strlit "node_new_leaf")then Some 64
else if bool_decide(f=strlit "node_new_branch")then Some 176
else if bool_decide(f=strlit "node_new_ext")then Some 56
else if bool_decide(f=strlit "node_new_hashed")then Some 32
else if bool_decide(f=strlit "scratch_alloc")then match args with[panLang.Const c]=>Some(w2n c) |_=>None end
else None.
Fixpoint fck(se:senv)(env:renv)(p:prog 64):bool:=match p with
| Seq a b=>fck se env a && fck se(ck(fun k=>keeps_local k a)env)b
| If _ a b=>fck se env a && fck se env b
| While _ b=>fck se(ck(fun k=>keeps_local k b)env)b
| Dec y sh _ b=>fck((y,sh)::se)(ck(neqv y)env)b
| DecCall y sh f args b=>fck((y,sh)::se)(match fsrc f args with Some c=>(y,c)::ck(neqv y)env |None=>ck(neqv y)env end)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fck(srem key se)(ck(neqv key)env)h |_=>true end
| panLang.Store de dv=>match pform de,vsz se dv with Some(x,k),Some n=>match aget env x with Some c=>k+8*n<=?c |None=>false end |_,_=>false end
| StoreByte de _=>match pform de with Some(x,k)=>match aget env x with Some c=>k+1<=?c |None=>false end |None=>false end
| _=>true end.




Section FC.
Context {F:Type}(low HI:N)(b:prog 64)(e:state 64 F).
Hypothesis HS:forall y sh f args tl(s:state 64 F)c body ls rt val u,lreach b e(DecCall y sh f args tl)s ->fsrc f args=Some c ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall w,val=ValWord w ->low<=w2n w /\w2n w+c<=HI.






End FC.
End QJJ.

Module QH5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ.
Import QaQV Qdr QhP Qat Qaw Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 










Lemma YjLd:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YkXN:FLOOKUP Yi(strlit "scratch_alloc")=Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YiS7(args:list(exp 64)):fsrc(strlit "scratch_alloc")args=match args with[panLang.Const c]=>Some(w2n c) |_=>None end.
Proof. vm_compute;reflexivity. Qed.
Lemma Yb2C:w2n Yy=scratchStart.
Proof. vm_compute;reflexivity. Qed.


 
Lemma fresh_return {F}(s u:state 64 F)f(args:list(exp 64))c body ls rt val hp fp sp w:
code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->
In f[strlit "node_new_leaf";strlit "node_new_branch";strlit "scratch_alloc"] ->fsrc f args=Some c ->
QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->val=ValWord w ->
w2n hp<=w2n w /\w2n w+c<=scratchEnd.
Proof.
intros C P O If Fs(vs & Args & Lk & _)Run ->.
pose proof O as(_ & Oh & Of & Ofs & Osp & Ah & _).
unfold lookup_code in Lk;rewrite C in Lk.
destruct If as[<-|[<-|[<-|[]]]].
- assert(Lk':lookup_code Yi(strlit "node_new_leaf")vs=Some(body,(ls,rt)))by(unfold lookup_code;exact Lk).
destruct(Yghl vs body ls rt(dec_clock s)u hp fp sp _ Lk' C P O Run)as(Ev & Fit & Lim & _).
injection Ev as ->;vm_compute in Fs;injection Fs as <-;rewrite Yb2C in Lim;lia.
- rewrite YjLd in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
destruct(Yaqk(set_locals(FEMPTY |++ [])(dec_clock s))u hp _ C(proj1 P)ltac:(rewrite Yb2C;exact Oh)Ah Run)as(Ev & Fit & Lim & _).
injection Ev as ->;vm_compute in Fs;injection Fs as <-;rewrite Yb2C in Lim;lia.
- rewrite YkXN in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
rewrite YiS7 in Fs.
destruct args as[|a0[|]];try discriminate Fs;destruct a0;try discriminate Fs;injection Fs as <-.
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Hn:Ya(set_locals(FEMPTY |++ list.ZIP([strlit "n"],[ValWord w0]))(dec_clock s))(strlit "n")w0).
{ unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(Yya w0(set_locals(FEMPTY |++ [(strlit "n",ValWord w0)])(dec_clock s))u _ C Hn Run)as(p0 & low0 & Sp & Fm & Lq & Up & Ev & _).
destruct P as(_ & Pf & Ps);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Sp;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low0))in Fm.
rewrite Ps in Sp;injection Sp as <-;rewrite Pf in Fm;injection Fm as <-.
injection Ev as ->;specialize(Up Ofs);lia.
Qed.
End QH5.

Module QJT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5.
Import QaHO Qaw Qae Qat.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 









 








Definition one_shape(sh:shape):bool:=match sh with One=>true |_=>false end.
End QJT.

Module QDo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT.
Import QvL QpH QcEj Qaz2 Qs1 QbK Qpy Qae.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 










Definition is_lp(q:prog 64):bool:=match q with panLang.Store(Var Local y)_=>bool_decide(y=strlit "lp") |_=>false end.















Lemma YjMS {F} t(x:state 64 F)dv u:forallb(fun q=>negb(is_lp q))(subs t)=true ->lreach t x(panLang.Store(Var Local(strlit "lp"))dv)u ->False.
Proof.
intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;cbn[is_lp]in K.
rewrite bd_true in K by reflexivity;discriminate K.
Qed.






Lemma YbzM(x y:word 64):w2n y<=w2n x ->w2n(x-y)%w=w2n x-w2n y.
Proof.
intros Le;rewrite w2n_sub;pose proof(w2n_lt x);pose proof(w2n_lt y).
replace(w2n x+(dimword 64-w2n y))with((w2n x-w2n y)+1*dimword 64)by lia.
rewrite N.Div0.mod_add;apply N.mod_small;lia.
Qed.






Lemma Yfi3 {F} g p(e w:state 64 F)k:keeps_local k p=true ->witer g p e w ->FLOOKUP(locals w)k=FLOOKUP(locals e)k.
Proof.
intros K;induction 1 as[|w0 wv r u Wi IH G Nz Ck Run Rr];[reflexivity|].
rewrite(YeV k(p,dec_clock w0)K r u Run ltac:(destruct Rr as[-> | ->];[left|right;right];reflexivity));exact IH.
Qed.


Ltac nolp L:=exfalso;refine(YjMS _ _ _ _ _ L);vm_compute;reflexivity.
Ltac wstep L:=lazymatch type of L with
| lreach(Dec _ _ _ _)_ _ _=>apply Yl1 in L;destruct L as[[E0 _]|(?v & ?Ev & ?Sh & L)];[discriminate E0|]
| lreach(DecCall _ _ _ _ _)_ _ _=>apply Yhi in L;destruct L as[[E0 _]|(?bd & ?ls & ?rt & ?vl & ?z & ?En & ?Rn & ?S1 & ?S2 & L)];[discriminate E0|]
| lreach(Seq _ _)_ _ _=>apply Yew in L;destruct L as[[E0 _]|[L|(?x & ?Ex & L)]];[discriminate E0|nolp L|]
end.
Ltac walk_to_guard L:=repeat lazymatch type of L with
| lreach(Seq(If(Cmp asm.Lower(panLang.Const _)(RField 2(Var Local(strlit "f1"))))_ _)_)_ _ _=>fail
| _=>wstep L end.
 



Ltac gdestr H:=repeat match type of H with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate H end.




Lemma entry3 {F}(s:state 64 F)f n0 n1 n2 bf rtf args body ls rt:
FLOOKUP Yi f=Some([(n0,One);(n1,One);(n2,One)],(bf,rtf)) ->code s=Yi ->
QJ.entry_call s f args body ls rt ->body=bf /\exists v0 v1 v2,extra.OPT_MMAP(eval s)args=Some[v0;v1;v2] /\
ls=(FEMPTY |++ list.ZIP([n0;n1;n2],[v0;v1;v2])).
Proof.
intros Fn C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,Fn in Lk.
destruct(_ && _)%bool eqn:Lc in Lk;[|discriminate Lk];injection Lk as <- <- _.
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_ |- _=>inversion Hr;subst;clear Hr end.
match goal with Hr:LIST_REL _[]_ |- _=>inversion Hr;subst;clear Hr end.
split;[reflexivity|do 3 eexists;split;[exact Args|reflexivity]].
Qed.
End QDo.

Module QdoM.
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
Import Q8D Q51 QaBQ QZ QaF QaJ Qfx QbN.
Import QaUW Qa7.
Import option.
Import Quu Qag Qcv.
Import QaaY Q0L QSS QbmD Qbs9.
Import Qf2 QaOr QnN Qa2E.
Local Opaque Yi.
Lemma Yibn {F} (s t:state 64 F)p size off index :
mapped s -> Ya s(strlit "p")p -> Ya s(strlit "len")size ->
Ya s(strlit "off")off -> Ya s(strlit "count")index ->
evaluate(count_body,s)=(None,t) ->
exists enc len,YaIL s(p+off)%w enc len /\ Ybft enc<=w2n(size-off)%w /\
0<w2n len /\ w2n len<=w2n(size-off)%w /\ Ya t(strlit "off") (off+len)%w /\
Ya t(strlit "count") (index+n2w 1)%w.
Proof.
intros M P L O I E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total")
[Op Add[Var Local(strlit "p");Var Local(strlit "off")];Op Sub[Var Local(strlit "len");Var Local(strlit "off")]]Ybc9,s)=(None,t))in E.
assert(Sub:eval s(Op Sub[Var Local(strlit "len");Var Local(strlit "off")])=Some(ValWord(size-off)%w))
by(cbn[eval extra.OPT_MMAP];rewrite L,O;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite(Ybip _ _ _ _ _ P O),Sub,(proj1 M)in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:Run;[destruct res|];try discriminate E.
match type of Run with context[panSem.Return ?v] =>
destruct(Ygti(dec_clock s)z(p+off)%w(size-off)%w pc ls rt v M Look Run)as(enc & len & Seen & Head & V);
destruct(Yd2i YdyR _ _ _ _ _(dec_clock s)z v M Look Run)as(w & Eq & Pos & Fits);
rewrite V in Eq;injection Eq as <-;subst v end.
destruct(_ && _)%bool;[|discriminate E].
match type of E with context[evaluate(Ybc9,?st)]=>set(entry:=st)in * end.
destruct(evaluate(Ybc9,entry))as[r u]eqn:Tail;injection E as -> <-.
assert(X:Ya entry(strlit "off")off /\ Ya entry(strlit "count")index /\ Ya entry(strlit "total")len).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct X as(Xe & Ie & Te).
destruct(Ya3 _ _ _ _ Tail)as(after & First & Last).
destruct(YcU _ _ _ _ First)as(x & Eval & ->);rewrite(Ybip _ _ _ _ _ Xe Te)in Eval;injection Eval as <-.
assert(Ia:Ya(set_var(strlit "off") (ValWord(off+len)%w)entry) (strlit "count")index)by
(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ie).
destruct(YcU _ _ _ _ Last)as(x & Update & ->).
change(eval(set_var(strlit "off") (ValWord(off+len)%w)entry) (increment(strlit "count") (n2w 1))=Some x)in Update.
rewrite(Ybc _ _ _ _ Ia)in Update;injection Update as <-.
exists enc,len;split.
- destruct enc as[b|b width bs];[exact Seen|].
destruct Seen as(Byte & W & Size & Bytes & ->);repeat split;try assumption;exact(QaVM.Yagm(dec_clock s)s _ _ _ eq_refl eq_refl eq_refl Bytes).
- split;[exact Head|split;[exact Pos|split;[exact Fits|]]].
unfold Ya;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s) (strlit "total"));
split;repeat rewrite FLOOKUP_UPDATE;try rewrite DOMSUB_FLOOKUP_NEQ by discriminate;repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Inductive count_history {F} (p size:word 64) :
state 64 F -> state 64 F -> N -> nat -> Prop :=
| history_end s : count_history p size s s(w2n size)O
| history_item s u t off len enc n :
evaluate(count_body,dec_clock s)=(None,u) ->
YaIL(dec_clock s) (p+n2w off)%w enc len ->
off+Ybft enc<=w2n size -> 0<w2n len -> off+w2n len<=w2n size ->
count_history p size u t(off+w2n len)n ->
count_history p size s t off(Datatypes.S n).

Lemma YibH {F} (s:state 64 F)p size off index :
mapped s -> index<=off -> off<=w2n size ->
Ya s(strlit "p")p -> Ya s(strlit "len")size ->
Ya s(strlit "off") (n2w off) -> Ya s(strlit "count") (n2w index) ->
checks s(While count_guard count_body)
(fun t=>exists n,count_history p size s t off n /\ index+N.of_nat n<=w2n size /\
Ya t(strlit "count") (n2w(index+N.of_nat n))) (fun _=>False).
Proof.
remember(clock s)as fuel;revert s off index Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s off index -> M Id Bound P L O I r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s count_guard=Some(ValWord(if off <? w2n size then n2w 1 else n2w 0))).
{ unfold count_guard;cbn[eval];rewrite O,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by(pose proof(w2n_lt size);lia);reflexivity. }
rewrite G in E;destruct(N.ltb_spec off(w2n size))as[Lt|End].
- destruct(clock s=?0)eqn:Zero;[injection E as <- <-;exact Logic.I|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in E.
destruct(evaluate(count_body,dec_clock s))as[out u]eqn:Step.
pose proof(Yaod count_body eq_refl _ _ _ Step)as Ordinary.
destruct out as[res|];[destruct res;try contradiction;injection E as <- <-;exact Logic.I|].
destruct(Yibn(dec_clock s)u p size(n2w off) (n2w index)M P L O I Step)
as(enc & len & Seen & Head & Pos & Fit & O' & I').
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt size);lia).
rewrite word_sub_w2n,Off in Head,Fit by(apply WORD_LS;lia).
replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O',I'.
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock dec_clock set_clock]in Used.
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite(Ybl(strlit "p")count_body eq_refl _ _ _ Step Logic.I);exact P).
assert(Lu:Ya u(strlit "len")size)by(unfold Ya;rewrite(Ybl(strlit "len")count_body eq_refl _ _ _ Step Logic.I);exact L).
pose proof(IH(clock u)ltac:(lia)u(off+w2n len) (index+1)eq_refl(YP _ _ _ _ Step M)ltac:(lia)ltac:(lia)Pu Lu O' I' _ _ E)as Rec.
destruct r as[res|];[exact Rec|];destruct Rec as(n & H & Max & Count).
exists(Datatypes.S n);split;[eapply history_item;[exact Step|exact Seen|lia|exact Pos|lia|exact H]|].
rewrite Nat2N.inj_succ;replace(index+N.succ(N.of_nat n))with(index+1+N.of_nat n)by lia;auto.
- injection E as <- <-;replace off with(w2n size)by lia;exists Datatypes.O;split;[constructor|].
cbn;rewrite N.add_0_r;split;[lia|exact I].
Qed.

Definition Ya3f {F} (s:state 64 F) :=
set_var(strlit "off") (ValWord(n2w 0)) (set_var(strlit "count") (ValWord(n2w 0))s).
Theorem Yia5 {F} (s t:state 64 F)p size v :
mapped s -> Ya s(strlit "p")p -> Ya s(strlit "len")size ->
evaluate(Yh guestFn_rlp_list_count,s)=(Some(panSem.Return v),t) ->
exists n u,count_history p size(Ya3f s)u 0 n /\ N.of_nat n<=w2n size /\ v=ValWord(n2w(N.of_nat n)) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros M P L E;unfold Yh in E;cbn[guestFn_rlp_list_count body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[evaluate(Dec _ _ _ _,_) ]=>rewrite(evaluate_eqn(Dec _ _ _ _))in E end;cbn[evaluate_body eval]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
change(set_var(strlit "off") (ValWord(n2w 0)) (set_var(strlit "count") (ValWord(n2w 0))s))with(Ya3f s)in E.
match type of E with context[evaluate(While _ _,?st)]=>change st with(Ya3f s)in E end.
destruct(evaluate(While count_guard count_body,Ya3f s))as[out u]eqn:Loop.
assert(Start:Ya(Ya3f s) (strlit "p")p /\ Ya(Ya3f s) (strlit "len")size /\
Ya(Ya3f s) (strlit "off") (n2w 0) /\ Ya(Ya3f s) (strlit "count") (n2w 0)).
{ unfold Ya3f,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Start as(Pe & Le & Oe & Ie).
pose proof(YibH(Ya3f s)p size 0 0 M ltac:(lia)ltac:(lia)Pe Le Oe Ie _ _ Loop)as History.
change(While _ _)with(While count_guard count_body)in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity).
rewrite Sh,Loop in E;destruct out as[res|];[destruct res;try discriminate E;contradiction|].
destruct History as(n & H & Bound & Count).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Count in E;destruct(_<=?_)eqn:Small;[|discriminate E].
injection E as <- <-;exists n,u;repeat split;auto.
Qed.

Lemma count_lookup : FLOOKUP Yi(strlit "rlp_list_count")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yjum {F} (s t:state 64 F)p size pc ls sh v :
mapped s -> lookup_code Yi(strlit "rlp_list_count") [ValWord p;ValWord size]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->
exists n u,count_history p size(Ya3f(set_locals ls s))u 0 n /\ N.of_nat n<=w2n size /\ v=ValWord(n2w(N.of_nat n)) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros M L E;unfold lookup_code in L;rewrite count_lookup in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
apply(Yia5 entry t p size v M);[| |exact E];unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdoM.

Module QJU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo.
Import QdoM QbmD QaYp Qiz Qae QEg.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition crank(p:word 64)(o:N):N:=w2n(p+n2w o)%w+(if w2n p+o<?dimword 64 then 0 else heapEnd).
Lemma add_w2n(p:word 64)o:o<dimword 64 ->w2n(p+n2w o)%w=(w2n p+o)mod dimword 64.
Proof. intros Lt;unfold word_add;rewrite !w2n_n2w,(N.mod_small o)by exact Lt;reflexivity. Qed.
Lemma Ygp1 x:dimword 64<=x ->x<2*dimword 64 ->x mod dimword 64=x-dimword 64.
Proof. intros L H;replace x with((x-dimword 64)+1*dimword 64)at 1 by lia;rewrite N.Div0.mod_add;apply N.mod_small;lia. Qed.
Lemma YicY(p:word 64)o1 o2:o1<o2 ->o2<dimword 64 ->w2n(p+n2w o1)%w<heapEnd ->w2n(p+n2w o2)%w<heapEnd ->crank p o1<crank p o2.
Proof.
intros Lt Hi A1 A2;unfold crank in *;rewrite(add_w2n p o1),(add_w2n p o2)in * by lia;pose proof(w2n_lt p)as Hp.
destruct(w2n p+o1<?dimword 64)eqn:B1,(w2n p+o2<?dimword 64)eqn:B2;
try apply N.ltb_lt in B1;try apply N.ltb_lt in B2;try apply N.ltb_ge in B1;try apply N.ltb_ge in B2.
- rewrite(N.mod_small(w2n p+o1)),(N.mod_small(w2n p+o2))in * by lia;lia.
- rewrite(N.mod_small(w2n p+o1))in * by lia;lia.
- lia.
- rewrite(Ygp1(w2n p+o1)),(Ygp1(w2n p+o2))in * by lia;lia.
Qed.
Lemma YjvN {F}(s:state 64 F)addr b:prefix_byte s addr b ->memaddrs s(byte_align addr).
Proof.
intros(x & H & _);unfold mem_load_byte in H;destruct(memory s(byte_align addr)).
destruct(classical_dec _)as[I|];[exact I|discriminate H].
Qed.
Lemma Ygth {F}(s:state 64 F)addr e len:memaddrs s=ordinaryDomain ->YaIL s addr e len ->w2n addr<heapEnd.
Proof.
intros D O;assert(Pb:exists b,prefix_byte s addr b)by(destruct e;destruct O as(Pb & _);eexists;exact Pb).
destruct Pb as(b & Pb);pose proof(YjvN s addr b Pb)as Dm;rewrite D in Dm;exact(proj2(YaXv addr Dm)).
Qed.
Lemma Yi58 {F}(p size:word 64)(s t:state 64 F)off n:count_history p size s t off n ->memaddrs s=ordinaryDomain ->
forall m,n=Datatypes.S m ->crank p off+N.of_nat n<=2*heapEnd.
Proof.
induction 1 as[s|s u t off len enc n Run Obs Hd Pos Fit Rest IH];intros D m E;[discriminate E|clear E].
pose proof(w2n_lt size)as Hs.
assert(Du:memaddrs u=ordinaryDomain)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
pose proof(Ygth(dec_clock s)_ _ _ D Obs)as A0.
assert(R0:crank p off<2*heapEnd)by(unfold crank;destruct(_<?_);lia).
destruct n as[|n].
- cbn[N.of_nat];lia.
- specialize(IH Du n eq_refl).
assert(A1:w2n(p+n2w(off+w2n len))%w<heapEnd).
{ inversion Rest;subst;eapply(Ygth(dec_clock u));[exact Du|eassumption]. }
pose proof(YicY p off(off+w2n len)ltac:(lia)ltac:(lia)A0 A1)as Lt.
rewrite Nat2N.inj_succ in *;lia.
Qed.
Theorem Yi4D {F}(p size:word 64)(s t:state 64 F)n:count_history p size s t 0 n ->memaddrs s=ordinaryDomain ->N.of_nat n<=2*heapEnd.
Proof. intros H D;destruct n as[|m];[cbn;lia|pose proof(Yi58 p size s t 0 _ H D m eq_refl);lia]. Qed.

 
Definition Yca6:=Yh guestFn_rlp_list_to_slices.
Lemma Yldr:exists rtf,FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yca6,rtf)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma alloc_lookup':FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma one_word(v:panSem.v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. intros S;destruct(YcBi v S)as([w] & ->);exists w;reflexivity. Qed.
Lemma YdXZ(I:word 64)k:w2n I<2^60 ->k<16 ->w2n(I*n2w 16+n2w k)%w=16*w2n I+k.
Proof.
intros Hi Hk;replace I with(n2w(w2n I):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small;[lia|].
change(dimword 64)with 18446744073709551616;lia.
Qed.




Example sl_checks:keeps_local(strlit "count")(match Yca6 with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true /\
keeps_local(strlit "arr")(match Yca6 with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true /\
keeps_local(strlit "p")(match Yca6 with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ylds {F}(e u:state 64 F)low(P LEN:word 64)de dv dst v:
mapped e ->FLOOKUP(locals e)(strlit "p")=Some(ValWord P) ->FLOOKUP(locals e)(strlit "len")=Some(ValWord LEN) ->
(forall y sh args tl(s:state 64 F),lreach Yca6 e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,Yo s hp /\low<=w2n hp /\w2n hp<=w2n Yy) ->
lreach Yca6 e(panLang.Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
low<=w2n dst /\w2n dst+8<=w2n Yy /\exists y,v=Val y.
Proof.
intros M Pe Le HA L D V.
destruct sl_checks as(Kc & Ka & Kp).
pose proof L as L0;unfold Yca6 in L;cbn[Yh guestFn_rlp_list_to_slices body]in L.
apply Yhi in L;destruct L as[[E0 _]|(bd & ls & rt & val & z & En & Run & S1 & S2 & L)];[discriminate E0|].
pose proof En as(vs & Args & Lk & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pe,Le in Args;cbn in Args;injection Args as <-.
rewrite(proj1 M)in Lk.
destruct(Yjum(dec_clock e)z P LEN bd ls rt val M Lk Run)as(n & c0 & Hist & _ & -> & _ & _).
pose proof(Yi4D P LEN _ c0 n Hist(proj2 M))as Nb.
set(x1:=set_var(strlit "count")(ValWord(n2w(N.of_nat n)))(set_locals(locals e)z))in L.
destruct(HA _ _ _ _ x1(Qa3.lrs _ _ _ _ _ _(Qa3.lr0 _ _)(Qa3.l_cont _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)))as(hp & Hh & Lh & Uh).
assert(Cx1:code x1=Yi)by(unfold x1;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M)).
assert(Nx1:FLOOKUP(locals x1)(strlit "count")=Some(ValWord(n2w(N.of_nat n))))by(unfold x1;apply Yni).
assert(HE:heapEnd<2^40)by(vm_compute;reflexivity).
apply Yhi in L;destruct L as[[E0 _]|(bd2 & ls2 & rt2 & val2 & z2 & En2 & Run2 & _ & _ & L)];[discriminate E0|].
destruct En2 as(vs2 & Args2 & Lk2 & _).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Nx1 in Args2;cbn in Args2;injection Args2 as <-.
unfold lookup_code in Lk2;rewrite Cx1,alloc_lookup' in Lk2;destruct(_ && _)%bool in Lk2;[injection Lk2 as <- <- <-|discriminate Lk2].
lazymatch type of Run2 with evaluate(_,?st)=_=>set(ce:=st)in Run2 end.
assert(Hn:Ya ce(strlit "n")(n2w(N.of_nat n)*n2w 16)%w)by(unfold ce,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK ce z2 _ val2 Cx1 Hn Run2)as(p0 & Hp0 & Room & Lim & -> & _ & _).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;unfold Yo in Hh;rewrite Hh in Hp0;injection Hp0 as <-.
assert(Bw:w2n(n2w(N.of_nat n)*n2w 16:word 64)=16*N.of_nat n).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
specialize(Room Uh);rewrite Bw in Room.
set(x2:=set_var(strlit "arr")(ValWord hp)(set_locals(locals x1)z2))in L.
apply Yl1 in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[discriminate E0|].
apply Yl1 in L;destruct L as[[E0 _]|(v4 & _ & _ & L)];[discriminate E0|].
apply Yew in L;destruct L as[[E0 _]|[L|(x5 & _ & L)]];[discriminate E0| |sfree L].
apply Ygmw in L;destruct L as(w & Wi & [[E0 _]|(wv & G & Nz & Ck & L)]);[discriminate E0|].
assert(Cw:FLOOKUP(locals w)(strlit "count")=Some(ValWord(n2w(N.of_nat n)))).
{ rewrite(Yfi3 _ _ _ _ _ Kc Wi);unfold x2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nx1. }
assert(Aw:FLOOKUP(locals w)(strlit "arr")=Some(ValWord hp)).
{ rewrite(Yfi3 _ _ _ _ _ Ka Wi);unfold x2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(lower_true _ _ _ _ G Nz)as(iv & cv & Ei & Ec & Lt).
cbn[eval]in Ec;rewrite Cw in Ec;injection Ec as <-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
cbn[eval]in Ei.
apply Yhi in L;destruct L as[[E0 _]|(bdt & lst & rtt & vt & zt & _ & _ & St & _ & L)];[discriminate E0|].
set(x6:=set_var(strlit "total")vt(set_locals(locals(dec_clock w))zt))in L.
assert(I6:FLOOKUP(locals x6)(strlit "i")=Some(ValWord iv))by(unfold x6;rewrite Ysw by discriminate;exact Ei).
assert(A6:FLOOKUP(locals x6)(strlit "arr")=Some(ValWord hp))by(unfold x6;rewrite Ysw by discriminate;exact Aw).
assert(T6:FLOOKUP(locals x6)(strlit "total")=Some vt)by(unfold x6;apply Yni).
assert(Ofs:forall(X:word 64),w2n hp+w2n X<dimword 64 ->w2n(hp+X)%w=w2n hp+w2n X).
{ intros X Fx;replace X with(n2w(w2n X):word 64)at 1 by apply n2w_w2n;apply Yq;exact Fx. }
pose proof(w2n_lt Yy)as HL.
apply Yew in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
cbn[eval extra.OPT_MMAP]in D;rewrite A6,I6 in D;cbn in D;injection D as <-.
rewrite Ofs,YdXZ by(try rewrite YdXZ;lia).
split;[lia|split;[lia|exact(op_val _ _ _ _ V)]].
- destruct(Y6N _ _ _ _ E7)as(L7 & _ & _ & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[discriminate E0| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
cbn[eval extra.OPT_MMAP]in D;rewrite L7,A6,I6 in D;cbn in D;injection D as <-;rewrite add0w.
rewrite Ofs,YdXZ by(try rewrite YdXZ;lia).
cbn[eval]in V;rewrite L7,T6 in V;injection V as <-.
split;[lia|split;[lia|exact(YcBi _ St)]].
Qed.

Lemma entry2w {F}(s:state 64 F)f n0 n1 bf rtf args body ls rt:
FLOOKUP Yi f=Some([(n0,One);(n1,One)],(bf,rtf)) ->code s=Yi ->
QJ.entry_call s f args body ls rt ->body=bf /\exists w0 w1,ls=(FEMPTY |++ list.ZIP([n0;n1],[ValWord w0;ValWord w1])).
Proof.
intros Fn C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,Fn in Lk.
destruct(_ && _)%bool eqn:Lc in Lk;[|discriminate Lk];injection Lk as <- <- _.
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_ |- _=>inversion Hr;subst;clear Hr end.
match goal with Hr:LIST_REL _[]_ |- _=>inversion Hr;subst;clear Hr end.
split;[reflexivity|].
repeat match goal with Hs:snd _=shape_of _ |- _=>cbn[snd]in Hs end.
repeat match goal with Hs:shape_of ?x=One |- _=>destruct(one_word x Hs)as(?w & ->);clear Hs
| Hs:One=shape_of ?x |- _=>destruct(one_word x(eq_sym Hs))as(?w & ->);clear Hs end.
do 2 eexists;reflexivity.
Qed.
End QJU.

Module Qtd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Definition hfams:list funname:=List.map strlit["htab_set";"htab_del";"htab_new_leaf";"htab_new_internal";"htab_new_node";"htab_grow"].
Definition hdr_de(de:exp 64):bool:=match de with
| Op asm.Add[Var Local x;panLang.Const c]=>bool_decide(x=strlit "t") && N.leb(w2n c)80 |_=>false end.
Lemma Yi1j de:hdr_de de=true ->exists c,de=Op asm.Add[Var Local(strlit "t");panLang.Const c] /\w2n c<=80.
Proof.
intros H;unfold hdr_de in H;gdestr H.
apply andb_true_iff in H as(H1 & H2);apply bool_decide_spec in H1;apply N.leb_le in H2;subst;eexists;split;[reflexivity|exact H2].
Qed.
Fixpoint shk(se:senv)(p:prog 64):bool:=match p with
| Seq a b=>shk se a && shk se b
| If _ a b=>shk se a && shk se b
| While _ b=>shk se b
| Dec y sh _ b=>shk((y,sh)::se)b
| DecCall y sh _ _ b=>shk((y,sh)::se)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>shk(srem key se)h |_=>true end
| panLang.Store de dv=>negb(hdr_de de) || match vsz se dv with Some 1=>true |_=>false end
| _=>true end.
Section SH.
Context {F:Type}(b:prog 64)(e:state 64 F).
Lemma Ylbo se p(s:state 64 F)q u:shk se p=true ->sok se s ->lchild p s q u ->exists se',shk se' q=true /\sok se' u.
Proof.
intros A So L.
destruct L;cbn[shk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se);split;[exact A|].
lazymatch goal with Hs:sh=shape_of val |- _=>exact(YDD se s x sh val So(eq_sym Hs))end.
- exists se;split;[tauto|exact So].
- exists se;split;[tauto|exact(sok_SP se s u So(YEb(p,s)None u H(or_introl eq_refl)))].
- exists se;split;[destruct(negb _);tauto|exact So].
- exists se;split;[exact A|intros x sh G;exact(So x sh G)].
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se;split;[cbn[shk];exact A|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- exists(srem key se);split;[exact A|].
apply(Y6G se s _ key So);intros x N;rewrite Ysw by(intro Q;exact(N(eq_sym Q)));reflexivity.
- assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exists((key,sh)::se);split;[exact A|exact(YDD se _ key sh val So' ltac:(assumption))].
Qed.
Theorem Ylbp se de dv(s:state 64 F)v:shk se b=true ->sok se e ->lreach b e(panLang.Store de dv)s ->hdr_de de=true ->
eval s dv=Some v ->LENGTH(flatten v)=1.
Proof.
intros A So R Hd V.
assert(G:exists se',shk se'(panLang.Store de dv)=true /\sok se' s).
{ clear Hd V;induction R as[|p s0 q u R IH L];[exists se;auto|].
destruct IH as(se' & A' & S');exact(Ylbo se' p s0 q u A' S' L). }
destruct G as(se' & A' & S');cbn[shk]in A';rewrite Hd in A';cbn in A'.
destruct(vsz se' dv)as[[|[k|k|]]|]eqn:Vs;try discriminate A'.
exact(Ydeg se' s dv v 1 S' V Vs).
Qed.
End SH.
Lemma Yb2w(a dst:word 64)v:LENGTH(flatten v)=1 ->a<>dst ->misses_words a dst(flatten v).
Proof. intros L D;destruct(flatten v)as[|x[|y r]];cbn in L;[discriminate L|exact(conj D I)|exfalso;cbn in L;lia]. Qed.
Example hfams_checks:forallb(fun f=>match FLOOKUP Yi f with
| Some(((x,One)::_),(bd,_))=>bool_decide(x=strlit "t") && forallb(kok(strlit "t"))(subs bd) && shk(params f)bd |_=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yeyo {F}(s:state 64 F)f args b ls rt:In f hfams ->code s=Yi ->QJ.entry_call s f args b ls rt ->
(exists ps rf,FLOOKUP Yi f=Some(((strlit "t",One)::ps),(b,rf))) /\forallb(kok(strlit "t"))(subs b)=true /\shk(params f)b=true.
Proof.
intros I C(vs & _ & Lk & _).
pose proof(proj1(forallb_forall _ _)hfams_checks f I)as K;cbv beta in K.
unfold lookup_code in Lk;rewrite C in Lk.
destruct(FLOOKUP Yi f)as[[ps0[bd rf]]|]eqn:Fl;[|discriminate K].
destruct ps0 as[|[x sh]ps];[discriminate K|];destruct sh;try discriminate K.
apply andb_true_iff in K as(K & Sh);apply andb_true_iff in K as(Kx & Kt);apply bool_decide_spec in Kx;subst x.
destruct(_ && _)%bool in Lk;[injection Lk as <- _ _|discriminate Lk].
split;[exists ps,rf;reflexivity|split;[exact Kt|exact Sh]].
Qed.
 
Theorem YdzP {F}(s u:state 64 F)f args b ls rt T(a:word 64)de dv dst v:
In f hfams ->code s=Yi ->QJ.entry_call s f args b ls rt ->
FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "t")=Some(ValWord T) ->(w2n a+8<=w2n T \/w2n T+88<=w2n a) ->w2n T+88<=dimword 64 ->
lreach b(set_locals ls(dec_clock s))(panLang.Store de dv)u ->hdr_de de=true ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros I C En Te Apart Fit L Hd D V.
destruct(Yeyo s f args b ls rt I C En)as(_ & Kt & Sh).
destruct(YjAD _ _ _ _ _ Kt L)as[Sf|Eq];[discriminate Sf|].
assert(Tu:Ya u(strlit "t")T)by(unfold Ya;rewrite Eq;exact Te).
pose proof(Ylbp b _ _ _ _ _ _ Sh(entry_sok s f args b ls rt C En)L Hd V)as Len.
destruct(Yi1j _ Hd)as(c & -> & Hc).
pose proof(Yhxf _ _ _ _ _ Tu D)as ->;rewrite(proj1 WORD_ADD_0).
apply Yb2w;[exact Len|].
intro E;apply(f_equal w2n)in E;rewrite<-(n2w_w2n c)in E;rewrite Yq in E by lia;lia.
Qed.

 
Definition hmem(g:funname):bool:=existsb(fun h=>bool_decide(h=g))hfams.
Lemma Yi65 g:hmem g=true ->In g hfams.
Proof. unfold hmem;intros H;apply existsb_exists in H as(h & I & E);apply bool_decide_spec in E;subst;exact I. Qed.
Lemma YcTO g:In g hfams ->hmem g=true.
Proof. intros I;unfold hmem;apply existsb_exists;exists g;split;[exact I|apply bd_true;reflexivity]. Qed.
Definition YexC(q:prog 64):bool:=match q with
| panLang.Call _ g args|DecCall _ _ g args _=>negb(hmem g) || match args with Var Local x::_=>bool_decide(x=strlit "t") |_=>false end
| _=>true end.
Example hcalls_checks:forallb(fun f=>match FLOOKUP Yi f with Some(_,(bd,_))=>forallb YexC(subs bd) |None=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YbHY {F}(s:state 64 F)g x rest b ls rt:In g hfams ->code s=Yi ->
QJ.entry_call s g(Var Local x::rest)b ls rt ->FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "t")=FLOOKUP(locals s)x.
Proof.
intros I C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C in Lk.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local x))as[v0|]eqn:E0;cbn in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as <-.
cbn[eval]in E0;rewrite E0.
unfold hfams in I;cbn in I;
repeat destruct I as[<-|I];try contradiction;
(lazymatch type of Lk with context[FLOOKUP Yi ?f]=>
let D:=fresh in assert(D:exists ps,FLOOKUP Yi f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps & D);
pose proof D as D';vm_compute in D';injection D' as <-;rewrite D in Lk end);
destruct(_ && _)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _ <- _;
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr;
repeat match goal with Hr:LIST_REL _(_::_)_ |- _=>inversion Hr;subst;clear Hr end;
try match goal with Hr:LIST_REL _[]_ |- _=>inversion Hr;subst;clear Hr end;
cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition kstrict(k:varname)(p:prog 64):bool:=match p with
| Seq a _=>keeps_local k a
| While _ b=>keeps_local k b
| Dec x _ _ _|DecCall x _ _ _ _=>negb(bool_decide(x=k))
| panLang.Call(Some(_,Some(_,(key,_))))_ _=>negb(bool_decide(key=k))
| _=>true end.
Lemma Yb3l {F} k root(e:state 64 F)q u:forallb(kstrict k)(subs root)=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros Ok;induction 1 as[|p s q u R IH L];[reflexivity|rewrite<-IH].
pose proof(proj1(forallb_forall _ _)Ok _(lreach_sub _ _ _ _ R))as Kp.
destruct L;cbn[kstrict]in Kp.
- apply Ysw;intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp.
- reflexivity.
- exact(YeV k(p,s)Kp None u H(or_introl eq_refl)).
- reflexivity.
- reflexivity.
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>
exact(YeV k(p,dec_clock s)Kp r u Ev ltac:(destruct Hr as[-> | ->];[left|right;right];reflexivity))end.
- rewrite Ysw;[reflexivity|intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp].
- rewrite Ysw;[reflexivity|intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp].
Qed.
Example hstrict_checks:forallb(fun f=>match FLOOKUP Yi f with Some(_,(bd,_))=>forallb(kstrict(strlit "t"))(subs bd) |None=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yb0X {F}(a:word 64)(e:state 64 F):=exists T,FLOOKUP(locals e)(strlit "t")=Some(ValWord T) /\
(w2n a+8<=w2n T \/w2n T+88<=w2n a) /\w2n T+88<=dimword 64.
Definition ext_call {F}(en:state 64 F)p(s:state 64 F):=lreach Ybe en p s \/
exists p' s' g args' b' ls' rt',reached Ybe en p' s' /\YJ p' g args' /\~In g hfams /\
QJ.entry_call s' g args' b' ls' rt' /\lreach b'(set_locals ls'(dec_clock s'))p s.
 
Definition Yezp {F}(en:state 64 F)(a:word 64):=forall p s f args b ls rt,ext_call en p s ->YJ p f args ->In f hfams ->
QJ.entry_call s f args b ls rt ->Yb0X a(set_locals ls(dec_clock s)).
Definition hctx {F}(en:state 64 F)a q(u:state 64 F):=lreach Ybe en q u \/
exists p s g args b ls rt,reached Ybe en p s /\YJ p g args /\QJ.entry_call s g args b ls rt /\
lreach b(set_locals ls(dec_clock s))q u /\(In g hfams ->Yb0X a(set_locals ls(dec_clock s))).
Lemma call_apart {F}(en:state 64 F)a p s f args b ls rt:code en=Yi ->Yezp en a ->reached Ybe en p s ->hctx en a p s ->
YJ p f args ->In f hfams ->QJ.entry_call s f args b ls rt ->Yb0X a(set_locals ls(dec_clock s)).
Proof.
intros C HP R Cx Hc If En.
destruct Cx as[Lr|(p0 & s0 & g & args0 & b0 & ls0 & rt0 & R0 & H0 & E0 & L0 & Ag)];[exact(HP _ _ _ _ _ _ _(or_introl Lr)Hc If En)|].
destruct(classic(In g hfams))as[Ig|Ng];[|exact(HP _ _ _ _ _ _ _(or_intror(ex_intro _ p0(ex_intro _ s0(ex_intro _ g(ex_intro _ args0(ex_intro _ b0(ex_intro _ ls0(ex_intro _ rt0(conj R0(conj H0(conj Ng(conj E0 L0))))))))))))Hc If En)].
destruct(Ag Ig)as(T & Te & Ap & Fit).
pose proof(YN _ _ C _ _ R0)as C0.
destruct(Yeyo s0 g args0 b0 ls0 rt0 Ig C0 E0)as((ps & rf & Fg) & Kt & _).
pose proof(proj1(forallb_forall _ _)hcalls_checks g Ig)as Hk;cbv beta in Hk;rewrite Fg in Hk.
pose proof(proj1(forallb_forall _ _)Hk _(lreach_sub _ _ _ _ L0))as Q.
destruct p;cbn[YJ]in Hc;try contradiction;destruct Hc as[-> ->];cbn[YexC]in Q;rewrite YcTO in Q by exact If;cbn in Q;
(destruct args as[|a0 rest];[discriminate Q|];destruct a0;try discriminate Q;
lazymatch goal with vk:varkind |- _=>destruct vk;try discriminate Q end;apply bool_decide_spec in Q;subst).
all:pose proof(YN _ _ C _ _ R)as Cs.
all:exists T;split;[|exact(conj Ap Fit)].
all:rewrite(YbHY s _ _ _ _ _ _ If Cs En).
all:pose proof(proj1(forallb_forall _ _)hstrict_checks g Ig)as Ks;cbv beta in Ks;rewrite Fg in Ks.
all:rewrite(Yb3l _ _ _ _ _ Ks L0);exact Te.
Qed.
End Qtd.

Module QJK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Lemma YcUx {F}(s:state 64 F)tab keys nodes order pos size stride cap(idx:word 64):
YdP s tab keys nodes order pos size stride cap ->w2n idx<=cap ->size+32<dimword 64 ->
Yzb s tab idx size stride keys nodes order pos cap.
Proof.
intros(R & Lk & Rk & P & W & S0 & S8 & S32 & S40 & S24 & S48)I Sz.
refine(conj R(conj I(conj P(conj Lk(conj _(conj Sz(conj S0(conj S8(conj S32(conj S40(conj S24 S48)))))))))));nia.
Qed.
Lemma YdDn {F}(s t:state 64 F)tab idx size stride keys nodes order pos cap:
Yzb s tab idx size stride keys nodes order pos cap ->memaddrs t=memaddrs s ->
(forall off,off=0 \/off=8 \/off=24 \/off=32 \/off=40 \/off=48 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->
Yzb t tab idx size stride keys nodes order pos cap.
Proof.
intros(R & I & P & Lk & Rk & Sz & S0 & S8 & S32 & S40 & S24 & S48)D Fr.
assert(K:forall off w,off=0 \/off=8 \/off=24 \/off=32 \/off=40 \/off=48 ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w O(Ma & G);split;[rewrite D;exact Ma|unfold Yj;rewrite Fr by exact O;exact G]. }
exact(conj R(conj I(conj P(conj Lk(conj Rk(conj Sz(conj(K 0 _ ltac:(tauto)S0)(conj(K 8 _ ltac:(tauto)S8)
(conj(K 32 _ ltac:(tauto)S32)(conj(K 40 _ ltac:(tauto)S40)(conj(K 24 _ ltac:(tauto)S24)(K 48 _ ltac:(tauto)S48)))))))))))).
Qed.
Lemma off_ne(tab:word 64)o1 o2:o1<88 ->o2<88 ->o1<>o2 ->w2n tab+88<=dimword 64 ->(tab+n2w o1)%w<>(tab+n2w o2)%w.
Proof. intros H1 H2 N Fit E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. Qed.
 
Definition Yan3 {F}(s:state 64 F)tab keys nodes order pos size stride cap free next heap:=
code s=Yi /\Ya s(strlit "t")tab /\YdP s tab keys nodes order pos size stride cap /\
Ydj s tab free next cap stride /\Yo s heap /\w2n tab+88<=w2n heap /\w2n heap<=w2n Yy /\
cap<dimword 64 /\YjO cap stride /\YjW cap stride /\size+32<dimword 64 /\w2n next<=cap+1 /\
(cap<w2n next ->w2n next<=2*cap /\w2n pos<=2*cap) /\
(free<>n2w 0 ->exists frontier live rest,YuG s tab nodes frontier live(free::rest) /\YuJ tab nodes cap /\
w2n frontier<=cap+1 /\memaddrs s(YbJ nodes free(n2w 0))).
Theorem node_post {F}(s t:state 64 F)tab keys nodes order pos size stride cap free next heap ret:
Yan3 s tab keys nodes order pos size stride cap free next heap ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists idx keys' nodes' order' cap',ret=ValWord idx /\Yzb t tab idx size stride keys' nodes' order' pos cap' /\
((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool)Run.
pose proof Lay as((NL & NR & OR) & KL & KR & PB & SW & S0 & S8 & S32 & S40 & S24 & S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+ assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w /\Yj s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(YaiE s t tab next(n2w cap)ret T Hd Bn Run)as(-> & _ & Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|left;reflexivity]].
apply(YdDn s t _ _ _ _ _ _ _ _ _(YcUx s _ _ _ _ _ _ _ _ next Lay Le Sz)).
* exact(proj1(evaluate_invariants _ _ _ _ Run)).
* intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+ destruct(Gr Gt)as(Ub & Pb).
destruct(YaSt s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> & _).
assert(Sl:YaHB s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(Yf4o s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl
(conj Gt Ub)Pb SW Sz Run)as(nodes' & order' & L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|right]].
pose proof L' as((NL' & NR' & OR') & _ & _ & KL' & KR' & _);lia.
- destruct(Pool Fz)as(frontier & live & rest & Pl & Sep & Fr0 & Acc).
destruct(YgD4 s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> & _ & _ & _ & _ & Fr).
pose proof Pl as(_ & _ & All & _);inversion All as[|? ? [In0 _]_];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|left;reflexivity]].
apply(YdDn s t _ _ _ _ _ _ _ _ _(YcUx s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.

 
Fixpoint shkp(P:exp 64->bool)(se:senv)(p:prog 64):bool:=match p with
| Seq a b=>shkp P se a && shkp P se b
| If _ a b=>shkp P se a && shkp P se b
| While _ b=>shkp P se b
| Dec y sh _ b=>shkp P((y,sh)::se)b
| DecCall y sh _ _ b=>shkp P((y,sh)::se)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>shkp P(srem key se)h |_=>true end
| panLang.Store de dv=>negb(P de) || match vsz se dv with Some 1=>true |_=>false end
| _=>true end.
Section SHP.
Context {F:Type}(P:exp 64->bool)(b:prog 64)(e:state 64 F).
Lemma Ylbq se p(s:state 64 F)q u:shkp P se p=true ->sok se s ->lchild p s q u ->exists se',shkp P se' q=true /\sok se' u.
Proof.
intros A So L.
destruct L;cbn[shkp]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se);split;[exact A|].
lazymatch goal with Hs:sh=shape_of val |- _=>exact(YDD se s x sh val So(eq_sym Hs))end.
- exists se;split;[tauto|exact So].
- exists se;split;[tauto|exact(sok_SP se s u So(YEb(p,s)None u H(or_introl eq_refl)))].
- exists se;split;[destruct(negb _);tauto|exact So].
- exists se;split;[exact A|intros x sh G;exact(So x sh G)].
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>
assert(NE:Y54 r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se;split;[cbn[shkp];exact A|exact(sok_SP se(dec_clock s)u So(YEb(p,dec_clock s)r u Ev NE))]end.
- exists(srem key se);split;[exact A|].
apply(Y6G se s _ key So);intros x N;rewrite Ysw by(intro Q;exact(N(eq_sym Q)));reflexivity.
- assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exists((key,sh)::se);split;[exact A|exact(YDD se _ key sh val So' ltac:(assumption))].
Qed.
Theorem YdXd se de dv(s:state 64 F)v:shkp P se b=true ->sok se e ->lreach b e(panLang.Store de dv)s ->P de=true ->
eval s dv=Some v ->LENGTH(flatten v)=1.
Proof.
intros A So R Hd V.
assert(G:exists se',shkp P se'(panLang.Store de dv)=true /\sok se' s).
{ clear Hd V;induction R as[|p s0 q u R IH L];[exists se;auto|].
destruct IH as(se' & A' & S');exact(Ylbq se' p s0 q u A' S' L). }
destruct G as(se' & A' & S');cbn[shkp]in A';rewrite Hd in A';cbn in A'.
destruct(vsz se' dv)as[[|[k|k|]]|]eqn:Vs;try discriminate A'.
exact(Ydeg se' s dv v 1 S' V Vs).
Qed.
End SHP.
 
Definition bc_de(de:exp 64):bool:=match de with
| Op asm.Add[Var Local x;Panop Mul[Var Local k;panLang.Const c32];panLang.Const c]=>
bool_decide(x=strlit "nodes") && bool_decide(k=strlit "n") && N.eqb(w2n c32)32 && N.leb(w2n c)24
| Op asm.Add[panLang.Load One(Op asm.Add[Var Local x;panLang.Const c48]);Panop Mul[Var Local k;panLang.Const c8]]=>
bool_decide(x=strlit "t") && N.eqb(w2n c48)48 && bool_decide(k=strlit "pos") && N.eqb(w2n c8)8
| _=>false end.
Lemma YjEr {F}(s t:state 64 F)args a:code s=Yi ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")args,s)=(None,t) ->YaaK s args a ->
memory t a=memory s a /\locals t=locals s /\memaddrs t=memaddrs s.
Proof.
intros C E Av;pose proof E as E0.
destruct(YbI _ _ _ _ _ E I)as(vs & p & ls & rt & v & u & Args & L & Run & _ & ->).
assert(Ck:clock s<>0).
{ intro Z;rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite Args,L in E0;rewrite(proj2(N.eqb_eq _ _)Z)in E0;discriminate E0. }
assert(En:QJ.entry_call s(strlit "memcpy")args p ls rt)by(exists vs;exact(conj Args(conj L Ck))).
split;[|split;[reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))]].
exact(YgH p(set_locals ls(dec_clock s))a C(YaPp s args p ls rt a C En Av)(p,set_locals ls(dec_clock s))(reached_root _ _)(Qbw.checked_callee _ _ _ _ _ _ C En)_ u Run).
Qed.

Definition Yfpz {F}(e:state 64 F)(a:word 64):=exists tab keys nodes order pos size stride cap free next heap,
Yan3 e tab keys nodes order pos size stride cap free next heap /\w2n a+8<=w2n heap /\
(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a).
Definition Yd98 {F}(e:state 64 F)(a:word 64):=exists tab keys nodes order pos size stride cap free next heap,
Yan3 e tab keys nodes order pos size stride cap free next heap /\
(w2n a+8<=w2n heap \/ w2n Yy<=w2n a) /\
(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a).


Lemma YhAN {F}(e:state 64 F)tab keys nodes order pos size stride cap free next heap a:
Yan3 e tab keys nodes order pos size stride cap free next heap ->w2n Yy<=w2n a ->Yd98 e a.
Proof.
intros Ready High;pose proof Ready as(_ & _ & ((NL & NR & OR) & _) & _).
exists tab,keys,nodes,order,pos,size,stride,cap,free,next,heap.
split;[exact Ready|split;[right;exact High|split;right;lia]].
Qed.
Lemma YeLj:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdHK {F}(e:state 64 F)tab keys nodes order pos size stride cap free next heap bd ls rt:
Yan3 e tab keys nodes order pos size stride cap free next heap ->
QJ.entry_call e(strlit "htab_new_node")[Var Local(strlit "t")]bd ls rt ->
bd=Yh guestFn_htab_new_node /\Yan3(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool)(vs & Args & Lk & _).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T;rewrite T in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite C,YeLj in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr & live & rest & (H72 & Nd & All & Links) & Sep & Fr & Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(YakF e(set_locals(FEMPTY |++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma YeLs(a nodes0 nodes' idx c:word 64)(cap0 cap' heap:N):
w2n nodes'+(cap'+1)*32<=dimword 64 ->w2n idx<=cap' ->w2n c<=24 ->w2n a+8<=heap ->
((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/heap<=w2n nodes') ->
w2n a+8<=w2n(YbJ nodes' idx c) \/w2n(YbJ nodes' idx c)+8<=w2n a.
Proof.
intros Fit I C Hp Cases;rewrite YqO with(cap:=cap')by(try lia;exact Fit).
destruct Cases as[([= -> ->] & [L|R])|L];lia.
Qed.
Example int_checks:let b:=Yh guestFn_htab_new_internal in
shkp bc_de(params(strlit "htab_new_internal"))b=true /\forallb(kstrict(strlit "n"))(subs(match b with DecCall _ _ _ _ q=>q|_=>panLang.Skip end))=true /\
forallb(kstrict(strlit "nodes"))(subs(match b with DecCall _ _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end))=true /\
forallb(fun q=>match q with panLang.Store de _=>negb(bc_de de) ||
match de with Op asm.Add[Var Local _;_;_]=>true |_=>false end |_=>true end)(subs b)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yftv de:bc_de de=true ->match de with Op asm.Add[Var Local _;_;_]=>true |_=>false end=true ->
exists c32 c,de=Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const c32];panLang.Const c] /\w2n c32=32 /\w2n c<=24.
Proof.
intros H Shape;unfold bc_de in H;gdestr H;try discriminate Shape.
repeat rewrite andb_true_iff in H;destruct H as(((H1 & H2) & H3) & H4).
apply bool_decide_spec in H1,H2;apply N.eqb_eq in H3;apply N.leb_le in H4;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma YhSp(c32:word 64):w2n c32=32 ->c32=n2w 32.
Proof. intros H;apply w2n_11;rewrite H;reflexivity. Qed.
Lemma YeLu {F}(s:state 64 F)nodes idx c32 c dst:FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes) ->
FLOOKUP(locals s)(strlit "n")=Some(ValWord idx) ->w2n c32=32 ->
eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const c32];panLang.Const c])=Some(ValWord dst) ->
dst=YbJ nodes idx c.
Proof.
intros Hn Hi C32 E;rewrite(YhSp c32 C32)in E;cbn[eval extra.OPT_MMAP]in E;rewrite Hn,Hi in E;cbn in E;injection E as <-.
unfold YbJ;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YjhO {F}(e u:state 64 F)(a:word 64)de dv dst v:Yd98 e a ->sok(params(strlit "htab_new_internal"))e ->
lreach(Yh guestFn_htab_new_internal)e(panLang.Store de dv)u ->bc_de de=true ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros(tab & keys & nodes & order & pos & size & stride & cap & free & next & heap & Rd & Ah & An & Ao)So L Bc D V.
destruct int_checks as(Sh & Kn & Kno & Site).
pose proof(YdXd bc_de _ e _ de dv u v Sh So L Bc V)as Len.
pose proof(proj1(forallb_forall _ _)Site _(lreach_sub _ _ _ _ L))as Sd;cbv beta iota in Sd;rewrite Bc in Sd;cbn in Sd.
destruct(Yftv de Bc Sd)as(c32 & c & -> & C32 & Cb).
pose proof Rd as(C & T & _).
cbn[Yh guestFn_htab_new_internal body]in L.
apply Yhi in L;destruct L as[[E0 _]|(bd & ls & rt & val & z & En & Run & S1 & S2 & L)];[discriminate E0|].
destruct(YdHK e _ _ _ _ _ _ _ _ _ _ _ bd ls rt Rd En)as(-> & Rd').
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx & keys' & nodes' & order' & cap' & -> & Lay' & Arr).
pose proof Lay' as((NL & NR & OR) & Ix & _ & _ & _ & _ & _ & _ & _ & S40 & _ & _).
pose proof(Yb3l _ _ _ _ _ Kn L)as Nu;rewrite Yni in Nu.
apply Yl1 in L;destruct L as[[E0 _]|(nv & Ev & _ & L)];[discriminate E0|].
assert(T1:Ya(set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))(strlit "t")tab)by(apply hw_other;[discriminate|exact T]).
pose proof(Yb2S _ _ _ _ _ T1 Ev)as Nv;rewrite add0w in Nv.
change(memory(set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))(tab+n2w 40)%w)with(Yj z tab 40)in Nv.
rewrite(proj2 S40)in Nv;subst nv.
pose proof(Yb3l _ _ _ _ _ Kno L)as Nod;rewrite Yni in Nod.
pose proof(YeLu u nodes' idx c32 c dst Nod Nu C32 D)as ->.
apply Yb2w;[exact Len|].
pose proof(w2n_lt Yy)as HL.
assert(Cases:(nodes',cap')=(nodes,cap) /\(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) \/w2n heap<=w2n nodes').
{ destruct Arr as[Eq|(_ & Hn & _)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact An]|right;exact Hn]. }
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;rewrite YqO with(cap:=cap')in Eq by lia;lia].
destruct(YeLs a nodes nodes' idx c cap cap'(w2n heap)ltac:(lia)Ix Cb Ah Cases)as[Lo|Hi];intro E;subst a;lia.
Qed.




Example leaf_checks:let b:=Yh guestFn_htab_new_leaf in
shkp bc_de(params(strlit "htab_new_leaf"))b=true /\forallb(kstrict(strlit "n"))(subs(match b with DecCall _ _ _ _ q=>q|_=>panLang.Skip end))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma Yctj {F}(x y:state 64 F)nodes idx c dv0(cell:word 64)cap:
FLOOKUP(locals x)(strlit "nodes")=Some(ValWord nodes) ->FLOOKUP(locals x)(strlit "n")=Some(ValWord idx) ->
w2n nodes+(cap+1)*32<=dimword 64 ->w2n idx<=cap ->w2n c<32 ->w2n cell+8<=w2n nodes ->
(forall v0,eval x dv0=Some v0 ->LENGTH(flatten v0)=1) ->
evaluate(panLang.Store(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const(n2w 32)];panLang.Const c])dv0,x)=(None,y) ->
memory y cell=memory x cell /\locals y=locals x /\memaddrs y=memaddrs x.
Proof.
intros Hn Hi Fit I C Below Len E.
destruct(Y6N _ _ _ _ E)as(Lc & _ & _ & Mx).
split;[|split;[exact Lc|]].
- apply Mx;intros dst0 v0 D0 V0.
pose proof(YeLu x nodes idx(n2w 32)c dst0 Hn Hi eq_refl D0)as ->.
apply Yb2w;[exact(Len _ V0)|].
intro Q;apply(f_equal w2n)in Q;rewrite(YqO nodes idx c cap Fit I C)in Q;lia.
- exact(proj1(evaluate_invariants _ _ _ _ E)).
Qed.
Lemma Yj5K {F}(s:state 64 F)op es v:eval s(Panop op es)=Some v ->LENGTH(flatten v)=1.
Proof.
intros E;cbn[eval]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E.
all:destruct(pan_op _ _);cbn in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Example leaf_more:let b:=Yh guestFn_htab_new_leaf in
forallb(kstrict(strlit "nodes"))(subs(match b with DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _ q))))=>q|_=>panLang.Skip end))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfGp {F}(s:state 64 F)c v:eval s(panLang.Const c)=Some v ->LENGTH(flatten v)=1.
Proof. intros E;cbn in E;injection E as <-;reflexivity. Qed.
Lemma YlIa {F}(s:state 64 F)k w v:FLOOKUP(locals s)k=Some(ValWord w) ->eval s(Var Local k)=Some v ->LENGTH(flatten v)=1.
Proof. intros H E;cbn[eval]in E;rewrite H in E;injection E as <-;reflexivity. Qed.
Lemma YhHr de:bc_de de=true ->match de with Op asm.Add[Var Local _;_;_]=>true |_=>false end=false ->
exists c48 c8,de=Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c48]);Panop Mul[Var Local(strlit "pos");panLang.Const c8]] /\
w2n c48=48 /\w2n c8=8.
Proof.
intros H Shape;unfold bc_de in H;gdestr H;try discriminate Shape.
repeat rewrite andb_true_iff in H;destruct H as(((H1 & H2) & H3) & H4).
apply bool_decide_spec in H1,H3;apply N.eqb_eq in H2,H4;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma YjTi {F}(s:state 64 F)tab ord p c48 c8 dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->
memory s(tab+n2w 48)%w=Word ord ->FLOOKUP(locals s)(strlit "pos")=Some(ValWord p) ->w2n c48=48 ->w2n c8=8 ->
eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c48]);Panop Mul[Var Local(strlit "pos");panLang.Const c8]])=Some(ValWord dst) ->
dst=(ord+(p*n2w 8+n2w 0))%w.
Proof.
intros Ht Mo Hp C48 C8 E;rewrite(w2n_11 c48(n2w 48))in C48 by(rewrite C48;reflexivity);rewrite(w2n_11 c8(n2w 8))in C8 by(rewrite C8;reflexivity).
subst c48 c8;cbn[eval extra.OPT_MMAP]in E;rewrite Ht,Hp in E;cbn in E.
destruct(classical_dec _);[|discriminate E].
rewrite add0w,Mo in E;cbn in E;injection E as <-;reflexivity.
Qed.
Theorem YjrS {F}(e u:state 64 F)(a:word 64)de dv dst v:Yd98 e a ->sok(params(strlit "htab_new_leaf"))e ->
lreach(Yh guestFn_htab_new_leaf)e(panLang.Store de dv)u ->bc_de de=true ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros(tab & keys & nodes & order & pos & size & stride & cap & free & next & heap & Rd & Ah & An & Ao)So L Bc D V.
destruct leaf_checks as(Sh & Kn);pose proof leaf_more as Kno.
pose proof(YdXd bc_de _ e _ de dv u v Sh So L Bc V)as Len.
pose proof Rd as(C & T & Lay0 & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool).
assert(Str:stride<dimword 64)by(pose proof(Fit stride(or_introl eq_refl));nia).
pose proof(w2n_lt Yy)as HL.
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vval & Lv & Sv).
cbn[Yh guestFn_htab_new_leaf body]in L.
apply Yhi in L;destruct L as[[E0 _]|(bd & ls & rt & val & z & En & Run & _ & _ & L)];[discriminate E0|].
destruct(YdHK e _ _ _ _ _ _ _ _ _ _ _ bd ls rt Rd En)as(-> & Rd').
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx & keys' & nodes' & order' & cap' & -> & Lay' & Arr).
pose proof Lay' as((NL & NR & OR) & Ix & Pc & KL & KR & SzL & S0 & S8 & S32 & S40 & S24 & S48).
pose proof(Yb3l _ _ _ _ _ Kn L)as Nu;rewrite Yni in Nu.
set(x1:=set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))in L.
assert(T1:Ya x1(strlit "t")tab)by(apply hw_other;[discriminate|exact T]).
apply Yl1 in L;destruct L as[[E0 _]|(kv & Ek & _ & L)];[discriminate E0|].
pose proof(Yb2S _ _ _ _ _ T1 Ek)as Kv;rewrite add0w in Kv.
change(memory x1(tab+n2w 0)%w)with(Yj z tab 0)in Kv;rewrite(proj2 S0)in Kv;subst kv.
set(x2:=set_var(strlit "klen")(ValWord(n2w size))x1)in L.
assert(T2:Ya x2(strlit "t")tab)by(apply hw_other;[discriminate|exact T1]).
apply Yl1 in L;destruct L as[[E0 _]|(sv & Es & _ & L)];[discriminate E0|].
pose proof(Yb2S _ _ _ _ _ T2 Es)as Svv;rewrite add0w in Svv.
change(memory x2(tab+n2w 8)%w)with(Yj z tab 8)in Svv;rewrite(proj2 S8)in Svv;subst sv.
set(x3:=set_var(strlit "stride")(ValWord(n2w stride))x2)in L.
assert(T3:Ya x3(strlit "t")tab)by(apply hw_other;[discriminate|exact T2]).
assert(C3:code x3=Yi).
{ unfold x3,x2,x1;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C. }
apply Yew in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[discriminate E0|sfree L|].
assert(A1:eval x3(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 32)]);Panop Mul[Var Local(strlit "n");Var Local(strlit "stride")]])
=Some(ValWord(keys'+(idx*n2w stride+n2w 0)))%w).
{ cbn[eval extra.OPT_MMAP];unfold Ya in T3;rewrite T3;cbn.
destruct(classical_dec _)as[Dm|Nd].
- rewrite add0w;change(memory z(tab+n2w 32)%w)with(Yj z tab 32);rewrite(proj2 S32);cbn;reflexivity.
- exfalso;apply Nd;rewrite add0w;exact(proj1 S32). }
assert(Kw:w2n(keys'+(idx*n2w stride+n2w 0))%w=w2n keys'+w2n idx*stride).
{ rewrite(proj1 WORD_ADD_0).
replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,Yq;[reflexivity|].
assert(w2n idx*stride<=w2n idx*stride)by lia;lia. }
assert(Mc:forall cell:word 64,w2n cell+8<=w2n tab+88 ->memory x4 cell=memory x3 cell /\locals x4=locals x3 /\memaddrs x4=memaddrs x3).
{ intros cell Cl;apply(YjEr x3 x4 _ cell C3 E4).
intros d src ln A;cbn[extra.OPT_MMAP]in A;rewrite A1 in A.
assert(Kl:eval x3(Var Local(strlit "klen"))=Some(ValWord(n2w size))).
{ cbn[eval];unfold x3;rewrite Ysw by discriminate;unfold x2;apply Yni. }
rewrite Kl in A;destruct(eval x3(Var Local(strlit "key")))as[kv|];cbn in A;[|discriminate A].
injection A as <- _ <-.
rewrite w2n_n2w,N.mod_small by lia;rewrite Kw.
assert(w2n idx*stride<=w2n idx*stride)by lia.
split;[lia|split;[lia|left;lia]]. }
destruct(Mc tab ltac:(lia))as(_ & L4 & _).
assert(T4:Ya x4(strlit "t")tab)by(unfold Ya;rewrite L4;exact T3).
apply Yl1 in L;destruct L as[[E0 _]|(nv & En4 & _ & L)];[discriminate E0|].
pose proof(Yb2S _ _ _ _ _ T4 En4)as Nv;rewrite add0w in Nv.
rewrite(proj1(Mc(tab+n2w 40)%w ltac:(rewrite Yq by lia;lia)))in Nv.
change(memory x3(tab+n2w 40)%w)with(Yj z tab 40)in Nv;rewrite(proj2 S40)in Nv;subst nv.
pose proof(Yb3l _ _ _ _ _ Kno L)as Nod;rewrite Yni in Nod.
assert(Cases:(nodes',cap')=(nodes,cap) /\(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) \/w2n heap<=w2n nodes').
{ destruct Arr as[Eq|(_ & Hn & _)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact An]|right;exact Hn]. }
destruct(match de with Op asm.Add[Var Local _;_;_]=>true |_=>false end)eqn:Form.
- destruct(Yftv de Bc Form)as(c32 & c & -> & C32 & Cb).
pose proof(YeLu u nodes' idx c32 c dst Nod Nu C32 D)as ->.
apply Yb2w;[exact Len|].
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;rewrite YqO with(cap:=cap')in Eq by lia;lia].
destruct(YeLs a nodes nodes' idx c cap cap'(w2n heap)ltac:(lia)Ix Cb Ah Cases)as[Lo'|Hi'];intro E;subst a;lia.
- destruct(YhHr de Bc Form)as(c48 & c8 & -> & C48 & C8).
assert(Cl24:w2n(tab+n2w 24:word 64)+8<=w2n nodes')by(rewrite Yq by lia;lia).
assert(Cl48:w2n(tab+n2w 48:word 64)+8<=w2n nodes')by(rewrite Yq by lia;lia).
assert(N4:FLOOKUP(locals x4)(strlit "n")=Some(ValWord idx)).
{ rewrite L4;unfold x3;rewrite Ysw by discriminate;unfold x2;rewrite Ysw by discriminate;unfold x1;apply Yni. }
assert(V4:FLOOKUP(locals x4)(strlit "value")=Some vval).
{ rewrite L4;unfold x3;rewrite Ysw by discriminate;unfold x2;rewrite Ysw by discriminate;unfold x1;rewrite Ysw by discriminate;exact Lv. }
assert(K4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size))).
{ rewrite L4;unfold x3;rewrite Ysw by discriminate;unfold x2;apply Yni. }
set(x5:=set_var(strlit "nodes")(ValWord nodes')x4)in L.
assert(Nd5:FLOOKUP(locals x5)(strlit "nodes")=Some(ValWord nodes'))by apply Yni.
assert(N5:FLOOKUP(locals x5)(strlit "n")=Some(ValWord idx))by(unfold x5;rewrite Ysw by discriminate;exact N4).
assert(R5:forall c,c=(tab+n2w 24)%w \/c=(tab+n2w 48)%w ->memory x5 c=memory z c).
{ intros c[-> | ->];change(memory x5)with(memory x4);
[rewrite(proj1(Mc(tab+n2w 24)%w ltac:(rewrite Yq by lia;lia)))|rewrite(proj1(Mc(tab+n2w 48)%w ltac:(rewrite Yq by lia;lia)))];reflexivity. }
apply Yew in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|].
destruct(Yctj x5 x6 nodes' idx(n2w 0)_(tab+n2w 24)%w cap' Nd5 N5 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl24
(YfGp x5 _)E6)as(M6a & L6 & _).
destruct(Yctj x5 x6 nodes' idx(n2w 0)_(tab+n2w 48)%w cap' Nd5 N5 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48
(YfGp x5 _)E6)as(M6b & _ & _).
assert(Nd6:FLOOKUP(locals x6)(strlit "nodes")=Some(ValWord nodes'))by(rewrite L6;exact Nd5).
assert(N6:FLOOKUP(locals x6)(strlit "n")=Some(ValWord idx))by(rewrite L6;exact N5).
apply Yew in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|].
assert(Vl:forall v0,eval x6(Var Local(strlit "value"))=Some v0 ->LENGTH(flatten v0)=1).
{ intros v0 E;cbn[eval]in E;rewrite L6 in E;change(FLOOKUP(locals x4)(strlit "value")=Some v0)in E;rewrite V4 in E;injection E as <-.
destruct(YcBi _ Sv)as(y & ->);reflexivity. }
destruct(Yctj x6 x7 nodes' idx(n2w 8)_(tab+n2w 24)%w cap' Nd6 N6 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl24 Vl E7)as(M7a & L7 & D7).
destruct(Yctj x6 x7 nodes' idx(n2w 8)_(tab+n2w 48)%w cap' Nd6 N6 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48 Vl E7)as(M7b & _ & _).
assert(T7:Ya x7(strlit "t")tab).
{ unfold Ya;rewrite L7,L6;unfold x5;rewrite Ysw by discriminate;exact T4. }
apply Yl1 in L;destruct L as[[E0 _]|(pv & Ep & _ & L)];[discriminate E0|].
pose proof(Yb2S _ _ _ _ _ T7 Ep)as Pv;rewrite add0w in Pv.
rewrite M7a,M6a,R5 in Pv by tauto.
change(memory z(tab+n2w 24)%w)with(Yj z tab 24)in Pv;rewrite(proj2 S24)in Pv;subst pv.
set(x8:=set_var(strlit "pos")(ValWord pos)x7)in L.
assert(Nd8:FLOOKUP(locals x8)(strlit "nodes")=Some(ValWord nodes'))by(unfold x8;rewrite Ysw by discriminate;rewrite L7;exact Nd6).
assert(N8:FLOOKUP(locals x8)(strlit "n")=Some(ValWord idx))by(unfold x8;rewrite Ysw by discriminate;rewrite L7;exact N6).
apply Yew in L;destruct L as[[E0 _]|[L|(x9 & E9 & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|].
destruct(Yctj x8 x9 nodes' idx(n2w 16)_(tab+n2w 48)%w cap' Nd8 N8 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48
(fun v0=>YlIa x8(strlit "pos")pos v0(Yni _ _ _))E9)as(M9 & L9 & _).
assert(Nd9:FLOOKUP(locals x9)(strlit "nodes")=Some(ValWord nodes'))by(rewrite L9;exact Nd8).
assert(N9:FLOOKUP(locals x9)(strlit "n")=Some(ValWord idx))by(rewrite L9;exact N8).
apply Yew in L;destruct L as[[E0 _]|[L|(x10 & E10 & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|].
destruct(Yctj x9 x10 nodes' idx(n2w 24)_(tab+n2w 48)%w cap' Nd9 N9 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48
(Yj5K x9 _ _)E10)as(M10 & L10 & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x11 & _ & L)]];[discriminate E0| |].
+ destruct(store_leaf _ _ _ _ _ _ L)as(Q & _ & ->);injection Q as -> ->.
assert(Tu:FLOOKUP(locals x10)(strlit "t")=Some(ValWord tab)).
{ rewrite L10,L9;unfold x8;rewrite Ysw by discriminate;exact T7. }
assert(Pu:FLOOKUP(locals x10)(strlit "pos")=Some(ValWord pos)).
{ rewrite L10,L9;unfold x8;apply Yni. }
assert(Mu:memory x10(tab+n2w 48)%w=Word order').
{ rewrite M10,M9;unfold x8;change(memory(set_var _ _ x7))with(memory x7);rewrite M7b,M6b,R5 by tauto;exact(proj2 S48). }
pose proof(YjTi x10 tab order' pos(n2w 48)(n2w 8)dst Tu Mu Pu C48 C8 D)as ->.
apply Yb2w;[exact Len|].
assert(Wo:w2n(order'+(pos*n2w 8+n2w 0))%w=w2n order'+8*w2n pos).
{ rewrite(proj1 WORD_ADD_0);replace pos with(n2w(w2n pos):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,Yq;lia. }
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;lia].
clear Wo.
assert(Oc:(order',cap')=(order,cap) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a) \/w2n heap<=w2n order').
{ destruct Arr as[Eq|(_ & _ & Ho)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact Ao]|right;exact Ho]. }
intro E;subst a;rewrite(proj1 WORD_ADD_0)in*.
assert(Wo':w2n(order'+pos*n2w 8)%w=w2n order'+8*w2n pos).
{ replace pos with(n2w(w2n pos):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,Yq;lia. }
rewrite Wo' in *;destruct Oc as[([= -> ->] & [Lo'|Hi'])|Ho];lia.
+ apply Yew in L;destruct L as[[E0 _]|[L|(x12 & _ & L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q & _);discriminate Q|sfree L].
Qed.




Definition halloc(f:funname):Prop:=f=strlit "htab_new_leaf" \/f=strlit "htab_new_internal".
 




Lemma YiZu f:halloc f ->exists ps rf,FLOOKUP Yi f=Some(ps,(Yh(if bool_decide(f=strlit "htab_new_leaf")then guestFn_htab_new_leaf else guestFn_htab_new_internal),rf)).
Proof. intros[-> | ->];do 2 eexists;vm_compute;reflexivity. Qed.
End QJK.

Module Q00.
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
Import Q7t QgP QbFq.
Import QwH.
Import Qak1 QaoI Qaq.
Definition YbqH(tab nodes order:word 64)cap:=
w2n tab+88<=dimword 64 /\w2n nodes+(cap+1)*32<=dimword 64 /\w2n order+(cap+1)*8<=dimword 64 /\
YS tab 88 nodes((cap+1)*32) /\YS tab 88 order((cap+1)*8) /\
YS nodes((cap+1)*32)order((cap+1)*8).
Lemma YaUY tab nodes order cap idx pos:
YbqH tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
(forall i off,i<88 ->w2n off<32 ->(tab+n2w i)%w<>YbJ nodes idx off) /\
(forall i,i<88 ->(tab+n2w i)%w<>Ye8 order pos) /\
(forall off,w2n off<32 ->YbJ nodes idx off<>Ye8 order pos).
Proof.
intros(H & Nodes & Order & NH & OH & NO)I J;unfold YS in *.
assert(Ord:w2n(Ye8 order pos)=w2n order+w2n pos*8).
{ rewrite YagQ,Yq by lia;lia. }
assert(Node:forall off,w2n off<32 ->w2n(YbJ nodes idx off)=w2n nodes+w2n idx*32+w2n off)by(intros;apply(YqO _ _ _ cap);assumption).
split;[intros i off Low Small E;apply(f_equal w2n)in E;rewrite Yq,Node in E by lia;lia|split].
- intros i Low E;apply(f_equal w2n)in E;rewrite Yq,Ord in E by lia;lia.
- intros off Small E;apply(f_equal w2n)in E;rewrite Node,Ord in E by lia;lia.
Qed.
Lemma YeaG {F}(s t:state 64 F)tab nodes order idx cap off e value:
YbqH tab nodes order cap ->w2n idx<=cap ->w2n off<32 ->
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->eval s e=Some(Val value) ->
evaluate(Store(YGC(strlit "n")off)e,s)=(None,t) ->header_frame s t tab.
Proof.
intros Layout Ix O B Id V E;split;[exact(proj1(Ybi _ _ _ _ E))|split;[exact(proj1(evaluate_invariants _ _ _ _ E))|]].
intros i Small;apply(YaeB _ _ _ _ _ _(YBj _ _ _ _ off B Id)V E).
exact(proj1(YaUY _ _ _ _ idx idx Layout Ix Ix)i off Small O).
Qed.
Lemma YhCB {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YbqH tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
Ya s(strlit "t")tab -> Ya s(strlit "n")idx -> Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yaj s tab 40 nodes -> Yaj s tab 24 pos -> Yaj s tab 48 order ->
evaluate(Ya5O,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord idx /\Ykm t nodes idx 24(bytes*n2w 8)%w /\memory t(Ye8 order pos)=panSem.Word idx /\Yj t tab 24=panSem.Word(pos+n2w 1)%w) /\
(forall a,~YTo nodes idx a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->
memory t a=memory s a).
Proof.
intros Layout Ix Bound T I K V(Dn & Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & Read & Body & ->).
change(eval s(YeB 40)=Some v)in Read;rewrite(Ydn _ _ _ _ T Dn Mn)in Read;injection Read as <-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in *.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yav;[discriminate|exact I]).
destruct(YcM _ _ _ _ _ _ Body)as(u & S0 & Tail).
pose proof(YeaG one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu & Du & Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcM _ _ _ _ _ _ Tail)as(z & S8 & More).
destruct(YeaG u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz & Dz & Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v & fin & Read & Writes & ->).
change(eval z(YeB 24)=Some v)in Read.
assert(CountZ:Yaj z tab 24 pos).
{ destruct Count as(D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydn _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as <-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in *.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yav;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcM _ _ _ _ _ _ Writes)as(endst & S16 & Mark).
destruct(YeaG pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le & De & He).
assert(OrdE:Yaj endst tab 48 order).
{ destruct Ord as(D & C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
destruct(YaUY tab nodes order cap idx pos Layout Ix Bound)as(NH & OH & NO).
assert(Sep:(tab+n2w 48)%w<>YbJ nodes idx(n2w 24))by(apply NH;reflexivity).
assert(Sep1:YbJ nodes idx(n2w 24)<>Ye8 order pos)by(apply NO;reflexivity).
assert(Sep2:YbJ nodes idx(n2w 24)<>(tab+n2w 24)%w)by(intro E;apply(NH 24(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E).
assert(Sep3:Ye8 order pos<>(tab+n2w 24)%w)by(intro E;apply(OH 24 ltac:(reflexivity));symmetry;exact E).
split.
{ apply(Yghz endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yav;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact K]]]]. }
intros a Outside DOrd DCount;assert(D:forall k,List.In k[0;8;16;24] ->a<>YbJ nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
assert(O:memory fin a=memory endst a).
{ apply(Yghy endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
try solve[apply D;cbn;auto 6];unfold Ya;rewrite Le;
first[exact Bp|exact Ip|exact P|apply Yav;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yav;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;
rewrite(YaeB pre endst _(Var Local(strlit "pos"))_(Word pos) (YBj pre _ _ _(n2w 16)Bp Ip)P S16 a(D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(YaeB u z _(Var Local(strlit "value"))_ value(YBj u _ _ _(n2w 8)Bu Iu)Vu S8 a(D 8 ltac:(cbn;auto))).
exact(YaeB one u _(panLang.Const(n2w 0))_(Word(n2w 0)) (YBj one _ _ _(n2w 0)B I1)eq_refl S0 a(D 0 ltac:(cbn;auto))).
Qed.
End Q00.

Module QOA.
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
Import Q7t QgP QbFq.
Import Qak1 QwH.
Import QkX.
Import Q00 Qaq.
Lemma YhCC {F} (s t:state 64 F)tab keys idx stride size :
code s=Yi -> Ya s(strlit "t")tab ->
memaddrs s(tab+n2w 32)%w -> Yj s tab 32=panSem.Word keys ->
Ya s(strlit "n") (n2w idx) -> Ya s(strlit "stride") (n2w stride) -> Ya s(strlit "klen") (n2w size) ->
w2n keys+idx*stride+size<=dimword 64 ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(Y5R,s)=(None,t) ->
locals t=locals s /\forall a,(w2n a+8<=w2n keys+idx*stride \/ w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Above Addr Fit Run.
assert(D:eval s YXU=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold YXU;cbn[eval extra.OPT_MMAP];rewrite(Ydn _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yq keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t YXU(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;lia)Run)as(Loc & O).
split;[exact Loc|];intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Definition Yml {F}(s:state 64 F)tab keys nodes order pos size stride cap:=
YbqH tab nodes order cap /\YS tab 88 keys((cap+1)*stride) /\
0<stride /\size<=stride /\size+32<dimword 64 /\w2n keys+(cap+1)*stride<=dimword 64 /\
Yaj s tab 0(n2w size) /\Yaj s tab 8(n2w stride) /\Yaj s tab 32 keys /\
Yaj s tab 40 nodes /\Yaj s tab 24 pos /\Yaj s tab 48 order.
Theorem Yfqm {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
w2n idx<=cap ->w2n pos<=cap ->Yml s tab keys nodes order pos size stride cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord idx /\Ykm t nodes idx 24(n2w size*n2w 8)%w /\memory t(Ye8 order pos)=panSem.Word idx /\Yj t tab 24=panSem.Word(pos+n2w 1)%w) /\
(forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~YTo nodes idx a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a).
Proof.
intros Code T I V Ix Bound(Ranges & Apart & Positive & Width & Small & KeyRoof & Len & Str & Key & Nodes & Count & Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last & Read & Tail & ->).
rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in *.
assert(T1:Ya one(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w & fin & Read & Body & ->).
rewrite(Ydn _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as <-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in *.
assert(T2:Ya two(strlit "t")tab)by(apply Yav;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yav;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yav;[discriminate|apply YaS]).
destruct(Ydl _ _ _ _ _(YlT Y5R eq_refl)Body)as(u & Copy & Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
assert(Offset:w2n keys+w2n idx*stride<dimword 64)by nia.
assert(KeyEnd:w2n keys+w2n idx*stride+size<=dimword 64)by nia.
destruct(YhCC two u tab keys(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 KeyEnd Offset Small Copy)as(Lu & Frame).
assert(Hu:forall f,f+8<=88 ->Yj u tab f=Yj two tab f).
{ intros f In;apply Frame;rewrite Yq by(destruct Ranges as(H & _);lia);unfold YS in Apart;nia. }
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 -> Yaj s tab f x -> Yaj u tab f x).
{ intros f x B(D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(YhCB u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores)as(Result & Keep).
split;[exact Result|intros a Outside Out Dist CountDist;transitivity(memory u a);[exact(Keep a Out Dist CountDist)|exact(Frame a Outside)]].
Qed.
Theorem YhCz {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
w2n idx<=cap ->w2n pos<=cap ->Yml s tab keys nodes order pos size stride cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n idx*stride \/ w2n keys+w2n idx*stride+size<=w2n a) ->
~YTo nodes idx a ->a<>Ye8 order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros C T I V Ix Bound Layout Run.
exact(proj2(Yfqm s t tab idx size stride keys nodes order pos cap value ret C T I V Ix Bound Layout Run)).
Qed.
End QOA.

Module Qabh.
Import QgP.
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
Import Q00 QOA Qaq QwX.
Lemma YiKD {F} (s t:state 64 F)tab leaf free next size stride keys nodes order pos cap value ret :
code s=Yi -> Ya s(strlit "t")tab -> Ya s(strlit "n")leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) -> Ydj s tab free next cap stride ->
Yml s tab keys nodes order pos size stride cap -> w2n leaf<=cap -> w2n pos<cap ->
evaluate(YZH,s)=(Some(panSem.Return ret),t) ->
Ykm t nodes leaf 24(n2w size*n2w 8)%w /\ memory t(Ye8 order pos)=panSem.Word leaf /\
ret=ValWord leaf /\ globals t=globals s /\ Ydj t tab free next cap stride /\
Yml t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
destruct(Yfqm s t tab leaf size stride keys nodes order pos cap value ret C T I V Ix ltac:(lia)Layout Run)as((Id & Tag & Ord & NewCount) & Outside).
assert(New:Yaj t tab 24(pos+n2w 1)%w)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Count)|exact NewCount]).
destruct(YaUY tab nodes order cap leaf pos Ranges Ix ltac:(lia))as(NH & OH & NO).
assert(Frame:forall off,off+8<=88 ->off<>24 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Room Diff;apply Outside.
- rewrite Yq by(destruct Ranges as(H & _);lia);unfold YS in Apart;nia.
- intros(k & In & Eq);apply(NH off(n2w k)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq].
- apply OH;lia.
- intro Eq;apply Ydg in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
assert(Keep:forall off w,off+8<=88 -> off<>24 -> Yaj s tab off w -> Yaj t tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|unfold Yj;rewrite Frame by assumption];assumption. }
split;[exact Tag|split;[exact Ord|]].
split;[exact(Yghf s t leaf ret I Run)|split;[exact(globals_check_sound _ YzT YZH eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- unfold Yml;repeat first[assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem Ya43 {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)next cap stride -> w2n next<=cap -> w2n pos<cap ->
Yml s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Ykm t nodes next 24(n2w size*n2w 8)%w /\ memory t(Ye8 order pos)=panSem.Word next /\
ret=ValWord next /\ globals t=globals s /\ Ydj t tab(n2w 0) (next+n2w 1)%w cap stride /\
Yml t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Apart & Stride & Width & Fit & KeyRoom & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO).
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(split;[nia|exact Fit]).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

assert(H:YC0 entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(Ycpb entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaiE entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> & Changed & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>64 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:Yml pre tab keys nodes order pos size stride cap).
{ unfold Yml;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(YiKD pre fin tab next(n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp(YaS _ _ _)Vp HeadP LayoutP Ix P Tail)as(Tag & Ord & Id & Gl & Hf & Lf).
split;[exact Tag|split;[exact Ord|]].
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End Qabh.

Module QlZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Definition YeVJ:=Eval vm_compute in call_closure 5000[] [strlit "htab_find_leaf";strlit "memeq";strlit "htab_first_diff"].
Definition YbwS(f:funname):bool:=existsb(fun g=>bool_decide(g=f))YeVJ.
Example rd_checks:forallb(YaE YbuD YbwS)(functions guestAst)=true /\
forallb(fun f=>preserves_key(strlit "heap_ptr")8 f)YeVJ=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YkqO f:YbwS f=true ->exists ps bf rf,FLOOKUP Yi f=Some(ps,(bf,rf)) /\excludes_site YbuD YbwS bf=true.
Proof.
intros Ra;unfold YbwS in Ra;apply existsb_exists in Ra as(g & Ig & Eg);apply bool_decide_spec in Eg;subst g.
unfold YeVJ in Ig;cbn in Ig;destruct Ig as[<-|[<-|[<-|[]]]];do 3 eexists;split;vm_compute;reflexivity.
Qed.
Lemma YbOI {F}(s:state 64 F)f args b ls rt r z:YbwS f=true ->code s=Yi ->
QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->
memory z=memory s /\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\memaddrs z=memaddrs s /\code z=code s.
Proof.
intros Ra C En Run;destruct rd_checks as(Tab & Gk).
destruct(YkqO f Ra)as(ps & bf & rf & Fl & Ex).
pose proof(Qij.lookup_body s _ _ _ _ _ _ _ _ C En Fl)as ->.
assert(Cc:code(set_locals ls(dec_clock s))=Yi)by exact C.
split;[|split;[|split]].
- apply functional_extensionality_dep;intros a.
assert(Layout:YeI bf(set_locals ls(dec_clock s))a).
{ split;intros e0 value st dst;[intros v0 Reach|intro Reach];
pose proof(YaT YbuD YbwS Tab _ _ _ st Cc Ex Reach)as Imp;discriminate Imp. }
exact(YgH bf _ a Cc Layout(bf,_)(reached_root _ _)(YbD0 _ _ _ _ Fl)r z Run).
- assert(Pk:preserves_key(strlit "heap_ptr")8 f=true).
{ unfold YbwS in Ra;apply existsb_exists in Ra as(g & Ig & Eg);apply bool_decide_spec in Eg;subst g.
exact(proj1(forallb_forall _ _)Gk f Ig). }
pose proof En as(vs & _ & Lk & _);rewrite C in Lk.
exact(Ybw(strlit "heap_ptr")8 f Pk vs bf ls rt Lk _ z r Cc Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- rewrite(evaluate_code_invariant _ _ _ _ Run);reflexivity.
Qed.
Lemma YdHL {F}(s t:state 64 F)tab keys nodes order pos size stride cap free next heap:
Yan3 s tab keys nodes order pos size stride cap free next heap ->code t=code s ->memory t=memory s ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->Ya t(strlit "t")tab ->
Yan3 t tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool)Ct Mt Dt Gt Tt.
split;[rewrite Ct;exact C|].
split;[exact Tt|].
split;[unfold YdP,Yaj,Yj in *;rewrite Mt,Dt;exact Lay|].
split;[unfold Ydj,Yj in *;rewrite Mt,Dt;exact Head|].
split;[unfold Yo in *;rewrite Gt;exact Hp|].
do 8(split;[assumption|]).
intros Fz;destruct(Pool Fz)as(fr & live & rest & (H72 & Nd & All & Links) & Sep & Fr & Acc).
exists fr,live,rest;split;[|split;[exact Sep|split;[exact Fr|rewrite Dt;exact Acc]]].
split;[unfold Yaj,Yj in *;rewrite Mt,Dt;exact H72|split;[exact Nd|split;[exact All|]]].
exact(YakF s t nodes _ Links(fun i _=>ltac:(rewrite Mt;reflexivity))).
Qed.

Import Qe0 QaG Qar Qa4 QAb.
 
Definition YKf {F}(e:state 64 F)(hp:word 64)r:=
mapped e /\Ya e(strlit "t")(Yv r) /\Yo e hp /\w2n hp<=w2n Yy /\Ybb e hp r.
Lemma YD0:w2n Yy=2952790016. Proof. vm_compute;reflexivity. Qed.
Lemma Yc8q:scratchStart=2952790016. Proof. vm_compute;reflexivity. Qed.
Lemma Ygr0(nodes i:word 64)cap:sourceBase<=w2n nodes ->w2n nodes+(cap+1)*32<=2952790016 ->aligned 3 nodes=true ->
w2n i<=cap ->ordinaryDomain(YbJ nodes i(n2w 0)).
Proof.
intros Lo Hi Al Ix.
assert(W:w2n(YbJ nodes i(n2w 0))=w2n nodes+w2n i*32+0)by(rewrite(YqO nodes i(n2w 0)cap);[reflexivity|change(dimword 64)with 18446744073709551616;lia|exact Ix|vm_compute;reflexivity]).
apply Y5E;[rewrite W;lia|rewrite W,Yc8q;lia|].
apply aligned_iff;rewrite W;apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+w2n i*32+0)mod 8=0).
rewrite N.add_0_r;rewrite N.Div0.add_mod,Al,N.add_0_l,N.Div0.mod_mod;replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity.
Qed.
Theorem YdWx {F}(e:state 64 F)hp r:YKf e hp r ->
let a:=table_arrays_at r in let tab:=Yv r in let cap:=YcT a in
exists pos next live slots,Yan3 e tab(array_keys a)(array_nodes a)(array_order a)pos(Yas r)(table_stride r)cap(Yri slots)next hp /\
YuG e tab(array_nodes a)next live slots /\YsZ pos next slots /\0<w2n next<=cap /\2<=cap /\
sourceBase<=w2n tab /\aligned 3(array_nodes a) /\8<=table_stride r.
Proof.
cbv zeta;intros(M & T & Hp & Hl & Sb & Kw & S8 & Ru).
destruct Ru as(Half & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
pose proof Lay as((NL & NR & OR) & KL & KR & P & W & _).
rewrite YD0 in Hl,OR.
set(cap:=YcT(table_arrays_at r))in *.
assert(C2:2<=cap)by(unfold cap,YcT;lia).
exists pos,next,live,slots;split;[|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact C2|split;[exact Sb|split;[exact An|exact S8]]]]]]].
split;[exact(proj1 M)|split;[exact T|split;[exact Lay|split;[exact Head|split;[exact Hp|]]]]].
split;[lia|split;[rewrite YD0;lia|split;[change(dimword 64)with 18446744073709551616;lia|]]].
split;[unfold YjO;intros w[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia|].
split;[unfold YjW;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia|].
split;[change(dimword 64)with 18446744073709551616;nia|split;[lia|split;[lia|]]].
destruct slots as[|i rest];cbn[Yri];[intro Z;exfalso;exact(Z eq_refl)|intros _].
exists next,live,rest;split;[exact Pool|].
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ii _]_];subst.
split;[split;[change(dimword 64)with 18446744073709551616;lia|split;[change(dimword 64)with 18446744073709551616;lia|left;lia]]|].
split;[lia|].
rewrite(proj2 M);apply(Ygr0 _ _ cap);[lia|lia|exact An|cbn[Yri hd];lia].
Qed.

Import QpH Qabh QOA Q00 Qaq QuM QbtF.
Lemma YggZ {F}(s t:state 64 F)tab keys nodes order pos size stride cap:
YdP s tab keys nodes order pos size stride cap ->memory t=memory s ->memaddrs t=memaddrs s ->
YdP t tab keys nodes order pos size stride cap.
Proof. intros L M D;unfold YdP,Yaj,Yj in *;rewrite M,D;exact L. Qed.
Lemma header_transfer {F}(s t:state 64 F)tab free next cap stride:
Ydj s tab free next cap stride ->memory t=memory s ->memaddrs t=memaddrs s ->Ydj t tab free next cap stride.
Proof. intros H M D;unfold Ydj,Yj in *;rewrite M,D;exact H. Qed.
Lemma YdMw {F}(s t:state 64 F)tab nodes frontier live slots:
YuG s tab nodes frontier live slots ->memory t=memory s ->memaddrs t=memaddrs s ->YuG t tab nodes frontier live slots.
Proof.
intros(H72 & Nd & All & Links)M D;split;[unfold Yaj,Yj in *;rewrite M,D;exact H72|split;[exact Nd|split;[exact All|]]].
exact(YakF s t nodes _ Links(fun i _=>ltac:(rewrite M;reflexivity))).
Qed.
Theorem YeEP {F}(s t:state 64 F)r hp pos next live slots value ret:
let a:=table_arrays_at r in let tab:=Yv r in let cap:=YcT a in
Yan3 s tab(array_keys a)(array_nodes a)(array_order a)pos(Yas r)(table_stride r)cap(Yri slots)next hp ->
mapped s ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
YuG s tab(array_nodes a)next live slots ->YsZ pos next slots ->0<w2n next<=cap ->2<=cap ->
sourceBase<=w2n tab ->aligned 3(array_nodes a) ->8<=table_stride r ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall t':state 64 F,code t'=Yi ->memory t'=memory t ->memaddrs t'=memaddrs t ->
FLOOKUP(globals t')(strlit "heap_ptr")=FLOOKUP(globals t)(strlit "heap_ptr") ->Ya t'(strlit "t")tab ->
(exists idx,ret=ValWord idx /\w2n idx<=cap) /\
exists pos' free' next',Yan3 t' tab(array_keys a)(array_nodes a)(array_order a)pos'(Yas r)(table_stride r)cap free' next' hp.
Proof.
cbv zeta;intros Rd M V Pool Bal Nx C2 Sb An S8 Run t' Ct Mt Dt Gt Tt.
set(cap:=YcT(table_arrays_at r))in *.
pose proof Rd as(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx1 & Gr & PoolR).
pose proof Lay as((NL & NR & OR) & KL & KR & P & W & S0 & S8' & S32 & S40 & S24 & S48).
rewrite YD0 in Hi,OR.
assert(Pc:w2n pos<cap).
{ unfold YsZ in Bal;destruct(w2n pos=?0)eqn:Pz;[apply N.eqb_eq in Pz;lia|apply N.eqb_neq in Pz;lia]. }
assert(D1:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hp':forall(Gs:globals t=globals s),Yo t' hp)by(intros Gs;unfold Yo in *;rewrite Gt,Gs;exact Hp).
destruct slots as[|i rest];cbn[Yri]in Head,Rd,PoolR.
- assert(Ix:w2n next<=cap)by lia.
pose proof(YcUx s _ _ _ _ _ _ _ _ next Lay Ix Sz)as LL.
pose proof(Yi8b s _ next _ _ _ _ _ pos cap value C T V Cap Head LL)as Sep.
pose proof(YhA9 s t _ hp next cap _ ret C T Head Hp Lo ltac:(rewrite YD0;lia)Cap Fit Large Sep Run)as Head'.
unfold YaXi in Head';rewrite(proj2(N.ltb_ge _ _)Ix)in Head'.
assert(Ap0:Yml s(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))pos(Yas r)(table_stride r)cap).
{ unfold Yml,YbqH,YS;change(dimword 64)with 18446744073709551616.
refine(conj _(conj _(conj _(conj W(conj _(conj _(conj S0(conj S8'(conj S32(conj S40(conj S24 S48)))))))))));
try(split;[lia|split;[lia|split;[lia|split;[left;lia|split;[left;lia|left;lia]]]]]);
try(left;lia);lia. }
destruct(Ya43 s t _ next _ _ _ _ _ pos cap value ret M T V Head Ix Pc Ap0 Run)as(_ & _ & Rt & Gs & _ & Ap1).
specialize(Hp' Gs).
pose proof Ap1 as(_ & _ & _ & _ & _ & _ & T0 & T8 & T32 & T40 & T24 & T48).
split;[exists next;split;[exact Rt|exact Ix]|].
exists(pos+n2w 1)%w,(n2w 0),(next+n2w 1)%w.
assert(Lay1:YdP t(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(pos+n2w 1)%w(Yas r)(table_stride r)cap).
{ refine(conj(conj NL(conj NR _))(conj KL(conj KR(conj _(conj W(conj T0(conj T8(conj T32(conj T40(conj T24 T48))))))))));[rewrite YD0;lia|rewrite D1;lia]. }
assert(Dn:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[exact Ct|split;[exact Tt|split;[exact(YggZ t t' _ _ _ _ _ _ _ _ Lay1 Mt Dt)|split;[exact(header_transfer t t' _ _ _ _ _ Head' Mt Dt)|split;[exact Hp'|]]]]].
split;[exact Lo|split;[rewrite YD0;exact Hi|]];do 4(split;[assumption|]).
split;[rewrite Dn;lia|split;[rewrite Dn,D1;intros G;lia|intro Z;exfalso;exact(Z eq_refl)]].
- assert(Ix:w2n next<=cap)by lia.
destruct(YdQD s t r pos next i rest live value ret Sb An Lay Head Pool Ix Pc M T V Run)as(Rt & Gs & Lay1 & Head' & Pool').
specialize(Hp' Gs).
split;[exists i;split;[exact Rt|pose proof Pool as(_ & _ & All0 & _);inversion All0 as[|? ? [Ij0 _]_];lia]|].
exists(pos+n2w 1)%w,(Yri rest),next.
split;[exact Ct|split;[exact Tt|split;[exact(YggZ t t' _ _ _ _ _ _ _ _ Lay1 Mt Dt)|split;[exact(header_transfer t t' _ _ _ _ _ Head' Mt Dt)|split;[exact Hp'|]]]]].
split;[exact Lo|split;[rewrite YD0;exact Hi|]];do 4(split;[assumption|]).
split;[lia|split;[intros G;lia|]].
destruct rest as[|j rest'];cbn[Yri];[intro Z;exfalso;exact(Z eq_refl)|intros _].
exists next,(fun k=>live k \/k=i),rest';split;[exact(YdMw t t' _ _ _ _ _ Pool' Mt Dt)|].
pose proof Pool' as(_ & _ & All & _);inversion All as[|? ? [Ij _]_];subst.
split;[split;[change(dimword 64)with 18446744073709551616;lia|split;[change(dimword 64)with 18446744073709551616;lia|left;lia]]|].
split;[lia|].
rewrite Dt,(proj1(evaluate_invariants _ _ _ _ Run)),(proj2 M);apply(Ygr0 _ _ cap);[lia|lia|exact An|cbn[Yri hd];lia].
Qed.

 
Definition YeB2(q:prog 64):bool:=match q with
| panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "htab_new_leaf") || bool_decide(g=strlit "htab_new_internal") |_=>false end.
Lemma YjMH {F} t(x:state 64 F)p y f args:forallb(fun q=>negb(YeB2 q))(subs t)=true ->lreach t x p y ->
YJ p f args ->halloc f ->False.
Proof.
intros A L H Hf;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K.
destruct p;cbn[YJ]in H;try contradiction;destruct H as[-> _];cbn[YeB2]in K;
destruct Hf as[-> | ->];vm_compute in K;discriminate K.
Qed.
Lemma Ybj0 {F}(s t:state 64 F)g A:ends_path A=true ->evaluate(If g A panLang.Skip,s)=(None,t) ->t=s.
Proof.
intros Ep E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[exfalso;exact(Y5r A Ep s t E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;reflexivity.
Qed.
Lemma Ykic {F}(s t:state 64 F)p r:excludes_site YbuD YbwS p=true ->YoO p=true ->
call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")8)p=true ->code s=Yi ->evaluate(p,s)=(r,t) ->
memory t=memory s /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\memaddrs t=memaddrs s /\code t=code s.
Proof.
intros Ex Cw Gc C Run;destruct rd_checks as(Tab & _).
split;[|split;[|split]].
- apply functional_extensionality_dep;intros a.
assert(Layout:YeI p s a).
{ split;intros e0 value st dst;[intros v0 Reach|intro Reach];
pose proof(YaT YbuD YbwS Tab _ _ _ st C Ex Reach)as Imp;discriminate Imp. }
exact(YgH p s a C Layout(p,s)(reached_root _ _)Cw r t Run).
- exact(YbD(strlit "heap_ptr")_(Ybw(strlit "heap_ptr")8)p Gc s t r C Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- rewrite(evaluate_code_invariant _ _ _ _ Run);reflexivity.
Qed.
Lemma YjMG:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YghG {F}(y:state 64 F)b ls rt:code y=Yi ->
QJ.entry_call y(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]b ls rt ->
b=Yh guestFn_htab_new_leaf /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "value")=FLOOKUP(locals y)(strlit "value") /\
FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,YjMG in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "key"))as[v1|];[|discriminate Args];
destruct(FLOOKUP(locals y)(strlit "value"))as[v2|];[|discriminate Args];cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Example set_checks:forallb(kstrict(strlit "t"))(subs(Yh guestFn_htab_set))=true /\
forallb(kstrict(strlit "value"))(subs(Yh guestFn_htab_set))=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YaFr(a nodes order:word 64)cap:=(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a).
Lemma YdvG {F}(e y:state 64 F)hp r(a:word 64)pos next slots f args b ls rt:
let ar:=table_arrays_at r in
Yan3 e(Yv r)(array_keys ar)(array_nodes ar)(array_order ar)pos(Yas r)(table_stride r)(YcT ar)(Yri slots)next hp ->
w2n a+8<=w2n hp ->YaFr a(array_nodes ar)(array_order ar)(YcT ar) ->
code y=Yi ->memory y=memory e ->memaddrs y=memaddrs e ->FLOOKUP(globals y)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") ->
FLOOKUP(locals y)(strlit "t")=Some(ValWord(Yv r)) ->
In f hfams ->args=Var Local(strlit "t")::List.tl args ->QJ.entry_call y f args b ls rt ->Yfpz(set_locals ls(dec_clock y))a.
Proof.
cbv zeta;intros Rd Ah(An & Ao)Cy My Dy Gy Ty If Ae En.
rewrite Ae in En;pose proof(YbHY y f _ _ b ls rt If Cy En)as Tc;rewrite Ty in Tc.
exists(Yv r),(array_keys(table_arrays_at r)),(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),pos,(Yas r),(table_stride r),
(YcT(table_arrays_at r)),(Yri slots),next,hp.
split;[|exact(conj Ah(conj An Ao))].
exact(YdHL e(set_locals ls(dec_clock y))_ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cy(eq_sym(proj1 Rd)))My Dy Gy Tc).
Qed.
Lemma YhAw p f args:YJ p f args ->halloc f ->YeB2 p=true.
Proof. intros H Hf;destruct p;cbn[YJ]in H;try contradiction;destruct H as[-> _];destruct Hf as[-> | ->];vm_compute;reflexivity. Qed.
Ltac noalloc L Hc Hf:=exfalso;refine(YjMH _ _ _ _ _ _ _ L Hc Hf);vm_compute;reflexivity.
Ltac atom_bad Ep Hc Hf:=exfalso;pose proof(YhAw _ _ _ Hc Hf)as Mk;rewrite Ep in Mk;vm_compute in Mk;discriminate Mk.
Theorem Yk8a {F}(e x:state 64 F)hp r(a:word 64)p f args b ls rt:
YKf e hp r ->sok(params(strlit "htab_set"))e ->w2n a+8<=w2n hp ->
YaFr a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r)) ->
lreach(Yh guestFn_htab_set)e p x ->YJ p f args ->halloc f ->QJ.entry_call x f args b ls rt ->
Yfpz(set_locals ls(dec_clock x))a.
Proof.
intros Sr So Ah Ap L Hc Hf En.
pose proof Sr as(M & T & _ & _ & _).
destruct(YdWx e hp r Sr)as(pos & next & live & slots & Rd & Pool & Bal & Nx & C2 & Sb & Al & S8).
destruct set_checks as(Kt & Kv).
pose proof(Yb3l _ _ _ _ _ Kt L)as Tx;unfold Ya in T;rewrite T in Tx.
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv & Lv & Sv);destruct(YcBi _ Sv)as(value & ->).
pose proof(Yb3l _ _ _ _ _ Kv L)as Vx;rewrite Lv in Vx.
assert(If:In f hfams)by(destruct Hf as[-> | ->];cbn;tauto).
assert(Ae:args=Var Local(strlit "t")::List.tl args).
{ pose proof(proj1(forallb_forall _ _)hcalls_checks(strlit "htab_set")ltac:(cbn;tauto))as Hk;cbv beta in Hk.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some(params(strlit "htab_set"),(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
rewrite Fs in Hk;pose proof(proj1(forallb_forall _ _)Hk _(lreach_sub _ _ _ _ L))as Q.
destruct p;cbn[YJ]in Hc;try contradiction;destruct Hc as[-> ->];cbn[YexC]in Q;rewrite YcTO in Q by exact If;cbn in Q;
(destruct args as[|a0 rest];[discriminate Q|];destruct a0;try discriminate Q;
lazymatch goal with vk:varkind |- _=>destruct vk;try discriminate Q end;apply bool_decide_spec in Q;subst;reflexivity). }
assert(Ce:code e=Yi)by exact(proj1 M).
cbn[Yh guestFn_htab_set body]in L.
apply Yl1 in L;destruct L as[[E0 _]|(v1 & _ & _ & L)];[atom_bad E0 Hc Hf|].
apply Yl1 in L;destruct L as[[E0 _]|(v2 & _ & _ & L)];[atom_bad E0 Hc Hf|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply Yhi in L;destruct L as[[Ep _]|(bd1 & ls1 & rt1 & val1 & z1 & En1 & Run1 & _ & _ & L)];[atom_bad Ep Hc Hf|].
destruct(YbOI e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1 & G1 & D1 & C1).
apply Yl1 in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[atom_bad E0 Hc Hf|].
set(x2:=set_var(strlit "keys")v3(set_var(strlit "leaf")val1(set_locals(locals e2)z1)))in L.
assert(Mx2:memory x2=memory e /\memaddrs x2=memaddrs e /\FLOOKUP(globals x2)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") /\code x2=Yi).
{ unfold x2;cbn[set_var set_locals memory memaddrs globals code];split;[exact M1|split;[exact D1|split;[exact G1|rewrite C1;exact Ce]]]. }
apply Yew in L;destruct L as[[Ep _]|[L|(x3 & E3 & L)]];[atom_bad Ep Hc Hf| |].
{ apply YFo in L;destruct L as[[Ep _]|(g & _ & L)];[atom_bad Ep Hc Hf|].
destruct(negb _);[|noalloc L Hc Hf].
apply Yhi in L;destruct L as[[Ep ->]|(bdx & lsx & rtx & vx & zx & _ & _ & _ & _ & L)];[|noalloc L Hc Hf].
destruct Mx2 as(Mm & Md & Mg & Mc).
exact(YdvG e x2 hp r a pos next slots f args b ls rt Rd Ah Ap Mc Mm Md Mg Tx If Ae En). }
assert(X3:x3=x2)by(refine(Ybj0 _ _ _ _ _ E3);vm_compute;reflexivity);subst x3.
apply Yhi in L;destruct L as[[Ep _]|(bd4 & ls4 & rt4 & val4 & z4 & En4 & Run4 & _ & _ & L)];[atom_bad Ep Hc Hf|].
destruct Mx2 as(Mm & Md & Mg & Mc).
destruct(YbOI x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Mc En4 Run4)as(M4 & G4 & D4 & C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
apply Yew in L;destruct L as[[Ep _]|[L|(x5 & E5 & L)]];[atom_bad Ep Hc Hf|noalloc L Hc Hf|].
assert(X5:x5=x4)by(refine(Ybj0 _ _ _ _ _ E5);vm_compute;reflexivity);subst x5.
apply Yhi in L;destruct L as[[Ep _]|(bd6 & ls6 & rt6 & val6 & z6 & En6 & Run6 & _ & _ & L)];[atom_bad Ep Hc Hf|].
assert(C4':code x4=Yi)by(unfold x4;cbn[set_var set_locals code];rewrite C4;exact Mc).
destruct(YbOI x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4' En6 Run6)as(M6 & G6 & D6 & C6).
apply Yl1 in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[atom_bad E0 Hc Hf|].
apply Yl1 in L;destruct L as[[E0 _]|(v8 & _ & _ & L)];[atom_bad E0 Hc Hf|].
apply Yl1 in L;destruct L as[[E0 _]|(v9 & _ & _ & L)];[atom_bad E0 Hc Hf|].
apply Yew in L;destruct L as[[Ep _]|[L|(x10 & E10 & L)]];[atom_bad Ep Hc Hf|noalloc L Hc Hf|].
lazymatch type of E10 with evaluate(?w,?st)=_=>
assert(C9:code st=Yi)by(cbn[set_var set_locals code];rewrite C6;exact C4');
destruct(Ykic st x10 w None ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C9 E10)as(M10 & G10 & D10 & C10)end.
cbn[set_var set_locals memory memaddrs globals code]in M10,G10,D10,C10.
assert(Cx:code x10=Yi)by(rewrite C10,C6;exact C4').
assert(Mx:memory x10=memory e)by(rewrite M10,M6;change(memory x4)with(memory z4);rewrite M4;exact Mm).
assert(Dx:memaddrs x10=memaddrs e)by(rewrite D10,D6;change(memaddrs x4)with(memaddrs z4);rewrite D4;exact Md).
assert(Gx:FLOOKUP(globals x10)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"))by(rewrite G10,G6;change(globals x4)with(globals z4);rewrite G4;exact Mg).
apply Yhi in L;destruct L as[[Ep ->]|(bdl & lsl & rtl & vall & zl & Enl & Runl & _ & _ & L)].
{ exact(YdvG e x10 hp r a pos next slots f args b ls rt Rd Ah Ap Cx Mx Dx Gx Tx If Ae En). }
apply Yhi in L;destruct L as[[Ep ->]|(bdn & lsn & rtn & valn & zn & _ & _ & _ & _ & L)];[|noalloc L Hc Hf].
rewrite Ep in Hc;cbn[YJ]in Hc;destruct Hc as[<- <-].
rewrite Ysw in Tx,Vx by discriminate;change(FLOOKUP(locals x10)(strlit "t")=Some(ValWord(Yv r)))in Tx;
change(FLOOKUP(locals x10)(strlit "value")=Some(Val value))in Vx.
destruct(YghG x10 bdl lsl rtl Cx Enl)as(-> & Vl & Tl).
set(cl:=set_locals lsl(dec_clock x10))in *.
assert(Tcl:Ya cl(strlit "t")(Yv r))by(unfold Ya;rewrite Tl;exact Tx).
pose proof(YdHL e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cx(eq_sym Ce))Mx Dx Gx Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cx|change(memaddrs x10=ordinaryDomain);rewrite Dx;exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vx).
pose proof(YdMw e cl _ _ _ _ _ Pool Mx Dx)as Poolcl.
set(c3:=set_locals ls(dec_clock(set_var(strlit "nl")vall(set_locals(locals x10)zl)))).
assert(Cz:code zl=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cx).
assert(Cc3:code c3=Yi)by exact Cz.
assert(Tc3:Ya c3(strlit "t")(Yv r)).
{ unfold Ya,c3;rewrite(YbHY(set_var(strlit "nl")vall(set_locals(locals x10)zl))(strlit "htab_new_internal")_ _ b ls rt ltac:(cbn;tauto)Cz En).
rewrite Ysw by discriminate;exact Tx. }
destruct(YeEP cl zl r hp pos next live slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sb Al S8 Runl c3 Cc3 eq_refl eq_refl eq_refl Tc3)as(_ & pos' & free' & next' & Rd3).
exists(Yv r),(array_keys(table_arrays_at r)),(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),pos',(Yas r),(table_stride r),
(YcT(table_arrays_at r)),free',next',hp.
exact(conj Rd3(conj Ah Ap)).
Qed.

 




Local Transparent Yi.


Local Opaque Yi.
Definition Yf8x {F}(en:state 64 F)(a:word 64):=forall p s args b ls rt,reached Ybe en p s ->YJ p(strlit "htab_set")args ->
QJ.entry_call s(strlit "htab_set")args b ls rt ->
exists hp r,YKf(set_locals ls(dec_clock s))hp r /\w2n a+8<=w2n hp /\
YaFr a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r)).
End QlZ.

Module QxD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU.
Import Qr5 Qh7 QmX Qj0 QkK.
Import Qc9 QnO Qra Qk9 QlN Qds QkN Qfi.
Import QlZ.
Import QOt QaIe Qja Qki QawE QMS QiL Qea Qd0 QaI QY QU Qe0 QaG Qa4 QHy QcD Qad Qcw Qro Qd9 Qi8 QjK Qtd QJK Qa3 QdP Qar QAb Qso.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

Lemma ld1 {F}(s:state 64 F)ex v:eval s(panLang.Load One ex)=Some v ->exists ad,eval s ex=Some(ValWord ad) /\v=Val(memory s ad).
Proof.
intros E;cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate].
destruct(eval s ex)as[vv|]eqn:Ex;[|discriminate];destruct vv as[wl| |];try discriminate;destruct wl as[w].
unfold mem_load,mem_load_f in E;destruct(classical_dec _);[injection E as <-;exists w;split;reflexivity|discriminate].
Qed.
Ltac lk:=repeat first[rewrite Yni|rewrite Ysw by discriminate];cbn[set_locals locals].
Ltac nostore L:=apply YLq in L;[discriminate L|intros ? ? Hc;inversion Hc].
Lemma tab_ld {F}(s:state 64 F)tab c v:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->
eval s(panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c]))=Some v ->v=Val(memory s(tab+c)%w).
Proof.
intros Lt E;destruct(ld1 s _ v E)as(ad & A & ->);cbn[eval extra.OPT_MMAP]in A;rewrite Lt in A;cbn in A;injection A as <-.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Yb4j {F}(s:state 64 F)nk ik nodes i c dst:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord dst) ->
dst=YbJ nodes i c.
Proof.
intros Hn Hi E;cbn[eval extra.OPT_MMAP]in E;rewrite Hn,Hi in E;cbn in E;injection E as <-.
unfold YbJ;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YcY0 {F}(s:state 64 F)nk ik nodes i c v:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(panLang.Load One(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c]))=Some v ->
v=ValWord(match memory s(YbJ nodes i c)with Word w=>w end).
Proof.
intros Hn Hi E;destruct(ld1 s _ v E)as(ad & A & ->);rewrite(Yb4j s nk ik nodes i c ad Hn Hi A).
generalize(memory s(YbJ nodes i c));intros[w'];reflexivity.
Qed.
Lemma YguQ {F}(s:state 64 F)ok pk order j dst:FLOOKUP(locals s)ok=Some(ValWord order) ->FLOOKUP(locals s)pk=Some(ValWord j) ->
eval s(Op asm.Add[Var Local ok;Panop Mul[Var Local pk;panLang.Const(n2w 8)]])=Some(ValWord dst) ->dst=Ye8 order j.
Proof.
intros Ho Hp E;cbn[eval extra.OPT_MMAP]in E;rewrite Ho,Hp in E;cbn in E;injection E as <-.
unfold Ye8;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YiNU:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfZn {F}(y:state 64 F)k b ls rt:code y=Yi ->
QJ.entry_call y(strlit "htab_find_leaf")[Var Local(strlit "t");Var Local k]b ls rt ->
b=Yh guestFn_htab_find_leaf /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,YiNU in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)k)as[v1|];[|discriminate Args];
cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Lemma guard0 {F}(s t:state 64 F)k c:
evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const c))panLang.Skip,s)=(None,t) ->
t=s /\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E;split;[exact(Ybj0 s t _(panLang.Return(panLang.Const c))eq_refl E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma Ya96 {F}(s u:state 64 F)de dv:evaluate(panLang.Store de dv,s)=(None,u) ->locals u=locals s /\code u=code s /\memaddrs u=memaddrs s.
Proof. intros E;destruct(Y6N _ _ _ _ E)as(L & _ & Cq & _);split;[exact L|split;[exact Cq|exact(proj1(evaluate_invariants _ _ _ _ E))]]. Qed.
Lemma YhdG {F}(s u:state 64 F)de dv(y:word 64):evaluate(panLang.Store de dv,s)=(None,u) ->
(exists dst,eval s de=Some(ValWord dst) /\y<>dst) ->(exists x,eval s dv=Some(ValWord x)) ->memory u y=memory s y.
Proof.
intros E(dst & De & Ne)(x & Dv);destruct(Y6N _ _ _ _ E)as(_ & _ & _ & Mx).
apply Mx;intros dst0 v0 D0 V0;rewrite De in D0;injection D0 as <-;rewrite Dv in V0;injection V0 as <-;exact(conj Ne I).
Qed.
Lemma Ylqa {F}(s:state 64 F)ex c v:eval s(Op asm.Sub[ex;panLang.Const c])=Some v ->exists w,eval s ex=Some(ValWord w) /\v=ValWord(w-c)%w.
Proof.
intros E;cbn[eval extra.OPT_MMAP]in E;destruct(eval s ex)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as <-;exists w;split;reflexivity.
Qed.
Lemma kl {F}(s t:state 64 F)k p:evaluate(p,s)=(None,t) ->keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof. intros E K;exact(YeV k(p,s)K None t E(or_introl eq_refl)). Qed.
Ltac hdr_bad L Hd:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & _ & _);vm_compute in Hd;discriminate Hd.
Definition Yf8C(nodes order:word 64)cap(dst:word 64):=
(exists i off,w2n i<=cap /\off<32 /\dst=YbJ nodes i(n2w off)) \/(exists j,w2n j<=cap /\dst=Ye8 order j).
Lemma Yfrn tab nodes order cap(a dst:word 64):YlR tab nodes order cap ->YaFr a nodes order cap ->
Yf8C nodes order cap dst ->a<>dst.
Proof.
intros(Lo & NR & OR)(An & Ao)[(i & off & I & O & ->)|(j & J & ->)]Q.
- assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply(f_equal w2n)in Q;rewrite(YqO nodes i(n2w off)cap Fit I ltac:(lia)),Of in Q;lia.
- apply(f_equal w2n)in Q;rewrite(YMs order j cap OR J)in Q;lia.
Qed.
Lemma YiNC {F}(s t:state 64 F)nodes leaf cap:
(forall j off,w2n j<=cap ->off<32 ->YjY t nodes j off=YjY s nodes j off) ->w2n leaf<=cap ->
Yao8 s nodes leaf cap ->Yao8 t nodes leaf cap.
Proof.
intros Same Lc;unfold Yao8;cbv zeta;intros(Pc & Gc & Sc).
rewrite(Same leaf 0 Lc ltac:(lia));rewrite(Same _ 0 Pc ltac:(lia)),(Same _ 8 Pc ltac:(lia)),(Same _ 16 Pc ltac:(lia)).
exact(conj Pc(conj Gc Sc)).
Qed.
Lemma YiNB {F}(s t:state 64 F)nodes leaf cap:memory t=memory s ->Yao8 s nodes leaf cap ->Yao8 t nodes leaf cap.
Proof. intros M;unfold Yao8,YjY;rewrite M;exact id. Qed.
Lemma YexE tab ns ord cap o j off:YlR tab ns ord cap ->o<88 ->w2n j<=cap ->off<32 ->(tab+n2w o)%w<>YbJ ns j(n2w off).
Proof.
intros(Lo & NR & OR)Ho J Of Q.
assert(Fit:w2n ns+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt ord);lia).
assert(Ow:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply(f_equal w2n)in Q;rewrite Yq in Q by(pose proof(w2n_lt ns);lia).
rewrite(YqO ns j(n2w off)cap Fit J ltac:(lia)),Ow in Q;lia.
Qed.
Lemma Yi1m tab ns ord cap o j:YlR tab ns ord cap ->o<88 ->w2n j<=cap ->(tab+n2w o)%w<>Ye8 ord j.
Proof.
intros(Lo & NR & OR)Ho J Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(pose proof(w2n_lt ns);lia).
rewrite(YMs ord j cap OR J)in Q;lia.
Qed.
Lemma cmp0 {F}(s:state 64 F)e1 e2 a w:eval s(Cmp asm.Equal e1 e2)=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=false ->
eval s e1=Some(ValWord a) ->exists b,eval s e2=Some(ValWord b) /\a<>b.
Proof.
intros E N A;cbn[eval]in E;rewrite A in E;destruct(eval s e2)as[[[b]| |]|];cbn in E;try discriminate E.
exists b;split;[reflexivity|];injection E as <-;intro Q;subst b.
rewrite(bd_true(a=a))in N by reflexivity;vm_compute in N;discriminate N.
Qed.
Lemma sib_if {F}(s t:state 64 F)ex a b:
evaluate(If(Cmp asm.Equal(Var Local(strlit "s"))(Var Local(strlit "leaf")))(Assign Local(strlit "s")ex)panLang.Skip,s)=(None,t) ->
FLOOKUP(locals s)(strlit "s")=Some(ValWord a) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord b) ->
memory t=memory s /\(forall k,k<>strlit "s" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
(FLOOKUP(locals t)(strlit "s")=Some(ValWord a) \/(a=b /\exists v,eval s ex=Some v /\FLOOKUP(locals t)(strlit "s")=Some v)).
Proof.
intros E A B;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite A,B in E;cbn in E.
destruct(bool_decide(a=b))eqn:Q;cbn in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|]eqn:V;[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as <-.
split;[reflexivity|split;[intros k Nk;apply Ysw;intro Q';apply Nk;symmetry;exact Q'|]].
right;split;[apply bool_decide_spec in Q;exact Q|exists v;split;[reflexivity|apply Yni]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|split;[reflexivity|left;exact A]].
Qed.
Definition YbFn {F}(e:state 64 F)r:=code e=Yi /\Ya e(strlit "t")(Yv r) /\exists hp,Ybb e hp r.
Theorem Yiod {F}(e x:state 64 F)r de dv dst:
YbFn e r ->lreach(Yh guestFn_htab_del)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->
let ar:=table_arrays_at r in YlR(Yv r)(array_nodes ar)(array_order ar)(YcT ar) /\
Yf8C(array_nodes ar)(array_order ar)(YcT ar)dst.
Proof.
intros(C & T & hp & _ & _ & _ & Ct)L Hd D;cbv zeta.
unfold Ya in T.
set(tab:=Yv r)in *;set(ar:=table_arrays_at r)in *.
unfold YWK in Ct;cbv zeta in Ct.
destruct Ct as(_ & _ & _ & _ & _ & cur & next & live & slots & _ & _ & _ & _ & _ & _ & Cases).
set(ns:=array_nodes ar)in *;set(ord:=array_order ar)in *;set(cap:=YcT ar)in *.
cbn[Yh guestFn_htab_del body]in L.
apply Yl1 in L;destruct L as[[E0 _]|(v1 & _ & _ & L)];[discriminate E0|].
apply Yl1 in L;destruct L as[[E0 _]|(v2 & _ & _ & L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply Yhi in L;destruct L as[[E0 _]|(bd1 & ls1 & rt1 & val1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(YbOI e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C En1 Run1)as(M1 & _ & D1 & C1).
destruct(YfZn e2 _ _ _ _ C En1)as(-> & Tl).
set(c1:=set_locals ls1(dec_clock e2))in *.
assert(Tc1:Ya c1(strlit "t")tab)by(unfold Ya;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb _);nostore L. }
destruct(guard0 _ _ _ _ E2)as(-> & NZ).
destruct Cases as[(_ & Rk & _)|(Pos & root & tag & RI)].
{ pose proof(Yeqt c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR & _ & _);destruct IR as(Ar & Cc & S0 & S24 & S40 & S48 & S56 & Tree & Index).
pose proof Tree as(O & Vr & B & Lf).
destruct(Yakb c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i & -> & Li & Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Lt1:FLOOKUP(locals x1)(strlit "t")=Some(ValWord tab))by(unfold x1,e2;lk;exact T).
assert(Li1:FLOOKUP(locals x1)(strlit "leaf")=Some(ValWord i))by(unfold x1;lk;reflexivity).
apply Yl1 in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[discriminate E0|].
set(x3:=set_var(strlit "keys")v3 x1)in L.
apply Yhi in L;destruct L as[[E0 _]|(bd4 & ls4 & rt4 & val4 & z4 & En4 & Run4 & _ & _ & L)];[discriminate E0|].
assert(C3:code x3=Yi)by exact(eq_trans C1 C).
destruct(YbOI x3(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C3 En4 Run4)as(M4 & _ & D4 & C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x3)z4))in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb _);nostore L. }
destruct(guard0 _ _ _ _ E5)as(-> & _).
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Cx4:code x4=Yi)by exact(eq_trans C4 C3).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4,x3;lk;exact Lt1).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4,x3;lk;exact Li1).
apply Yl1 in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[discriminate E0|].
pose proof(tab_ld x4 tab _ v6 Lt4 Ev6)as V6;rewrite Mx4 in V6;unfold Yaj,Yj in S40;rewrite(proj2 S40)in V6;subst v6.
set(x6:=set_var(strlit "nodes")(ValWord ns)x4)in L.
assert(Ln6:FLOOKUP(locals x6)(strlit "nodes")=Some(ValWord ns))by(unfold x6;lk;reflexivity).
assert(Li6:FLOOKUP(locals x6)(strlit "leaf")=Some(ValWord i))by(unfold x6;lk;exact Li4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply Yl1 in L;destruct L as[[E0 _]|(v7 & Ev7 & _ & L)];[discriminate E0|].
pose proof(YcY0 x6 _ _ ns i _ v7 Ln6 Li6 Ev7)as V7;change(memory x6)with(memory x4)in V7;rewrite Mx4 in V7;
change(match memory e(YbJ ns i(n2w 16))with Word w=>w end)with(YjY e ns i 16)in V7;subst v7.
set(pw0:=YjY e ns i 16)in *.
assert(Pb:w2n pw0<=cap)by exact(proj1(Lf i Li Tg)).
set(x7:=set_var(strlit "pos")(ValWord pw0)x6)in L.
apply Yl1 in L;destruct L as[[E0 _]|(v8 & Ev8 & _ & L)];[discriminate E0|].
assert(V8:v8=ValWord(cur-n2w 1)%w).
{ destruct(Ylqa _ _ _ _ Ev8)as(w24 & E24 & ->).
assert(Lt7:FLOOKUP(locals x7)(strlit "t")=Some(ValWord tab))by(unfold x7;lk;exact Lt6).
pose proof(tab_ld x7 tab _ _ Lt7 E24)as V24;change(memory x7)with(memory x4)in V24;rewrite Mx4 in V24.
unfold Yaj,Yj in S24;rewrite(proj2 S24)in V24;injection V24 as ->;reflexivity. }
subst v8.
set(last:=(cur-n2w 1)%w)in *.
set(xc:=set_var(strlit "count")(ValWord last)x7)in L.
assert(Mxc:memory xc=memory e)by exact Mx4.
assert(Dxc:memaddrs xc=memaddrs e)by exact Dx4.
assert(Ltc:FLOOKUP(locals xc)(strlit "t")=Some(ValWord tab))by(unfold xc,x7;lk;exact Lt6).
assert(Lnc:FLOOKUP(locals xc)(strlit "nodes")=Some(ValWord ns))by(unfold xc,x7;lk;exact Ln6).
assert(Lic:FLOOKUP(locals xc)(strlit "leaf")=Some(ValWord i))by(unfold xc,x7;lk;exact Li6).
assert(Lpc:FLOOKUP(locals xc)(strlit "pos")=Some(ValWord pw0))by(unfold xc,x7;lk;reflexivity).
assert(Lcc:FLOOKUP(locals xc)(strlit "count")=Some(ValWord last))by(unfold xc;lk;reflexivity).
assert(Lw:w2n last<w2n cur).
{ unfold last;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cur);lia);change(w2n cur-1<w2n cur);lia. }
destruct(Index last Lw)as(mv & Mv & Lmv).
assert(Mb:w2n mv<=cap)by exact(B mv Lmv).
assert(Ib:w2n i<=cap)by exact(B i Li).
apply Yew in L;destruct L as[[E0 _]|[L|(x3s & E3 & L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb _);[|nostore L].
apply Yl1 in L;destruct L as[[E0 _]|(v9 & Ev9 & _ & L)];[discriminate E0|].
pose proof(tab_ld xc tab _ v9 Ltc Ev9)as V9;rewrite Mxc in V9;unfold Yaj,Yj in S48;rewrite(proj2 S48)in V9;subst v9.
set(x9:=set_var(strlit "order")(ValWord ord)xc)in L.
apply Yl1 in L;destruct L as[[E0 _]|(v10 & Ev10 & _ & L)];[discriminate E0|].
destruct(ld1 x9 _ v10 Ev10)as(ad & A10 & ->).
assert(Lo9:FLOOKUP(locals x9)(strlit "order")=Some(ValWord ord))by(unfold x9;lk;reflexivity).
assert(Lc9:FLOOKUP(locals x9)(strlit "count")=Some(ValWord last))by(unfold x9;lk;exact Lcc).
rewrite(YguQ x9 _ _ ord last ad Lo9 Lc9 A10)in L.
change(memory x9)with(memory xc)in L;rewrite Mxc,Mv in L.
set(x10:=set_var(strlit "moved")(Val(Word mv))x9)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x11 & E11 & L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
assert(Lo10:FLOOKUP(locals x10)(strlit "order")=Some(ValWord ord))by(unfold x10;lk;exact Lo9).
assert(Lp10:FLOOKUP(locals x10)(strlit "pos")=Some(ValWord pw0))by(unfold x10,x9;lk;exact Lpc).
rewrite(YguQ x10 _ _ ord pw0 dst Lo10 Lp10 D);split;[exact Ar|right;exists pw0;split;[exact Pb|reflexivity]].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
destruct(Ya96 _ _ _ _ E11)as(Lx & _ & _).
assert(Ln11:FLOOKUP(locals x11)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx;unfold x10,x9;lk;exact Lnc).
assert(Lm11:FLOOKUP(locals x11)(strlit "moved")=Some(ValWord mv))by(rewrite Lx;unfold x10;lk;reflexivity).
rewrite(Yb4j x11 _ _ ns mv _ dst Ln11 Lm11 D);split;[exact Ar|left;exists mv,16;split;[exact Mb|split;[lia|reflexivity]]]. }
assert(Kn3:FLOOKUP(locals x3s)(strlit "nodes")=Some(ValWord ns))by(rewrite(kl _ _(strlit "nodes")_ E3 ltac:(vm_compute;reflexivity));exact Lnc).
assert(Ki3:FLOOKUP(locals x3s)(strlit "leaf")=Some(ValWord i))by(rewrite(kl _ _(strlit "leaf")_ E3 ltac:(vm_compute;reflexivity));exact Lic).
assert(Kt3:FLOOKUP(locals x3s)(strlit "t")=Some(ValWord tab))by(rewrite(kl _ _(strlit "t")_ E3 ltac:(vm_compute;reflexivity));exact Ltc).
apply Yew in L;destruct L as[[E0 _]|[L|(x4s & E4 & L)]];[discriminate E0|hdr_bad L Hd|].
destruct(Ya96 _ _ _ _ E4)as(Lx4 & Cx4s & Dx4s).
apply Yew in L;destruct L as[[E0 _]|[L|(x5s & E5s & L)]];[discriminate E0| |].
2:{ apply Yew in L;destruct L as[[E0 _]|[L|(x6s & E6s & L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
assert(Ln5:FLOOKUP(locals x5s)(strlit "nodes")=Some(ValWord ns))by(rewrite(kl _ _(strlit "nodes")_ E5s ltac:(vm_compute;reflexivity)),Lx4;exact Kn3).
assert(Li5:FLOOKUP(locals x5s)(strlit "leaf")=Some(ValWord i))by(rewrite(kl _ _(strlit "leaf")_ E5s ltac:(vm_compute;reflexivity)),Lx4;exact Ki3).
rewrite(Yb4j x5s _ _ ns i _ dst Ln5 Li5 D);split;[exact Ar|left;exists i,0;split;[exact Ib|split;[lia|reflexivity]]].
- apply Yew in L;destruct L as[[E0 _]|[L|(x7s & E7s & L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
apply YFo in L;destruct L as[[E0 _]|(w & G & L)];[discriminate E0|];destruct(negb _)eqn:Nb;[hdr_bad L Hd|].
assert(Li4s:FLOOKUP(locals x4s)(strlit "leaf")=Some(ValWord i))by(rewrite Lx4;exact Ki3).
assert(Ln4s:FLOOKUP(locals x4s)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx4;exact Kn3).
assert(Lt4s:FLOOKUP(locals x4s)(strlit "t")=Some(ValWord tab))by(rewrite Lx4;exact Kt3).
assert(Lk3:FLOOKUP(locals x3s)(strlit "count")=Some(ValWord last))by(rewrite(kl _ _(strlit "count")_ E3 ltac:(vm_compute;reflexivity));exact Lcc).
assert(S48c:Yaj xc tab 48 ord)by(unfold Yaj,Yj;rewrite Dxc,Mxc;exact S48).
assert(Lastc:memory xc(Ye8 ord last)=Word mv)by(rewrite Mxc;exact Mv).
assert(E3c:evaluate(Y0U,xc)=(None,x3s))by exact E3.
pose proof(Ye7W xc x3s tab ns ord pw0 last mv Ltc Lnc Lpc Lcc S48c Lastc E3c)as Changed.
pose proof Ar as(ArL & ArN & ArO).
assert(Tfit:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ns);lia).
assert(Store4:forall y,y<>(tab+n2w 24)%w ->memory x4s y=memory x3s y).
{ intros y Ny;apply(YhdG x3s x4s _ _ y E4).
- exists(tab+n2w 24)%w;split;[cbn[eval extra.OPT_MMAP];rewrite Kt3;cbn;rewrite(proj1 WORD_ADD_0);reflexivity|exact Ny].
- exists last;cbn[eval];exact Lk3. }
assert(R56:memory x4s(tab+n2w 56)%w=Word root).
{ rewrite Store4 by(apply off_ne;[lia|lia|lia|exact Tfit]).
rewrite(proj1(Changed _))by(first[exact(Yi1m tab ns ord cap 56 pw0 Ar ltac:(lia)Pb)|exact(YexE tab ns ord cap 56 mv 16 Ar ltac:(lia)Mb ltac:(lia))]).
rewrite Mxc;exact(proj2 S56). }
destruct(cmp0 x4s _ _ i w G Nb ltac:(cbn[eval];exact Li4s))as(b & Eb & Nib).
pose proof(tab_ld x4s tab _ _ Lt4s Eb)as Vb;rewrite R56 in Vb;injection Vb as ->.
pose proof(Yc6Z e ns root _ cap live tag i Tree Li Tg Nib)as Fe.
pose proof(YiNB e xc ns i cap Mxc Fe)as Fc.
pose proof(YfFY xc x3s tab ns ord pw0 last mv i cap Ar Pb Mb Ib Ltc Lnc Lpc Lcc S48c Lastc Fc E3c)as F3.
assert(Same4:forall j off,w2n j<=cap ->off<32 ->YjY x4s ns j off=YjY x3s ns j off).
{ intros j off J Of;unfold YjY;rewrite Store4;[reflexivity|].
intro Q;exact(YexE tab ns ord cap 24 j off Ar ltac:(lia)J Of(eq_sym Q)). }
pose proof(YiNC x3s x4s ns i cap Same4 Ib F3)as F4.
unfold Yao8 in F4;cbv zeta in F4.
set(pw:=YjY x4s ns i 0)in F4;set(gw:=YjY x4s ns pw 0)in F4;set(sw:=YjY x4s ns pw 8)in F4.
destruct F4 as(Pc & Gc & Sc).
apply Yl1 in L;destruct L as[[E0 _]|(vp & Evp & _ & L)];[discriminate E0|].
rewrite(YcY0 x4s _ _ ns i _ vp Ln4s Li4s Evp)in L.
change(match memory x4s(YbJ ns i(n2w 0))with Word w=>w end)with pw in L.
set(xp:=set_var(strlit "p")(ValWord pw)x4s)in L.
assert(Lnp:FLOOKUP(locals xp)(strlit "nodes")=Some(ValWord ns))by(unfold xp;lk;exact Ln4s).
assert(Lpp:FLOOKUP(locals xp)(strlit "p")=Some(ValWord pw))by(unfold xp;lk;reflexivity).
apply Yl1 in L;destruct L as[[E0 _]|(vg & Evg & _ & L)];[discriminate E0|].
rewrite(YcY0 xp _ _ ns pw _ vg Lnp Lpp Evg)in L.
change(match memory xp(YbJ ns pw(n2w 0))with Word w=>w end)with gw in L.
set(xg:=set_var(strlit "g")(ValWord gw)xp)in L.
apply Yl1 in L;destruct L as[[E0 _]|(vs & Evs & _ & L)];[discriminate E0|].
assert(Lng:FLOOKUP(locals xg)(strlit "nodes")=Some(ValWord ns))by(unfold xg;lk;exact Lnp).
assert(Lpg:FLOOKUP(locals xg)(strlit "p")=Some(ValWord pw))by(unfold xg;lk;exact Lpp).
rewrite(YcY0 xg _ _ ns pw _ vs Lng Lpg Evs)in L.
change(match memory xg(YbJ ns pw(n2w 8))with Word w=>w end)with sw in L.
set(xs:=set_var(strlit "s")(ValWord sw)xg)in L.
assert(Lns:FLOOKUP(locals xs)(strlit "nodes")=Some(ValWord ns))by(unfold xs;lk;exact Lng).
assert(Lps:FLOOKUP(locals xs)(strlit "p")=Some(ValWord pw))by(unfold xs;lk;exact Lpg).
assert(Lgs:FLOOKUP(locals xs)(strlit "g")=Some(ValWord gw))by(unfold xs,xg;lk;reflexivity).
assert(Lss:FLOOKUP(locals xs)(strlit "s")=Some(ValWord sw))by(unfold xs;lk;reflexivity).
assert(Lis:FLOOKUP(locals xs)(strlit "leaf")=Some(ValWord i))by(unfold xs,xg,xp;lk;exact Li4s).
apply Yew in L;destruct L as[[E0 _]|[L|(xs1 & Es1 & L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w1 & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w1=n2w 0)));nostore L. }
destruct(sib_if xs xs1 _ sw i Es1 Lss Lis)as(Ms1 & Ks1 & Sv).
assert(Sb:exists s',FLOOKUP(locals xs1)(strlit "s")=Some(ValWord s') /\w2n s'<=cap).
{ destruct Sv as[Sv|(Q & v & Ev & Sv)].
- exists sw;split;[exact Sv|];destruct(classical_dec(sw=i))as[->|Ne];[exact Ib|].
destruct(bool_decide(sw=i))eqn:Q in Sc;[apply bool_decide_spec in Q;contradiction|exact Sc].
- rewrite(YcY0 xs _ _ ns pw _ v Lns Lps Ev)in Sv.
change(match memory xs(YbJ ns pw(n2w 16))with Word w=>w end)with(YjY x4s ns pw 16)in Sv.
exists(YjY x4s ns pw 16);split;[exact Sv|];rewrite(bd_true(sw=i))in Sc by exact Q;exact Sc. }
destruct Sb as(s' & Ls' & Sb').
assert(Ln1:FLOOKUP(locals xs1)(strlit "nodes")=Some(ValWord ns))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lns).
assert(Lp1:FLOOKUP(locals xs1)(strlit "p")=Some(ValWord pw))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lps).
assert(Lg1:FLOOKUP(locals xs1)(strlit "g")=Some(ValWord gw))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lgs).
apply Yew in L;destruct L as[[E0 _]|[L|(xs2 & Es2 & L)]];[discriminate E0| |].
{ destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
rewrite(Yb4j xs1 _ _ ns s' _ dst Ln1 Ls' D);split;[exact Ar|left;exists s',0;split;[exact Sb'|split;[lia|reflexivity]]]. }
destruct(Ya96 _ _ _ _ Es2)as(Lx2 & _ & _).
apply Yew in L;destruct L as[[E0 _]|[L|(xs3 & Es3 & L)]];[discriminate E0| |].
{ apply YFo in L;destruct L as[[E0 _]|(w1 & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w1=n2w 0)));[hdr_bad L Hd|].
assert(Ln2:FLOOKUP(locals xs2)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx2;exact Ln1).
assert(Lg2:FLOOKUP(locals xs2)(strlit "g")=Some(ValWord gw))by(rewrite Lx2;exact Lg1).
apply YFo in L;destruct L as[[E0 _]|(w2 & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w2=n2w 0)));
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);
rewrite(Yb4j xs2 _ _ ns gw _ dst Ln2 Lg2 D);split;try exact Ar;left;
[exists gw,8|exists gw,16];(split;[exact Gc|split;[lia|reflexivity]]). }
assert(Ln3:FLOOKUP(locals xs3)(strlit "nodes")=Some(ValWord ns))
by(rewrite(kl _ _(strlit "nodes")_ Es3 ltac:(vm_compute;reflexivity)),Lx2;exact Ln1).
assert(Lp3:FLOOKUP(locals xs3)(strlit "p")=Some(ValWord pw))
by(rewrite(kl _ _(strlit "p")_ Es3 ltac:(vm_compute;reflexivity)),Lx2;exact Lp1).
apply Yew in L;destruct L as[[E0 _]|[L|(xs4 & Es4 & L)]];[discriminate E0| |hdr_bad L Hd].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
rewrite(Yb4j xs3 _ _ ns pw _ dst Ln3 Lp3 D);split;[exact Ar|left;exists pw,0;split;[exact Pc|split;[lia|reflexivity]]].
Qed.

 
Example del_shape:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_del"))(Yh guestFn_htab_del)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yf59:FLOOKUP Yi(strlit "htab_del")=Some(params(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.


Definition Yf8u {F}(en:state 64 F)(a:word 64):=forall p s args b ls rt,reached Ybe en p s ->YJ p(strlit "htab_del")args ->
QJ.entry_call s(strlit "htab_del")args b ls rt ->exists r,YbFn(set_locals ls(dec_clock s))r /\
YaFr a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r)).
End QxD.

Module QbhT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qtd QaG Qar Qaq Qa4 Qe0 QU Qc9 Qad Qaf QJ Qao.
Open Scope N_scope.


Import Qbwk Qgr QaA QY QaO QdR.
Import QlZ QQ QaQ.
Theorem YbkJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab base len a:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->
YR bs pl rows n bo arr tx log builder fence first base len ->
YA base len a ->mapped s ->Ya s(strlit "t")tab ->
exists hp r,YKf s hp r /\ w2n a+8<=w2n hp /\
YaFr a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r)).
Proof.
intros R Member Slot Own(Lo & Hi)M T.
destruct(YdUd s bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)
as(hp & r & H & Limit & <- & Ready & Apart & Bounds).
destruct(Bounds _ _ Own)as(_ & _ & End).
destruct(proj1(YeZ _ _)Apart base len Own)as(_ & _ & Ns & Os).
exists hp,r;split;[unfold YKf;auto 8|split;[lia|]].
unfold YaFr,YS in *;intuition lia.
Qed.
End QbhT.

Module QdoN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qtd QaG Qar Qaq Qa4 Qe0 QU Qc9 Qad Qaf QJ Qao.
Open Scope N_scope.


Import Qbwk Qgr QaA QY QaO QdR.
Import QlZ QQ QaQ.
Import QxD QbhT.

Import panLang.
Import Ast.
Import QT Qa3 Qas Qbn Qb5 QbC.
Lemma YhRf bs pl rows n bo arr tx log builder fence first a:
w2n(YoM builder)<=w2n a ->w2n a+8<=w2n(Ypo builder tx) ->
exists b len,YR bs pl rows n bo arr tx log builder fence first b len /\ YA b len a.
Proof.
intros Low High;exists(YoM builder),(w2n(Ypo builder tx)-w2n(YoM builder)).
split.
- unfold YR,Yag,Yda,Ybp.
left;left;right;right;right;right;left;auto.
- unfold YA;lia.
Qed.
End QdoN.

Module QdoO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qtd QaG Qar Qaq Qa4 Qe0 QU Qc9 Qad Qaf QJ Qao.
Open Scope N_scope.


Import Qbwk Qgr QaA QY QaO QdR.
Theorem Yk5p {F}(s e:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab base len a:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->
YR bs pl rows n bo arr tx log builder fence first base len ->
YA base len a ->Ya e(strlit "t")tab ->Yb0X a e.
Proof.
intros R Member Slot Own(Lo & Hi)T.
destruct(YdUd s bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)
as(hp & r & H & Limit & <- & Ready & Apart & _).
assert(Header:YV r(Yv r)88)by(left;auto).
specialize(Apart _ _ _ _ Own Header);unfold YS in Apart.
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & _).
destruct Lay as((Tab & Nodes & Ord) & _).
exists(Yv r);split;[exact T|split;[lia|pose proof(w2n_lt hp);lia]].
Qed.
End QdoO.

Module QJL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qtd QaG Qar Qaq Qa4 Qe0 QU Qc9 Qad Qaf QJ Qao.
Open Scope N_scope.


Import Qbwk Qgr QaA QY QaO QdR.
Import QlZ QQ QaQ.
Import QxD QbhT.

Import panLang.
Import Ast.
Import QT Qa3 Qas Qbn Qb5 QbC.

Import QdoN QdoO Qdy Qbt QG Qaa Qac.
Definition builder_table_at {F}(s:state 64 F)(lo buf:word 64):Prop :=
exists bs pl rows n bo arr tx log builder msg fence first o row tab,
Yak s bs pl rows n bo arr tx log builder msg fence first /\
List.In row(owner_rows o) /\ Yj s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab /\
Ya s(strlit "t")tab /\ w2n(YoM builder)<=w2n lo /\ w2n buf<=w2n(Ypo builder tx).
Theorem YhRv {F}(s:state 64 F)lo buf a:
builder_table_at s lo buf ->mapped s ->w2n lo<=w2n a ->w2n a+8<=w2n buf ->
Yb0X a s /\ exists hp r,YKf s hp r /\ YbFn s r /\ w2n a+8<=w2n hp /\
YaFr a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r)).
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & o & row & tab &
R & Row & Slot & T & L & H)M Low High.
destruct(YhRf bs pl rows n bo arr tx log builder fence first a ltac:(lia)ltac:(lia))as(b & len & Region & In).
split;[exact(Yk5p s s bs pl rows n bo arr tx log builder msg fence first o row tab b len a R Row Slot Region In T)|].
destruct(YbkJ s bs pl rows n bo arr tx log builder msg fence first o row tab b len a R Row Slot Region In M T)
as(hp & r & Ready & Bound & Apart).
exists hp,r;split;[exact Ready|split;[|auto]].
destruct Ready as(_ & Tab & _ & _ & Reuse);split;[exact(proj1 M)|split;[exact Tab|exists hp;exact Reuse]].
Qed.
End QJL.

Module QCL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import Qtd QlZ QxD QJL Qa3 QJ Qao Qab Qaa QU QN Qbt QQ Qe0 QaG Qc9 Qad Qa4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition Ygdf(q:prog 64):bool:=match q with
| panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "htab_set") || bool_decide(g=strlit "htab_del") |_=>false end.
Example hfam_no_sd:forallb(fun g=>match FLOOKUP Yi g with
| Some(_,(bd,_))=>forallb(fun q=>negb(Ygdf q))(subs bd) |None=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sd_ext {F}(en:state 64 F)p s f args:code en=Yi ->reached Ybe en p s ->YJ p f args ->
f=strlit "htab_set" \/f=strlit "htab_del" ->ext_call en p s.
Proof.
intros C R Hc Hf.
destruct(YNI _ _ _ _ R)as[Lr|(p' & s' & g & args' & b' & ls' & rt' & R' & Hc' & En' & Lb)];[left;exact Lr|].
destruct(classic(In g hfams))as[Ig|Ng];[|right;exists p',s',g,args',b',ls',rt';auto].
exfalso;pose proof(YN _ _ C _ _ R')as Cs'.
destruct(Yeyo s' g args' b' ls' rt' Ig Cs' En')as((ps & rf & Fg) & _).
pose proof(proj1(forallb_forall _ _)hfam_no_sd g Ig)as K;cbv beta in K;rewrite Fg in K.
pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ Lb))as Q.
destruct p;cbn[YJ]in Hc;try contradiction;destruct Hc as[-> _];cbn[Ygdf]in Q;
destruct Hf as[-> | ->];vm_compute in Q;discriminate Q.
Qed.
 
 
Definition YeGx {F}(c:state 64 F)(buf:word 64):=exists hp r,YKf c hp r /\w2n buf<=w2n(Yv r).
Lemma Yjwu {F}(c:state 64 F)buf a:YeGx c buf ->w2n a+8<=w2n buf ->
Yb0X a c /\exists hp r,YKf c hp r /\YbFn c r /\w2n a+8<=w2n hp /\
YaFr a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r)).
Proof.
intros(hp & r & Sr & Hb)A.
pose proof Sr as(M & T & _ & _ & Ru);pose proof Ru as(Sb & Kw & S8 & Ct).
unfold YWK in Ct;cbv zeta in Ct.
destruct Ct as(_ & _ & _ & _ & Oh & pos & next & live & slots & Lay & _).
pose proof Lay as((NL & NR & OR) & _).
pose proof(w2n_lt(array_nodes(table_arrays_at r)))as Nw.
split;[exists(Yv r);split;[exact T|split;[left;lia|lia]]|].
exists hp,r;split;[exact Sr|split;[split;[exact(proj1 M)|split;[exact T|exists hp;exact Ru]]|split;[lia|split;left;lia]]].
Qed.
 
Definition YfxX {F}(en:state 64 F)(lo buf:word 64):=forall p s f args b ls rt,ext_call en p s ->YJ p f args ->In f hfams ->
QJ.entry_call s f args b ls rt ->builder_table_at(set_locals ls(dec_clock s))lo buf \/YeGx(set_locals ls(dec_clock s))buf.
Theorem YhQT {F}(en:state 64 F)lo buf a:mapped en ->YfxX en lo buf ->w2n lo<=w2n a ->w2n a+8<=w2n buf ->
Yezp en a /\Yf8x en a /\Yf8u en a.
Proof.
intros M Be Lo Hi.
assert(Facts:forall p s f args b ls rt,ext_call en p s ->YJ p f args ->In f hfams ->QJ.entry_call s f args b ls rt ->
Yb0X a(set_locals ls(dec_clock s)) /\exists hp r,YKf(set_locals ls(dec_clock s))hp r /\YbFn(set_locals ls(dec_clock s))r /\
w2n a+8<=w2n hp /\YaFr a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))).
{ intros p s f args b ls rt X Hc If En.
assert(Ms:mapped s).
{ destruct X as[L|(p' & s' & g & args' & b' & ls' & rt' & R' & _ & _ & En' & L)].
- exact(path_mapped _ _ _ _ M(Yac _ _ _ _ L)).
- pose proof(path_mapped _ _ _ _ M R')as M'.
refine(path_mapped _ _ _ _ _(Yac _ _ _ _ L));destruct M' as(C' & D');split;[exact C'|exact D']. }
assert(Mc:mapped(set_locals ls(dec_clock s)))by(destruct Ms as(C' & D');split;[exact C'|exact D']).
destruct(Be p s f args b ls rt X Hc If En)as[Bt|Lr];[exact(YhRv _ lo buf a Bt Mc Lo Hi)|exact(Yjwu _ buf a Lr Hi)]. }
split;[|split].
- intros p s f args b ls rt X Hc If En;exact(proj1(Facts p s f args b ls rt X Hc If En)).
- intros p s args b ls rt R Hc En.
destruct(Facts p s _ args b ls rt(sd_ext en p s _ args(proj1 M)R Hc(or_introl eq_refl))Hc ltac:(cbn;tauto)En)as(_ & hp & r & Sr & _ & Ah & Ap).
exists hp,r;auto.
- intros p s args b ls rt R Hc En.
destruct(Facts p s _ args b ls rt(sd_ext en p s _ args(proj1 M)R Hc(or_intror eq_refl))Hc ltac:(cbn;tauto)En)as(_ & hp & r & _ & Dr & _ & Ap).
exists r;auto.
Qed.
End QCL.

Module QCQ.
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

Theorem YaRs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h & old & fresh & warm & Layout)Ptr Stop Al Span Before After BG TG Domain Byte Write.
pose proof(proj1 Layout)as Heap;unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
change(Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(_ & _ & _ & BsTx & TxFence & Fence & Msg & First & _ & _ & _ & _ & _ & Group & _).
assert(Own:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;unfold Ybp;right;right;right;left;right;split;reflexivity. }
exists stop,old,fresh,warm.
apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first
hp stop old fresh warm Layout Stop Al Span BG TG Domain Byte).
intros a Cell;apply Write;[exact(Ysq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a Cell)|].
destruct Cell as[B|[T|[M|(r & b & len & In & Seg & Cell)]]].
- unfold YA in B;lia.
- unfold YA in T;lia.
- unfold YA in M;lia.
- destruct(proj1 Group r In)as(_ & Apart).
specialize(Apart log YH b len Own Seg).
unfold YS in Apart;unfold YA in Cell;lia.
Qed.

Theorem YgZ1 {F} root(start s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first tab key value ret:
let R:=fun z=>Yak z bs pl rows n bo arr tx log builder msg fence first in
mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en last v,reached root start(Yh guestFn_htab_set)en /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),last) /\
Yl t=Yl last /\ R en /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")value /\
(forall off,off+8<=72 ->Yj en tx off=Yj s tx off) /\
(forall a,w2n Yy<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Value Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _).
destruct(YCk root start s t hp log tab key value ret Ms Ptr Hi
ltac:(pose proof(w2n_lt tx);lia)Log Cap Tab Key Value Visit Run)
as(en & last & v & stop & count & At & Eval & End & _ & T & K & V & Al & Span & _
& Names & Domain & Byte & Frame).
assert(Stop:Yo en stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:R en).
{ apply(YaRs s en bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h & xs & ys & zs & H & A & L & Bst & TxFence & Fence & Msg & First & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-;lia. }
exists en,last,v;repeat first[assumption|split].
- intros off Fit;unfold Yj.
apply Frame.
+ left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros a High;apply Frame;[right|];lia.
Qed.
End QCQ.

Module QxC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Lemma call_leaf {F} f args(e:state 64 F)q y:lreach(panLang.Call(Some(None,None))f args)e q y ->q=panLang.Call(Some(None,None))f args /\y=e.
Proof. induction 1 as[|p s q u R IH C];[split;reflexivity|destruct IH as[-> ->];inversion C]. Qed.
Definition YZD(g:funname)(q:prog 64):bool:=match q with panLang.Call _ h _|DecCall _ _ h _ _=>bool_decide(h=g) |_=>false end.
Lemma YnX {F} t(x:state 64 F)p y g args:forallb(fun q=>negb(YZD g q))(subs t)=true ->lreach t x p y ->YJ p g args ->False.
Proof.
intros A L H;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K.
destruct p;cbn[YJ]in H;try contradiction;destruct H as[-> _];cbn[YZD]in K;rewrite bd_true in K by reflexivity;discriminate K.
Qed.
Ltac ncall E0 Hc:=rewrite E0 in Hc;cbn[YJ]in Hc;first[contradiction Hc|(destruct Hc as[Q _];vm_compute in Q;discriminate Q)].
Lemma Ye8Q(log n:word 64):w2n log+YH<=dimword 64 ->w2n n<YbC ->
w2n(YgA log n)=w2n log+w2n n*32 /\w2n(YgA log n)+32<=w2n log+YH.
Proof.
intros Fit Nn;unfold YH,YbC in *.
assert(E:w2n(YgA log n)=w2n log+w2n n*32).
{ unfold YgA,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;
change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;reflexivity. }
split;[exact E|rewrite E;lia].
Qed.
Lemma jstep {F}(x x':state 64 F)off dv(slot log w:word 64):evaluate(panLang.Store(YaBZ off)dv,x)=(None,x') ->
Ya x(strlit "r")slot ->eval x dv=Some(ValWord w) ->off<32 ->w2n log<=w2n slot ->w2n slot+32<=w2n log+YH ->
w2n log+YH<=dimword 64 ->
locals x'=locals x /\globals x'=globals x /\code x'=code x /\memaddrs x'=memaddrs x /\be x'=be x /\
forall a,~(w2n log<=w2n a<w2n log+YH) ->memory x' a=memory x a.
Proof.
intros E R V O Lo Hi Fit;destruct(Y6N _ _ _ _ E)as(Lc & Gc & Cc & Mx).
destruct(evaluate_invariants _ _ _ _ E)as(Dm & _ & Bm & _).
split;[exact Lc|split;[exact Gc|split;[exact Cc|split;[exact Dm|split;[exact Bm|]]]]].
intros a Out;apply Mx;intros dst v D V';rewrite(Ycqd x slot off R)in D;injection D as <-;rewrite V in V';injection V' as <-.
split;[|exact I];intro Q;apply Out;subst a;rewrite Yq by(unfold YH,YbC in *;lia);lia.
Qed.
Lemma Yezy {F}(x x':state 64 F)n:FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord n) ->
evaluate(journal_increment,x)=(None,x') ->x'=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)x.
Proof.
intros Nz Inc;unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval x(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc].
Qed.
Lemma YiYv {F}(s t:state 64 F)cap c:code s=Yi ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->
evaluate(If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(panLang.Call(Some(None,None))(strlit "trap_with")[Const c])panLang.Skip,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Yd2J s t _ None C E).
Qed.
Definition jinv {F}(x s:state 64 F)(tab ov hp slot log:word 64)(oy:word 64)gs:=
FLOOKUP(locals x)(strlit "t")=Some(ValWord tab) /\FLOOKUP(locals x)(strlit "old")=Some(panSem.RStruct[ValWord ov;ValWord oy]) /\
FLOOKUP(locals x)(strlit "kc")=Some(ValWord hp) /\FLOOKUP(locals x)(strlit "r")=Some(ValWord slot) /\globals x=gs /\code x=Yi /\
memaddrs x=memaddrs s /\be x=be s /\forall a,w2n a+8<=w2n hp ->~(w2n log<=w2n a<w2n log+YH) ->memory x a=memory s a.
Lemma YjlL {F}(x x' s:state 64 F)tab ov oy hp slot log gs off dv w:jinv x s tab ov hp slot log oy gs ->
evaluate(panLang.Store(YaBZ off)dv,x)=(None,x') ->eval x dv=Some(ValWord w) ->off<32 ->
w2n log<=w2n slot ->w2n slot+32<=w2n log+YH ->w2n log+YH<=dimword 64 ->jinv x' s tab ov hp slot log oy gs.
Proof.
intros(Lt & Lo & Lk & Lr & G & C & D & B & Mo)E V O Lw Hw Fit.
destruct(jstep x x' off dv slot log w E Lr V O Lw Hw Fit)as(L' & G' & C' & D' & B' & M').
unfold jinv;rewrite L',G',C',D',B';repeat split;try assumption.
intros a Low Out;rewrite(M' a Out);exact(Mo a Low Out).
Qed.
Ltac jst I L Hc nx Ex off SL SH LogFit:=apply Yew in L;destruct L as[[E0 _]|[L|(nx & Ex & L)]];[ncall E0 Hc|apply YLq in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|];
let Vq:=fresh "Vq" in let wq:=fresh "wq" in let I2:=fresh "I2" in
lazymatch type of Ex with evaluate(panLang.Store _ ?dv,?x0)=_=>
assert(Vq:exists w,eval x0 dv=Some(ValWord w))by(pose proof I as(Ltq & Loq & Lkq & _);cbn[eval];
first[eexists;exact Ltq|eexists;exact Lkq|rewrite Loq;eexists;reflexivity|eexists;reflexivity])end;
destruct Vq as(wq & Vq);
pose proof(YjlL _ nx _ _ _ _ _ _ _ _ off _ wq I Ex Vq ltac:(lia)SL SH LogFit)as I2;clear I;rename I2 into I.
Theorem Ygey {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab hp p args:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->lreach(Yh guestFn_jset)s p y ->YJ p(strlit "htab_set")args ->
Yak y bs pl rows n bo arr tx log builder msg fence first /\Ya y(strlit "t")tab /\
YwP s y hp log /\mapped y.
Proof.
intros M Rs Hp Before After J Cap T L Hc.
pose proof Rs as(hp0 & old0 & fresh0 & warm0 & Ptr0 & Al0 & Hi0 & _).
unfold Yo in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(proj1 M)as C;unfold Ya in T.
assert(LogFit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_jset body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & S1 & _ & L)];[ncall E0 Hc|].
destruct(YKh v1 S1)as(ox & oy & ->).
pose proof En1 as(vs1 & _ & Lk1 & _);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[ncall E0 Hc|exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(E2':evaluate(journal_guard,x1)=(None,x2))by(rewrite<-E2;f_equal;f_equal;vm_compute;reflexivity).
destruct(YaBs x1 x2 _ C1 ltac:(rewrite Gx1;exact Cap)E2')as(-> & n0 & N0 & Room).
change(w2n n0<YbC)in Room.
apply Yl1 in L;destruct L as[[E0 _]|(v3 & Ev3 & _ & L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad & _ & ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes & V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply Yhi in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[ncall E0 Hc|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite Yni in A4;cbn in A4;injection A4 as <-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,Yet in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:Ya c4(strlit "n")bytes)by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK c4 z4 bytes v4 C1 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as <-.
set(stop:=Yaa hp bytes)in *.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s |+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s |+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1 |+(strlit "heap_ptr",ValWord stop)=globals s |+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0 & _);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite YD0 in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qik.globals_check_sound _ YzT
(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(C5:code x5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))
by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))
by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))
by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply Yl1 in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[ncall E0 Hc|].
pose proof(YaHY x5 log n0 J5 N5)as Es;change(eval x5 YaWs=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as <-.
set(slot:=YgA log n0)in *.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(Ye8Q log n0 LogFit Room)as(SE & SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply Yew in L;destruct L as[[E0 _]|[L|(xi & Ei & L)]];[ncall E0 Hc|apply YLq in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt & _ & _ & _ & G & Cx & Dx & Bx & Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(Yezy x10 xi n0 N10 Ei)as ->.
apply Yew in L;destruct L as[[E0 _]|[L|(xr & _ & L)]];[ncall E0 Hc| |apply YLq in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
set(yy:=set_global(strlit "journal_n")(ValWord(n0+n2w 1)%w)x10).
assert(Gy:forall k,k<>strlit "journal_n" ->k<>strlit "heap_ptr" ->FLOOKUP(globals yy)k=FLOOKUP(globals s)k).
{ intros k N1 N2;unfold yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite G;exact(Go k N2). }
split;[|split;[exact Lt|split;[exact Mo|split;[exact Cx|change(memaddrs x10=ordinaryDomain);rewrite Dx;exact(proj2 M)]]]].
apply(YaRs s yy bs pl rows n bo arr tx log builder msg fence first hp stop Rs Hp).
- unfold Yo,yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|].
rewrite G,G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,Yaa;apply aligned_align.
- rewrite YD0;lia.
- exact Before.
- exact After.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- exact Dx.
- exact Bx.
- exact Mo.
Qed.
Theorem YeCx {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab hp p args:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->lreach(Yh guestFn_jdel)s p y ->YJ p(strlit "htab_del")args ->
Yak y bs pl rows n bo arr tx log builder msg fence first /\Ya y(strlit "t")tab /\
YwP s y hp log /\mapped y.
Proof.
intros M Rs Hp Before After J Cap T L Hc.
pose proof Rs as(hp0 & old0 & fresh0 & warm0 & Ptr0 & Al0 & Hi0 & _).
unfold Yo in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(proj1 M)as C;unfold Ya in T.
assert(LogFit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_jdel body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & S1 & _ & L)];[ncall E0 Hc|].
destruct(YKh v1 S1)as(ox & oy & ->).
pose proof En1 as(vs1 & _ & Lk1 & _);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x1' & E1' & L)]];[ncall E0 Hc|exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(X1:x1'=x1)by exact(Ybj0 x1 x1' _(panLang.Return(Const(n2w 0)))eq_refl E1').
subst x1'.
apply Yew in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[ncall E0 Hc|exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
destruct(YiYv x1 x2 _ _ C1 ltac:(rewrite Gx1;exact Cap)E2)as(-> & n0 & N0 & Room).
change(w2n n0<YbC)in Room.
apply Yl1 in L;destruct L as[[E0 _]|(v3 & Ev3 & _ & L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad & _ & ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes & V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply Yhi in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[ncall E0 Hc|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite Yni in A4;cbn in A4;injection A4 as <-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,Yet in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:Ya c4(strlit "n")bytes)by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK c4 z4 bytes v4 C1 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as <-.
set(stop:=Yaa hp bytes)in *.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s |+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s |+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1 |+(strlit "heap_ptr",ValWord stop)=globals s |+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0 & _);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite YD0 in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qik.globals_check_sound _ YzT
(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(C5:code x5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))
by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))
by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))
by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply Yl1 in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[ncall E0 Hc|].
pose proof(YaHY x5 log n0 J5 N5)as Es;change(eval x5 YaWs=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as <-.
set(slot:=YgA log n0)in *.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(Ye8Q log n0 LogFit Room)as(SE & SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply Yew in L;destruct L as[[E0 _]|[L|(xi & Ei & L)]];[ncall E0 Hc|apply YLq in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt & _ & _ & _ & G & Cx & Dx & Bx & Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(Yezy x10 xi n0 N10 Ei)as ->.
apply Yew in L;destruct L as[[E0 _]|[L|(xr & _ & L)]];[ncall E0 Hc| |apply YLq in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
set(yy:=set_global(strlit "journal_n")(ValWord(n0+n2w 1)%w)x10).
assert(Gy:forall k,k<>strlit "journal_n" ->k<>strlit "heap_ptr" ->FLOOKUP(globals yy)k=FLOOKUP(globals s)k).
{ intros k N1 N2;unfold yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite G;exact(Go k N2). }
split;[|split;[exact Lt|split;[exact Mo|split;[exact Cx|change(memaddrs x10=ordinaryDomain);rewrite Dx;exact(proj2 M)]]]].
apply(YaRs s yy bs pl rows n bo arr tx log builder msg fence first hp stop Rs Hp).
- unfold Yo,yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|].
rewrite G,G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,Yaa;apply aligned_align.
- rewrite YD0;lia.
- exact Before.
- exact After.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- exact Dx.
- exact Bx.
- exact Mo.
Qed.
End QxC.

Module QGT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QxC Qgr Qbb QaT QaA QaO Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Lemma Yc0A o row:List.In row(owner_rows o) ->
record_offset row+8<=match o with block_fields=>80 |transaction_fields=>72 |warm_fields=>176 end.
Proof.
destruct o;cbn[owner_rows block_rows tx_rows message_access_rows app List.In];
intros H;repeat destruct H as[<-|H];try contradiction;vm_compute;discriminate.
Qed.
 
Theorem YdKg {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp o row:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->List.In row(owner_rows o) ->YwP s y hp log ->
Yj y(owner_record o bs tx msg)(record_offset row)=Yj s(owner_record o bs tx msg)(record_offset row).
Proof.
intros Rs Hp Before After In Frame.
pose proof Rs as(hp0 & old0 & fresh0 & warm0 & Ptr0 & _ & Hi0 & BsTx & TxFence & Fence & Msg & First & _).
unfold Yo in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as <-.
pose proof(Yc0A o row In)as Off.
pose proof(w2n_lt hp)as Hw.
unfold Yj;apply Frame;destruct o;cbn[owner_record]in *;
rewrite Yq by lia;unfold YH,YbC in *;lia.
Qed.
Definition Yd1N(g:funname)(q:prog 64):bool:=match q with
| panLang.Call _ h xs|DecCall _ _ h xs _=>negb(bool_decide(h=g)) || match xs with Var Local k::_=>bool_decide(k=strlit "t") |_=>false end
| _=>true end.
Lemma targ {F} t(x:state 64 F)p y g args:forallb(Yd1N g)(subs t)=true ->lreach t x p y ->YJ p g args ->
exists rest,args=Var Local(strlit "t")::rest.
Proof.
intros A L H;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K.
destruct p;cbn[YJ]in H;try contradiction;destruct H as[-> ->];cbn[Yd1N]in K;rewrite bd_true in K by reflexivity;cbn in K;
(destruct args as[|a0 rest];[discriminate K|];destruct a0;try discriminate K;
lazymatch goal with vk:varkind |- _=>destruct vk;try discriminate K end;apply bool_decide_spec in K;subst;exists rest;reflexivity).
Qed.
Example journal_targs:forallb(Yd1N(strlit "htab_set"))(subs(Yh guestFn_jset))=true /\
forallb(Yd1N(strlit "htab_del"))(subs(Yh guestFn_jdel))=true.
Proof. vm_compute;split;reflexivity. Qed.
Section JournalRow.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(o:message_table_owner)(row:record_table)(tab hp lo buf:word 64).
Hypotheses(M:mapped s)(Rs:Yak s bs pl rows n bo arr tx log builder msg fence first)(Hp:Yo s hp)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx)
(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
(T:Ya s(strlit "t")tab)(Row:List.In row(owner_rows o))(Slot:Yj s(owner_record o bs tx msg)(record_offset row)=Word tab)
(Lo:w2n(YoM builder)<=w2n lo)(Hi:w2n buf<=w2n(Ypo builder tx)).
Lemma Yfzx(y:state 64 F)g args b ls rt:In g hfams ->
Yak y bs pl rows n bo arr tx log builder msg fence first ->Ya y(strlit "t")tab ->
YwP s y hp log ->mapped y ->(exists rest,args=Var Local(strlit "t")::rest) ->
QJ.entry_call y g args b ls rt ->QJL.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros Ig Ry Ty Fy My(rest & ->)En.
pose proof(YbHY y g _ rest b ls rt Ig(proj1 My)En)as Tc.
assert(Rc:Yak(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Ry as(h & _ & _ & _ & Py & Ay & Hy & _).
exact(YaRs y(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first h h Ry Py Py Ay(conj(N.le_refl _)Hy)Before After
eq_refl eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,o,row,tab.
split;[exact Rc|split;[exact Row|split;[|split;[unfold Ya;rewrite Tc;exact Ty|split;[exact Lo|exact Hi]]]]].
change(Yj y(owner_record o bs tx msg)(record_offset row)=Word tab).
rewrite(YdKg s y bs pl rows n bo arr tx log builder msg fence first hp o row Rs Hp Before After Row Fy);exact Slot.
Qed.
Theorem YjlG(y:state 64 F)p args b ls rt:lreach(Yh guestFn_jset)s p y ->YJ p(strlit "htab_set")args ->
QJ.entry_call y(strlit "htab_set")args b ls rt ->QJL.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros L Hc En.
destruct(Ygey s y bs pl rows n bo arr tx log builder msg fence first tab hp p args M Rs Hp Before After J Cap T L Hc)as(Ry & Ty & Fy & My).
exact(Yfzx y(strlit "htab_set")args b ls rt ltac:(cbn;tauto)Ry Ty Fy My(targ _ _ _ _ _ _(proj1 journal_targs)L Hc)En).
Qed.
Theorem Yjkb(y:state 64 F)p args b ls rt:lreach(Yh guestFn_jdel)s p y ->YJ p(strlit "htab_del")args ->
QJ.entry_call y(strlit "htab_del")args b ls rt ->QJL.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros L Hc En.
destruct(YeCx s y bs pl rows n bo arr tx log builder msg fence first tab hp p args M Rs Hp Before After J Cap T L Hc)as(Ry & Ty & Fy & My).
exact(Yfzx y(strlit "htab_del")args b ls rt ltac:(cbn;tauto)Ry Ty Fy My(targ _ _ _ _ _ _(proj2 journal_targs)L Hc)En).
Qed.
End JournalRow.


 
Lemma YaB0 {F}(u:state 64 F)g tx c rest b ls rt:code u=Yi ->g=strlit "jset" \/g=strlit "jdel" ->
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
QJ.entry_call u g(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w c)])::rest)b ls rt ->
exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab /\Yj u tx c=Word tab.
Proof.
intros C Hg Ts(vs & Args & Lk & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad & A & ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Ts in A;cbn in A;injection A as <-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as <-.
assert(Ad:(tx+(n2w c+n2w 0))%w=(tx+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(tx+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yj;exact Mt].
unfold lookup_code in Lk;rewrite C in Lk.
destruct Hg as[-> | ->];
(lazymatch type of Lk with context[FLOOKUP Yi ?f]=>
let D:=fresh in assert(D:exists ps,FLOOKUP Yi f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps & D);
pose proof D as D';vm_compute in D';injection D' as <-;rewrite D in Lk end);
destruct(_ && _)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _ <- _;
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr;
repeat match goal with Hr:LIST_REL _(_::_)_ |- _=>inversion Hr;subst;clear Hr end;
try match goal with Hr:LIST_REL _[]_ |- _=>inversion Hr;subst;clear Hr end;
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YkWU {F}(y:state 64 F)ls bs pl rows n bo arr tx log builder msg fence first:w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yak y bs pl rows n bo arr tx log builder msg fence first ->
Yak(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Ry;pose proof Ry as(h & _ & _ & _ & Py & Ay & Hy & _).
exact(YaRs y(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first h h Ry Py Py Ay(conj(N.le_refl _)Hy)Before After
eq_refl eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)).
Qed.
Lemma Yawp:FLOOKUP Yi(strlit "jset")=Some(params(strlit "jset"),(Yh guestFn_jset,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yawn:FLOOKUP Yi(strlit "jdel")=Some(params(strlit "jdel"),(Yh guestFn_jdel,One)).
Proof. vm_compute;reflexivity. Qed.
Section OwnerCall.
Context {F:Type}(u:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(row:record_table)(hp lo buf:word 64).
Hypotheses(M:mapped u)(Ru:Yak u bs pl rows n bo arr tx log builder msg fence first)(Hp:Yo u hp)
(Before:w2n bs+80<=w2n log)(After:w2n log+YH<=w2n tx)
(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))(Cap:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)))
(Ts:FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx))(Row:List.In row tx_rows)
(Lo:w2n(YoM builder)<=w2n lo)(Hi:w2n buf<=w2n(Ypo builder tx)).
 




End OwnerCall.
End QGT.

Module QzQ.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qdl Qa6 QfY Qac QaG Q39 QN Qaz Qby.

Open Scope N_scope.

Theorem YGJ {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
code s=Yi ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Code Key[Lo Hi]Tables Run.
destruct(Yjn s t(YE bs)ret Code Key
ltac:(pose proof(w2n_lt tx);lia)Run)as(Names & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(Yatw s t bs pl rows n bo arr tx log builder msg fence first
Tables Lo Hi Names Domain Byte Words).
Qed.
End QzQ.

Module Qqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QxC QGT Qgr Qbb QaT QaA QaO Qas.
Import QzQ Qby Qa6 QdL QbY QnW Qff QaL Qee Qan Qbe.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Lemma YgZM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Rs Mm Gm Dm Bm;pose proof Rs as(h & _ & _ & _ & Py & Ay & Hy & _).
refine(YaRs s t bs pl rows n bo arr tx log builder msg fence first h h Rs Py _ Ay(conj(N.le_refl _)Hy)Before After
ltac:(rewrite Gm;reflexivity)ltac:(rewrite Gm;reflexivity)Dm Bm(fun a _ _=>ltac:(rewrite Mm;reflexivity))).
unfold Yo in *;rewrite Gm;exact Py.
Qed.
 
Definition Yb5v {F}(u:state 64 F)(args:list(exp 64))bs pl rows n bo arr tx log builder msg fence first:=
mapped u /\Yak u bs pl rows n bo arr tx log builder msg fence first /\(exists hp,Yo u hp) /\
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) /\
exists row rest,List.In row tx_rows /\args=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w(record_offset row))])::rest.








Lemma tx64:List.In(Build_record_table 64 52 56 8)tx_rows. Proof. cbn;tauto. Qed.


 


Lemma YatL:FLOOKUP Yi(strlit "sk_make")=Some(params(strlit "sk_make"),(Yh guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma misses4(a dst:word 64)(w1 w2 w3 w4:word_lab 64):w2n a+8<=w2n dst ->w2n dst+32<=dimword 64 ->misses_words a dst[w1;w2;w3;w4].
Proof.
intros Lo Fit;change(dimword 64)with 18446744073709551616 in Fit.
assert(B:byte.bytes_in_word=(n2w 8:word 64))by reflexivity.
cbn[misses_words];rewrite !B.
assert(S:forall k,k<=24 ->w2n(dst+n2w k)%w=w2n dst+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(E8:(dst+n2w 8+n2w 8)%w=(dst+n2w 16)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(E16:(dst+n2w 16+n2w 8)%w=(dst+n2w 24)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
rewrite E8,E16.
repeat split;try exact I;intro Q;subst a;try rewrite S in Lo by lia;lia.
Qed.
Lemma shape4(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->exists w1 w2 w3 w4,v=panSem.RStruct[Val w1;Val w2;Val w3;Val w4].
Proof.
destruct v as[w|vs|nm fs];cbn;intro H;[discriminate H| |discriminate H].
injection H as H;destruct vs as[|v1[|v2[|v3[|v4[|v5 r]]]]];try discriminate H;cbn in H;injection H as H1 H2 H3 H4.
destruct v1;try discriminate H1;destruct v2;try discriminate H2;destruct v3;try discriminate H3;destruct v4;try discriminate H4.
do 4 eexists;reflexivity.
Qed.
Ltac jcontra Hc Hg:=cbn[YJ]in Hc;first[contradiction Hc|(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)].
Theorem Yc9a {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first:
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(Yh guestFn_set_transient_storage)e q u ->YJ q g args ->g=strlit "jset" \/g=strlit "jdel" ->
Yb5v u args bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Re Before After J Cap Sk Order So L Hc Hg.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
cbn[Yh guestFn_set_transient_storage body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
pose proof(YkWU e ls1 _ _ _ _ _ _ _ _ _ _ _ _ Before After Re)as Rc1.
pose proof(YGJ(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc1 Run1)as Rz1.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run1)as(Gz1 & _).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(R1:Yak x1 bs pl rows n bo arr tx log builder msg fence first)by exact(YgZM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Before After Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(G1:globals x1=globals e)by exact Gz1.
apply Yhi in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof En2 as(vs2 & _ & Lk2 & _);unfold lookup_code in Lk2;rewrite C1 in Lk2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 Lk2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as Mem2 Gl2.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in L.
assert(C2:code x2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)C1).
assert(R2:Yak x2 bs pl rows n bo arr tx log builder msg fence first)by exact(YgZM x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Before After R1 Mem2 Gl2 D2 B2).
assert(G2:globals x2=globals e)by exact(eq_trans Gl2 G1).
assert(Dx2:memaddrs x2=memaddrs e)by exact(eq_trans D2(eq_trans D1 eq_refl)).
assert(M2:mapped x2)by(split;[exact C2|rewrite Dx2;exact(proj2 M)]).
pose proof R2 as(h2 & _ & _ & _ & Py2 & Ay2 & Hy2 & _ & _ & _ & _ & _ & _ & Ts2 & _).
assert(Own2:forall rest,Yb5v x2(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)])::rest)bs pl rows n bo arr tx log builder msg fence first).
{ intros rest;refine(conj M2(conj R2(conj(ex_intro _ h2 Py2)(conj _(conj _(conj Ts2 _))))));[rewrite G2;exact J|rewrite G2;exact Cap|].
exists(Build_record_table 64 52 56 8),rest;split;[exact tx64|reflexivity]. }
apply Yew in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[rewrite E0 in Hc;jcontra Hc Hg| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[rewrite E0 in Hc;jcontra Hc Hg|].
destruct(negb(bool_decide(w=n2w 0))).
- apply Yew in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[rewrite E0 in Hc;jcontra Hc Hg| |].
+ destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YJ]in Hc;destruct Hc as[_ <-];apply Own2.
+ apply YLq in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq].
- apply YLq in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]. }
assert(X3:x3=x2)by exact(Ybj0 x2 x3 _(Seq(panLang.Call(Some(None,None))(strlit "jdel")
[panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]);Var Local(strlit "k")])(panLang.Return(Const(n2w 0))))eq_refl E3).
subst x3.
apply Yhi in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
unfold lookup_code in Lk4;rewrite C2,Yet in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 32)]))(dec_clock x2))in Run4.
assert(Hn:Ya c4(strlit "n")(n2w 32))by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK c4 z4(n2w 32)v4 C2 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;unfold Yo in Py2;rewrite Py2 in Pp;injection Pp as <-.
set(stop:=Yaa h2(n2w 32))in *.
specialize(Room4 Hy2).
set(x4:=set_var(strlit "v")(ValWord h2)(set_locals(locals x2)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C2).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply Yew in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[rewrite E0 in Hc;jcontra Hc Hg|apply YLq in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]|].
destruct(Y6N _ _ _ _ E5)as(L5 & G5 & C5 & Mx5).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(Lv4:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
assert(Lw4:FLOOKUP(locals x4)(strlit "v")=Some(ValWord h2))by(unfold x4;lk;reflexivity).
rewrite w2n_n2w,N.mod_small in Room4 by(change(dimword 64)with 18446744073709551616;lia).
rewrite YD0 in Lim4,Hy2.
assert(Fr5:YwP x2 x5 h2 log).
{ intros a Low _;rewrite Mx5;[change(memory z4 a=memory x2 a);rewrite Mem4;reflexivity|].
intros dst v D V;cbn[eval]in D,V;rewrite Lw4 in D;rewrite Lv4 in V;injection D as <-;injection V as <-;cbn[flatten List.map List.concat app].
apply misses4;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Gx5:globals x5=globals x2 |+(strlit "heap_ptr",ValWord stop))by(rewrite G5;change(globals z4=globals x2 |+(strlit "heap_ptr",ValWord stop));rewrite G4;reflexivity).
assert(R5:Yak x5 bs pl rows n bo arr tx log builder msg fence first).
{ refine(YaRs x2 x5 bs pl rows n bo arr tx log builder msg fence first h2 stop R2 Py2 _ _ _ Before After _ _
(eq_trans D5 D4)(eq_trans B5 B4)Fr5).
- unfold Yo;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,Yaa;apply aligned_align.
- rewrite YD0;lia.
- rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|reflexivity].
- rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|reflexivity]. }
apply Yew in L;destruct L as[[E0 _]|[L|(x6 & _ & L)]];[rewrite E0 in Hc;jcontra Hc Hg| |apply YLq in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YJ]in Hc;destruct Hc as[_ <-].
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals e)k).
{ intros k Nk;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite G2;reflexivity]. }
refine(conj _(conj R5(conj(ex_intro _ stop _)(conj _(conj _(conj _ _)))))).
- split;[rewrite C5;exact C4|exact(eq_trans D5(eq_trans D4(eq_trans Dx2(proj2 M))))].
- unfold Yo;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J.
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact Cap.
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-G2;exact Ts2.
- exists(Build_record_table 64 52 56 8),[Var Local(strlit "k");Var Local(strlit "v")];split;[exact tx64|reflexivity].
Qed.
 
Definition rf {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(lo0 hi0:N):=
exists hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall a,YhQ bs tx msg((old++fresh)++warm)a ->lo0<=w2n a /\w2n a+8<=hi0.


Lemma YkSv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first lo0 hi0 stop:
rf s bs pl rows n bo arr tx log builder msg fence first lo0 hi0 ->Yo t stop ->aligned 3 stop ->
(forall hp,Yo s hp ->w2n hp<=w2n stop) ->w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo0<=w2n a ->w2n a+8<=hi0 ->memory t a=memory s a) ->
rf t bs pl rows n bo arr tx log builder msg fence first lo0 hi0.
Proof.
intros(hp & old & fresh & warm & Lay & Cells)Stop Al Mono Lim BG TG D B Keep.
exists stop,old,fresh,warm;split;[|exact Cells].
apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Stop Al);try assumption.
- split;[exact(Mono hp(proj1 Lay))|exact Lim].
- intros a C;destruct(Cells a C)as(L & H);exact(Keep a L H).
Qed.
Lemma Yc7 {F}(s:state 64 F)hp hp':Yo s hp ->Yo s hp' ->hp'=hp.
Proof. unfold Yo;intros A B;rewrite A in B;injection B as ->;reflexivity. Qed.






Lemma alloc_step {F}(x:state 64 F)k c bs pl rows n bo arr tx log builder msg fence first lo0 hi0 hp b ls rt v z:
code x=Yi ->rf x bs pl rows n bo arr tx log builder msg fence first lo0 hi0 ->Yo x hp ->
QJ.entry_call x(strlit "alloc")[Const(n2w c)]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
c<=32 ->
let stop:=Yaa hp(n2w c)in
v=ValWord hp /\w2n hp+c<=w2n stop /\w2n stop<=w2n Yy /\
rf(set_var k v(set_locals(locals x)z))bs pl rows n bo arr tx log builder msg fence first lo0 hi0 /\
Yo(set_var k v(set_locals(locals x)z))stop /\
(forall j,j<>strlit "heap_ptr" ->FLOOKUP(globals(set_var k v(set_locals(locals x)z)))j=FLOOKUP(globals x)j) /\
code(set_var k v(set_locals(locals x)z))=Yi /\memaddrs(set_var k v(set_locals(locals x)z))=memaddrs x.
Proof.
intros C Rx Hp(vs & A & Lk & _)Run Cs;cbv zeta.
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in Lk;rewrite C,Yet in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w c)]))(dec_clock x))in Run.
assert(Hn:Ya c4(strlit "n")(n2w c))by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK c4 z(n2w c)v C Hn Run)as(p0 & Pp & Room & Lim & -> & Mem & G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p0))in Pp;pose proof(Yc7 x hp p0 Hp Pp)as ->.
pose proof Rx as(h0 & o0 & f0 & w0 & Lay & _);pose proof(Yc7 x hp h0 Hp(proj1 Lay))as Eh.
assert(Hh:w2n hp<=w2n Yy)by(rewrite<-Eh;exact(proj1(proj2(proj2 Lay)))).
specialize(Room Hh);rewrite w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Gz:globals z=globals x |+(strlit "heap_ptr",ValWord(Yaa hp(n2w c))))by exact G.
assert(Hz:Yo(set_var k(ValWord hp)(set_locals(locals x)z))(Yaa hp(n2w c))).
{ unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w c))));rewrite Gz,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
assert(Go:forall j,j<>strlit "heap_ptr" ->FLOOKUP(globals(set_var k(ValWord hp)(set_locals(locals x)z)))j=FLOOKUP(globals x)j).
{ intros j Nj;change(FLOOKUP(globals z)j=FLOOKUP(globals x)j);rewrite Gz,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
split;[reflexivity|split;[exact Room|split;[exact Lim|split;[|split;[exact Hz|split;[exact Go|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|exact D]]]]]]].
apply(YkSv x _ bs pl rows n bo arr tx log builder msg fence first lo0 hi0 _ Rx Hz);[unfold Yaa;apply aligned_align| |exact Lim| | |exact D|exact B|].
- intros hp' H';pose proof(Yc7 x hp hp' Hp H')as ->;lia.
- apply Go;intro Q;vm_compute in Q;discriminate Q.
- apply Go;intro Q;vm_compute in Q;discriminate Q.
- intros a _ _;change(memory z a=memory x a);rewrite Mem;reflexivity.
Qed.
End Qqa.

Module Qy3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QxC QGT Qgr Qbb QaT QaA QaO Qas.
Import QzQ Qby Qa6 QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QkV Qap QhF Qbc Qbe.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Definition rfq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Q:word 64->Prop):=
exists hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall a,YhQ bs tx msg((old++fresh)++warm)a ->Q a.
Lemma rfq_R {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first Q:
rfq s bs pl rows n bo arr tx log builder msg fence first Q ->Yak s bs pl rows n bo arr tx log builder msg fence first.
Proof. intros(hp & old & fresh & warm & Lay & _);exists hp,old,fresh,warm;exact Lay. Qed.
Lemma YaRn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first Q:
rfq s bs pl rows n bo arr tx log builder msg fence first Q ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,Q a ->memory t a=memory s a) ->rfq t bs pl rows n bo arr tx log builder msg fence first Q.
Proof.
intros(hp & old & fresh & warm & Lay & Cells)G D B Keep.
exists hp,old,fresh,warm;split;[|exact Cells].
pose proof Lay as(Hp & Al & Hi & _).
apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay);try assumption.
- unfold Yo in *;rewrite G;exact Hp.
- split;[lia|exact Hi].
- rewrite G;reflexivity.
- rewrite G;reflexivity.
- intros a C;exact(Keep a(Cells a C)).
Qed.
 
Lemma reader_call {F}(s t:state 64 F)f args:code s=Yi ->arithmetic_reader 8 f=true ->
evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\locals t=locals s.
Proof.
intros C Hf E;destruct(YbI f args s t None E Logic.I)as(vs & p & ls & rt & v & u & A & Lk & Run & _ & ->).
rewrite C in Lk;pose proof(YbP 8 f Hf vs p ls rt Lk(set_locals ls(dec_clock s))u _ C Run)as Data.
injection Data as Mu Gu;destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption.
exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma charge_lookup:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybcr {F}(s t:state 64 F)c ev:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[Const c],s)=(None,t) ->
globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\locals t=locals s /\
forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory t a=memory s a.
Proof.
intros C Ev E;destruct(YbI _ _ s t None E Logic.I)as(vs & p & ls & rt & v & u & A & Lk & Run & _ & ->).
unfold lookup_code in Lk;rewrite C,charge_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YI8 st u ev v Ev Run)as(Gu & Mu)end;destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption.
exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma YaX9:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma Yasw {F}(s:state 64 F)b ls rt v z ev:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
QJ.entry_call s(strlit "stack_pop")[]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\code z=code s /\forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a.
Proof.
intros C Ev En Run.
pose proof(Qij.lookup_body s _ _ _ _ _ _ _ _ C En YaX9)as ->.
pose proof Run as Run';cbn[Yh guestFn_stack_pop body]in Run'.
destruct(returned_decl _ _ _ _ _ _ _ Run')as(sv & _ & Read & _ & _).
destruct(ld1 _ _ sv Read)as(ad & _ & ->).
destruct(YDF(set_locals ls(dec_clock s))z ev(match memory s ad with Word w=>w end)v Ev ltac:(change(eval(set_locals ls(dec_clock s))(Ya7(strlit "ev")16)=Some(Val(memory s ad)))in Read;rewrite Read;destruct(memory s ad);reflexivity)Run)as(Gz & _ & Mz).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma Yhlj:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YbaI {F}(s t:state 64 F)ka kk kb:code s=Yi ->FLOOKUP(locals s)kk=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
evaluate(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local ka;Var Local kk],s)=(None,t) ->
globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s /\locals t=locals s /\
forall a,w2n a+8<=w2n kb \/w2n kb+32<=w2n a ->memory t a=memory s a.
Proof.
intros C Kk Fit E;destruct(YbI _ _ s t None E Logic.I)as(vs & p & ls & rt & v & u & A & Lk & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Kk in A.
destruct(FLOOKUP(locals s)ka)as[va|];cbn in A;[|discriminate A];injection A as <-.
unfold lookup_code in Lk;rewrite C,Yhlj in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Run with evaluate(_,?st)=_=>
assert(P:Ya st YNh kb)by(unfold Ya,YNh;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);
destruct(YaSo st u kb v C P Fit Run)as(Gu & Mu)end.
destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Definition YEn(ev kb:word 64)(a:word 64):Prop:=w2n a+8<=scratchStart /\(w2n a+8<=w2n kb \/w2n kb+32<=w2n a).
 
Theorem YaEO {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
rfq(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) /\
mapped(set_locals ls(dec_clock y)) /\globals(set_locals ls(dec_clock y))=globals h.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En.
pose proof(proj1 M)as C;pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YEn ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S & _)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YJ]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply Yew in L;destruct L as[[E0 _]|[L|(x1 & E1 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1 & G1 & D1 & B1 & C1 & _).
assert(R1:rfq x1 bs pl rows n bo arr tx log builder msg fence first(YEn ev kb))by(apply(YaRn h x1 _ _ _ _ _ _ _ _ _ _ _ _ _ Rh G1 D1 B1);intros a _;rewrite M1;reflexivity).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Yhi in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Run2 & _ & _ & L)];[nc E0 Hc|].
destruct(Yasw x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2 & D2 & B2 & C2 & M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(R2:rfq x2 bs pl rows n bo arr tx log builder msg fence first(YEn ev kb))
by(apply(YaRn x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ _ R1 G2 D2 B2);intros a Sa;exact(M2 a(Off 16 a ltac:(lia)Sa))).
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Yhi in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[nc E0 Hc|].
destruct(Yasw x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3 & D3 & B3 & C3 & M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(R3:rfq x3 bs pl rows n bo arr tx log builder msg fence first(YEn ev kb))
by(apply(YaRn x2 x3 _ _ _ _ _ _ _ _ _ _ _ _ _ R2 G3 D3 B3);intros a Sa;exact(M3 a(Off 16 a ltac:(lia)Sa))).
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply Yew in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(Ybcr x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4 & D4 & B4 & C4 & L4 & M4).
assert(R4:rfq x4 bs pl rows n bo arr tx log builder msg fence first(YEn ev kb))
by(apply(YaRn x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ _ R3 G4 D4 B4);intros a Sa;exact(M4 a(Off 64 a ltac:(lia)Sa)(Off 184 a ltac:(lia)Sa))).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply Yl1 in L;destruct L as[[E0 _]|(v5 & Ev5 & _ & L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as <-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);nc E0 Hc|].
destruct(YbaI x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6 & D6 & B6 & C6 & L6 & M6).
assert(R6:rfq x6 bs pl rows n bo arr tx log builder msg fence first(YEn ev kb))
by(apply(YaRn x5 x6 _ _ _ _ _ _ _ _ _ _ _ _ _(YaRn x4 x5 _ _ _ _ _ _ _ _ _ _ _ _ _ R4 eq_refl eq_refl eq_refl(fun a _=>eq_refl))G6 D6 B6);intros a(_ & Sa);exact(M6 a Sa)).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply Yl1 in L;destruct L as[[E0 _]|(v7 & _ & _ & L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x8 & _ & L)]];[nc E0 Hc| |exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
split;[|split].
- exact(YaRn x7(set_locals ls(dec_clock x7))_ _ _ _ _ _ _ _ _ _ _ _ _(YaRn x6 x7 _ _ _ _ _ _ _ _ _ _ _ _ _ R6 eq_refl eq_refl eq_refl(fun a _=>eq_refl))eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
- split;[exact Cx6|exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2(eq_trans D1(proj2 M))))))].
- exact Gx6.
Qed.
Lemma YayD:FLOOKUP Yi(strlit "set_transient_storage")=Some(params(strlit "set_transient_storage"),(Yh guestFn_set_transient_storage,One)).
Proof. vm_compute;reflexivity. Qed.
 


 
Definition Ygfk {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(kb:word 64):=
exists hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall a,YhQ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n kb \/w2n kb+32<=w2n a.
Lemma YR7 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb:
Ygfk s bs pl rows n bo arr tx log builder msg fence first kb ->rfq s bs pl rows n bo arr tx log builder msg fence first(YEn ev kb).
Proof.
intros(hp & old & fresh & warm & Lay & Apart);exists hp,old,fresh,warm;split;[exact Lay|].
intros a Cell;split;[|exact(Apart a Cell)].
pose proof(Ysq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a Cell)as Below.
pose proof Lay as(_ & _ & Hi & _);change scratchStart with 2952790016;rewrite YD0 in Hi;lia.
Qed.
End Qy3.

Module FirstDirectRows.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QaA.
Import QdL QbY QnW Qff QaL Qee Qan.
Import Qy3 Qqa QeN QhY Qmt Qla Qav Qak QkV Qap QhF Qbc Qbe.
Import QGT QxC QCL QJL Qgr Qbb QaT QaO Qas QzQ Qby Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Lemma rt_rfq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->rfq s bs pl rows n bo arr tx log builder msg fence first(fun _=>True).
Proof. intros(hp & old & fresh & warm & Lay);exists hp,old,fresh,warm;split;[exact Lay|intros;exact I]. Qed.
Lemma Yhy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros R M G D B;exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YaRn s t _ _ _ _ _ _ _ _ _ _ _ _ _(rt_rfq _ _ _ _ _ _ _ _ _ _ _ _ _ R)G D B(fun a _=>ltac:(rewrite M;reflexivity)))). Qed.
 
Lemma YaV6 {F}(u:state 64 F)g key base c rest b ls rt:code u=Yi ->g=strlit "htab_set" \/g=strlit "htab_del" ->
FLOOKUP(globals u)key=Some(ValWord base) ->
QJ.entry_call u g(panLang.Load One(Op asm.Add[Var Global key;Const(n2w c)])::rest)b ls rt ->
exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab /\Yj u base c=Word tab.
Proof.
intros C Hg Kb(vs & Args & Lk & _).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global key;Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad & A & ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as <-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as <-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yj;exact Mt].
unfold lookup_code in Lk;rewrite C in Lk.
destruct Hg as[-> | ->];
(lazymatch type of Lk with context[FLOOKUP Yi ?f]=>
let D:=fresh in assert(D:exists ps,FLOOKUP Yi f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps & D);
pose proof D as D';vm_compute in D';injection D' as <-;rewrite D in Lk end);
destruct(_ && _)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _ <- _;
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr;
repeat match goal with Hr:LIST_REL _(_::_)_ |- _=>inversion Hr;subst;clear Hr end;
try match goal with Hr:LIST_REL _[]_ |- _=>inversion Hr;subst;clear Hr end;
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
 
Theorem Yc0z {F}(u:state 64 F)g o row rest b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped u ->Yak u bs pl rows n bo arr tx log builder msg fence first ->
w2n(YoM builder)<=w2n lo ->w2n buf<=w2n(Ypo builder tx) ->
g=strlit "htab_set" \/g=strlit "htab_del" ->List.In row(owner_rows o) ->o<>warm_fields ->
QJ.entry_call u g(panLang.Load One(Op asm.Add[Var Global(match o with block_fields=>strlit "bs" |_=>strlit "ts" end);
Const(n2w(record_offset row))])::rest)b ls rt ->
QJL.builder_table_at(set_locals ls(dec_clock u))lo buf.
Proof.
intros M Ru Lo Hi Hg Row Nw En.
pose proof Ru as(h & _ & _ & _ & Py & _ & _ & _ & _ & _ & _ & _ & Bsg & Tsg & _).
assert(Kb:FLOOKUP(globals u)(match o with block_fields=>strlit "bs" |_=>strlit "ts" end)=Some(ValWord(owner_record o bs tx msg)))
by(destruct o;[exact Bsg|exact Tsg|contradiction]).
destruct(YaV6 u g _ _ _ rest b ls rt(proj1 M)Hg Kb En)as(tab & T & Slot).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,o,row,tab.
split;[exact(Yhy u(set_locals ls(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)|split;[exact Row|split;[exact Slot|split;[exact T|split;[exact Lo|exact Hi]]]]].
Qed.
Lemma YaD7 {F} rest0(e y:state 64 F)g0 args0 p g args:lreach(Seq(panLang.Call(Some(None,None))g0 args0)rest0)e p y ->YJ p g args ->
forallb(fun q=>negb(YZD g q))(subs rest0)=true ->y=e /\g0=g /\args0=args.
Proof.
intros L Hc Nc;apply Yew in L;destruct L as[[E0 _]|[L|(m & _ & L)]].
- rewrite E0 in Hc;cbn[YJ]in Hc;contradiction.
- destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YJ]in Hc;destruct Hc as[-> ->];auto.
- exfalso;exact(YnX _ _ _ _ _ _ Nc L Hc).
Qed.
Definition YfPZ:=[guestFn_get_account_optional;guestFn_get_pre_state_account_optional;guestFn_mark_account_created;guestFn_record_pre_state_read].


Lemma tx8:List.In(Build_record_table 8 20 24 32)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma tx56:List.In(Build_record_table 56 20 24 8)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma tx24:List.In(Build_record_table 24 52 56 32)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma bs72:List.In YaC(owner_rows block_fields). Proof. cbn;tauto. Qed.
 
Theorem YiuB {F}(e y:state 64 F)d p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
List.In d YfPZ ->mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
w2n(YoM builder)<=w2n lo ->w2n buf<=w2n(Ypo builder tx) ->
lreach(Yh d)e p y ->YJ p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
QJ.entry_call y g args b ls rt ->QJL.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros Id M Re Lo Hi L Hc Hg En.
pose proof Hg as Hg0.
unfold YfPZ in Id;cbn[List.In]in Id.
destruct Id as[<-|[<-|[<-|[<-|[]]]]];cbn[Yh guestFn_get_account_optional guestFn_get_pre_state_account_optional
guestFn_mark_account_created guestFn_record_pre_state_read body]in L;
(destruct Hg as[->| ->];destruct(YaD7 _ e y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En);
first[exact(Yc0z e _ transaction_fields(Build_record_table 8 20 24 32)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 tx8 ltac:(discriminate)En)
|exact(Yc0z e _ transaction_fields(Build_record_table 56 20 24 8)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 tx56 ltac:(discriminate)En)
|exact(Yc0z e _ block_fields YaC _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 bs72 ltac:(discriminate)En)
|discriminate].
Qed.
 
Theorem YbZR {F}(e y:state 64 F)p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n(YoM builder)<=w2n lo ->w2n buf<=w2n(Ypo builder tx) ->
lreach(Yh guestFn_get_storage)e p y ->YJ p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
QJ.entry_call y g args b ls rt ->QJL.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Sk Order Lo Hi L Hc Hg En.
pose proof(proj1 M)as C;pose proof Hg as Hg0.
cbn[Yh guestFn_get_storage body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)].
{ rewrite E0 in Hc;cbn[YJ]in Hc;destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q. }
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
pose proof(Yhy e(set_locals ls1(dec_clock e))_ _ _ _ _ _ _ _ _ _ _ _ Re eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YGJ(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc Run1)as Rz.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & _ & _).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(R1:Yak x1 bs pl rows n bo arr tx log builder msg fence first)by exact(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M1:mapped x1)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C)|exact(eq_trans D1(proj2 M))]).
destruct Hg as[->| ->];destruct(YaD7 _ x1 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(Yc0z x1 _ transaction_fields(Build_record_table 24 52 56 32)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M1 R1 Lo Hi Hg0 tx24 ltac:(discriminate)En).
Qed.
Import Qln.
 
Lemma reader_entry {F}(s z:state 64 F)f args b ls rt r:code s=Yi ->arithmetic_reader 8 f=true ->
QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->
memory z=memory s /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\code z=Yi.
Proof.
intros C Hf(vs & _ & Lk & _)Run;unfold lookup_code in Lk;rewrite C in Lk.
pose proof(YbP 8 f Hf vs b ls rt Lk(set_locals ls(dec_clock s))z r C Run)as Data;injection Data as Mz Gz.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
repeat split;try assumption;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Ltac gcontra Hc Hg:=cbn[YJ]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|contradiction Hc].


 
Theorem get_code_rows {F}(e y:state 64 F)p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n(YoM builder)<=w2n lo ->w2n buf<=w2n(Ypo builder tx) ->
lreach(Yh guestFn_get_code)e p y ->YJ p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
QJ.entry_call y g args b ls rt ->QJL.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Sk Order Lo Hi L Hc Hg En.
pose proof(proj1 M)as C;pose proof Hg as Hg0.
cbn[Yh guestFn_get_code body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|].
destruct(reader_entry e z1(strlit "memeq")_ _ _ _ _ C ltac:(vm_compute;reflexivity)En1 Run1)as(M1 & G1 & D1 & B1 & C1).
set(x1:=set_var(strlit "eq")v1(set_locals(locals e)z1))in L.
assert(R1:Yak x1 bs pl rows n bo arr tx log builder msg fence first)by exact(Yhy e x1 _ _ _ _ _ _ _ _ _ _ _ _ Re M1 G1 D1 B1).
apply Yew in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);
apply YLq in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E2 with evaluate(If _ ?A _,_)=_=>assert(X2:x2=x1)by exact(Ybj0 x1 x2 _ A eq_refl E2)end.
subst x2.
apply Yhi in L;destruct L as[[E0 _]|(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & _ & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|].
destruct(reader_entry x1 z3(strlit "htab_get")_ _ _ _ _ C1 ltac:(vm_compute;reflexivity)En3 Run3)as(M3 & G3 & D3 & B3 & C3).
set(x3:=set_var(strlit "w")v3(set_locals(locals x1)z3))in L.
assert(R3:Yak x3 bs pl rows n bo arr tx log builder msg fence first)by exact(Yhy x1 x3 _ _ _ _ _ _ _ _ _ _ _ _ R1 M3 G3 D3 B3).
apply Yew in L;destruct L as[[E0 _]|[L|(x4 & E4 & L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);
apply YLq in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E4 with evaluate(If _ ?A _,_)=_=>assert(X4:x4=x3)by exact(Ybj0 x3 x4 _ A eq_refl E4)end.
subst x4.
apply Yew in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply YLq in L;[rewrite L in Hc;gcontra Hc Hg|intros ? ? Hq;inversion Hq]. }
destruct(YaLZ _ _ _ x3 x5 E5)as(b5 & ls5 & rt5 & v5 & z5 & En5 & Run5 & ->).
assert(C3':code x3=Yi)by exact C3.
destruct(reader_entry x3 z5(strlit "htab_get")_ _ _ _ _ C3' ltac:(vm_compute;reflexivity)En5 Run5)as(M5 & G5 & D5 & B5 & C5).
set(x5:=set_var(strlit "w")v5(set_locals(locals x3)z5))in L.
assert(R5:Yak x5 bs pl rows n bo arr tx log builder msg fence first)by exact(Yhy x3 x5 _ _ _ _ _ _ _ _ _ _ _ _ R3 M5 G5 D5 B5).
apply Yew in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);
apply YLq in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E6 with evaluate(If _ ?A _,_)=_=>assert(X6:x6=x5)by exact(Ybj0 x5 x6 _ A eq_refl E6)end.
subst x6.
apply Yhi in L;destruct L as[[E0 _]|(b7 & ls7 & rt7 & v7 & z7 & En7 & Run7 & _ & _ & L)];[rewrite E0 in Hc;gcontra Hc Hg|].
assert(C5':code x5=Yi)by exact C5.
pose proof(Qij.lookup_body x5 _ _ _ _ _ _ _ _ C5' En7 YatL)as ->.
assert(Sk5:FLOOKUP(globals x5)sk_key=Some(ValWord(YE bs)))
by(change(FLOOKUP(globals z5)sk_key=Some(ValWord(YE bs)));rewrite G5;change(FLOOKUP(globals z3)sk_key=Some(ValWord(YE bs)));rewrite G3;change(FLOOKUP(globals z1)sk_key=Some(ValWord(YE bs)));rewrite G1;exact Sk).
pose proof(Yhy x5(set_locals ls7(dec_clock x5))_ _ _ _ _ _ _ _ _ _ _ _ R5 eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YGJ(set_locals ls7(dec_clock x5))z7 bs pl rows n bo arr tx log builder msg fence first v7 C5' Sk5 Order Rc Run7)as Rz.
destruct(evaluate_invariants _ _ _ _ Run7)as(D7 & _ & _ & _).
set(x7:=set_var(strlit "k")v7(set_locals(locals x5)z7))in L.
assert(R7:Yak x7 bs pl rows n bo arr tx log builder msg fence first)by exact(Yhy z7 x7 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M7:mapped x7).
{ split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run7)C5')|].
change(memaddrs z7=ordinaryDomain);rewrite D7;change(memaddrs z5=ordinaryDomain);rewrite D5;change(memaddrs z3=ordinaryDomain);rewrite D3;
change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M). }
destruct Hg as[->| ->];destruct(YaD7 _ x7 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(Yc0z x7 _ transaction_fields(Build_record_table 40 52 56 8)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M7 R7 Lo Hi Hg0
ltac:(cbn;tauto)ltac:(discriminate)En).
Qed.
End FirstDirectRows.

Module Qpg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QaA.
Import QdL QbY QnW Qff QaL Qee Qan.
Import Qy3 Qqa QeN QhY Qmt Qla Qav Qak QkV Qap QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition hcall(q:prog 64):bool:=match q with panLang.Call _ f _|DecCall _ _ f _ _=>hmem f |_=>false end.
Definition in_list(xs:list funname)(f:funname):bool:=existsb(fun g=>bool_decide(g=f))xs.
 
Definition wdirect:=List.map strlit["htab_truncate";"jset";"jdel";"state_restore";"record_pre_state_read";"ws_storage_trie";
"get_pre_state_account_optional";"get_account_optional";"get_code";"get_storage";"destroy_storage";"mark_account_created";
"htab_union_into";"warm_address";"warm_storage_key";"op_selfdestruct";"set_delegation"].
Definition YcKA(q:prog 64):option funname:=match q with panLang.Call _ f _|DecCall _ _ f _ _=>Some f |_=>None end.
Definition wrapper_callees:=List.flat_map(fun q=>match YcKA q with Some g=>[g] |None=>[]end)(subs Ybe).
Definition wclosure:=Eval vm_compute in call_closure 5000[]wrapper_callees.
 
Definition YduQ(q:prog 64):bool:=match YcKA q with
| Some f=>negb(hmem f) && negb(in_list wdirect f) && match FLOOKUP Yi f with Some(_,(bd,_))=>existsb hcall(subs bd) |None=>false end
| None=>false end.
Example obligation_checks:forallb(fun q=>negb(hcall q))(subs Ybe)=true /\
forallb(YaE YduQ(in_list wclosure))(functions guestAst)=true /\excludes_site YduQ(in_list wclosure)Ybe=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Definition YcKB {F}(b:prog 64)(e:state 64 F)(lo buf:word 64):=forall q u f args bd ls rt,lreach b e q u ->YJ q f args ->In f hfams ->
QJ.entry_call u f args bd ls rt ->QJL.builder_table_at(set_locals ls(dec_clock u))lo buf \/YeGx(set_locals ls(dec_clock u))buf.
Definition YlR6 {F}(en:state 64 F)(lo buf:word 64):=forall p s g args b ls rt,reached Ybe en p s ->YJ p g args ->
In g wdirect ->QJ.entry_call s g args b ls rt ->YcKB b(set_locals ls(dec_clock s))lo buf.
Theorem YhQS {F}(en:state 64 F)lo buf:code en=Yi ->YlR6 en lo buf ->YfxX en lo buf.
Proof.
intros C W p s f args b ls rt X Hc If En.
destruct obligation_checks as(Nw & Tab & Root).
destruct X as[Lx|(p' & s' & g & args' & b' & ls' & rt' & R' & Hc' & Ng & En' & L)].
- exfalso;pose proof(proj1(forallb_forall _ _)Nw _(lreach_sub _ _ _ _ Lx))as K.
destruct p;cbn[YJ]in Hc;try contradiction;destruct Hc as[-> _];cbn[hcall]in K;rewrite YcTO in K by exact If;discriminate K.
- destruct(classic(In g wdirect))as[Ig|Nig];[exact(W p' s' g args' b' ls' rt' R' Hc' Ig En' _ _ _ _ _ _ _ L Hc If En)|exfalso].
pose proof(YN _ _ C _ _ R')as Cs'.
pose proof(YaT YduQ(in_list wclosure)Tab _ _ _ _ C Root R')as Fm.
pose proof En' as(vs & _ & Lk & _);unfold lookup_code in Lk;rewrite Cs' in Lk.
destruct(FLOOKUP Yi g)as[[ps[bd sh]]|]eqn:Fg;[|discriminate Lk].
destruct(_ && _)%bool in Lk;[injection Lk as <- _ _|discriminate Lk].
assert(Hb:existsb hcall(subs bd)=true).
{ apply existsb_exists;exists p;split;[exact(lreach_sub _ _ _ _ L)|].
destruct p;cbn[YJ]in Hc;try contradiction;destruct Hc as[-> _];cbn[hcall];exact(YcTO _ If). }
destruct p';cbn[YJ]in Hc';try contradiction;destruct Hc' as[-> _];cbn[YduQ YcKA]in Fm;rewrite Fg,Hb in Fm;
(assert(Hn:hmem g=false)by(destruct(hmem g)eqn:Hm;[exfalso;exact(Ng(Yi65 g Hm))|reflexivity]);
assert(Wn:in_list wdirect g=false)by(destruct(in_list wdirect g)eqn:Wm;[exfalso;apply Nig;unfold in_list in Wm;apply existsb_exists in Wm as(z & Iz & Ez);apply bool_decide_spec in Ez;subst z;exact Iz|reflexivity]);
rewrite Hn,Wn in Fm;discriminate Fm).
Qed.
 
Definition YgZx {F}(c:state 64 F)(lo buf:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
mapped c /\Yak c bs pl rows n bo arr tx log builder msg fence first /\
w2n(YoM builder)<=w2n lo /\w2n buf<=w2n(Ypo builder tx) /\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) /\Yah bs tx.
Definition Yget {F}(c:state 64 F)(lo buf:word 64):=exists bs pl rows n bo arr tx log builder msg fence first o row tab hp,
mapped c /\Yak c bs pl rows n bo arr tx log builder msg fence first /\Yo c hp /\
w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
FLOOKUP(globals c)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals c)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Ya c(strlit "t")tab /\List.In row(owner_rows o) /\Yj c(owner_record o bs tx msg)(record_offset row)=Word tab /\
w2n(YoM builder)<=w2n lo /\w2n buf<=w2n(Ypo builder tx).
Definition YdTS:=[guestFn_get_account_optional;guestFn_get_pre_state_account_optional;guestFn_mark_account_created;
guestFn_record_pre_state_read;guestFn_get_storage;guestFn_get_code].
Example caller_body_checks:forallb(fun d=>forallb(fun q=>match YcKA q with
| Some f=>negb(hmem f) || bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "htab_del") |None=>true end)(subs(Yh d)))
(YdTS++[guestFn_jset;guestFn_jdel])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yg48 {F} d(e u:state 64 F)q f args:List.In d(YdTS++[guestFn_jset;guestFn_jdel]) ->
lreach(Yh d)e q u ->YJ q f args ->In f hfams ->f=strlit "htab_set" \/f=strlit "htab_del".
Proof.
intros Id L Hc If;pose proof(proj1(forallb_forall _ _)caller_body_checks d Id)as K;cbv beta in K.
pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Q.
destruct q;cbn[YJ]in Hc;try contradiction;destruct Hc as[-> _];cbn[YcKA]in Q;rewrite YcTO in Q by exact If;cbn in Q;
(apply orb_true_iff in Q as[Q|Q];apply bool_decide_spec in Q;[left|right];exact Q).
Qed.
Theorem YczW {F} d(c:state 64 F)lo buf:List.In d YdTS ->YgZx c lo buf ->YcKB(Yh d)c lo buf.
Proof.
intros Id(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & M & Rc & Lo & Hi & Sk & Order)q u f args bd ls rt L Hc If En;left.
pose proof(Yg48 d c u q f args ltac:(apply in_or_app;left;exact Id)L Hc If)as Hg.
unfold YdTS in Id;cbn[List.In]in Id.
destruct Id as[Id|[Id|[Id|[Id|[Id|[Id|[]]]]]]];subst d.
1-4:refine(YiuB c u _ q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf _ M Rc Lo Hi L Hc Hg En);cbn;tauto.
- exact(YbZR c u q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Rc Sk Order Lo Hi L Hc Hg En).
- exact(get_code_rows c u q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Rc Sk Order Lo Hi L Hc Hg En).
Qed.
Theorem Yges {F} d(c:state 64 F)lo buf:d=guestFn_jset \/d=guestFn_jdel ->Yget c lo buf ->YcKB(Yh d)c lo buf.
Proof.
intros Id(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & o & row & tab & hp & M & Rc & Hp & Before & After & J & Cap & T & Row & Slot & Lo & Hi)
q u f args bd ls rt L Hc If En;left.
pose proof(Yg48 d c u q f args ltac:(apply in_or_app;right;destruct Id as[-> | ->];cbn;tauto)L Hc If)as Hg.
destruct Id as[-> | ->].
- destruct Hg as[->| ->].
+ exact(YjlG c bs pl rows n bo arr tx log builder msg fence first o row tab hp lo buf M Rc Hp Before After J Cap T Row Slot Lo Hi u q args bd ls rt L Hc En).
+ exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
- destruct Hg as[->| ->].
+ exfalso;refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
+ exact(Yjkb c bs pl rows n bo arr tx log builder msg fence first o row tab hp lo buf M Rc Hp Before After J Cap T Row Slot Lo Hi u q args bd ls rt L Hc En).
Qed.
Definition YkV4:=List.map strlit["get_account_optional";"get_pre_state_account_optional";"mark_account_created";"record_pre_state_read";"get_storage";"get_code"].
Definition Yjlz:=List.map strlit["jset";"jdel"].
Definition YkGr:=List.map strlit["htab_truncate";"state_restore";"ws_storage_trie";"destroy_storage";"htab_union_into";
"warm_address";"warm_storage_key";"op_selfdestruct";"set_delegation"].
 
Theorem YlVi {F}(en:state 64 F)lo buf a:mapped en ->w2n lo<=w2n a ->w2n a+8<=w2n buf ->
(forall p s g args b ls rt,reached Ybe en p s ->YJ p g args ->In g YkV4 ->QJ.entry_call s g args b ls rt ->
YgZx(set_locals ls(dec_clock s))lo buf) ->
(forall p s g args b ls rt,reached Ybe en p s ->YJ p g args ->In g Yjlz ->QJ.entry_call s g args b ls rt ->
Yget(set_locals ls(dec_clock s))lo buf \/YcKB b(set_locals ls(dec_clock s))lo buf) ->
(forall p s g args b ls rt,reached Ybe en p s ->YJ p g args ->In g YkGr ->QJ.entry_call s g args b ls rt ->
YcKB b(set_locals ls(dec_clock s))lo buf) ->
Yezp en a /\Yf8x en a /\Yf8u en a.
Proof.
intros M Lo Hi Rows Jrows Rest.
apply(YhQT en lo buf a M);[|exact Lo|exact Hi].
apply(YhQS en lo buf(proj1 M)).
intros p s g args b ls rt R Hc Ig En.
pose proof(YN _ _(proj1 M)_ _ R)as Cs.
Ltac lk_body Cs En d:=lazymatch type of En with QJ.entry_call _ ?g _ _ _ _=>
let D:=fresh in assert(D:exists ps rf,FLOOKUP Yi g=Some(ps,(Yh d,rf)))by(do 2 eexists;vm_compute;reflexivity);
let ps:=fresh in let rf:=fresh in destruct D as(ps & rf & D);pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ Cs En D)as -> end.
unfold wdirect in Ig;cbn[List.map List.In]in Ig.
repeat destruct Ig as[<-|Ig];try contradiction Ig.
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- destruct(Jrows p s _ args b ls rt R Hc ltac:(cbn;tauto)En)as[Jr|Ob];[|exact Ob];lk_body Cs En guestFn_jset;exact(Yges guestFn_jset _ lo buf(or_introl eq_refl)Jr).
- destruct(Jrows p s _ args b ls rt R Hc ltac:(cbn;tauto)En)as[Jr|Ob];[|exact Ob];lk_body Cs En guestFn_jdel;exact(Yges guestFn_jdel _ lo buf(or_intror eq_refl)Jr).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_record_pre_state_read;exact(YczW guestFn_record_pre_state_read _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_get_pre_state_account_optional;exact(YczW guestFn_get_pre_state_account_optional _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_account_optional;exact(YczW guestFn_get_account_optional _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_code;exact(YczW guestFn_get_code _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_storage;exact(YczW guestFn_get_storage _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_mark_account_created;exact(YczW guestFn_mark_account_created _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
Qed.

 
End Qpg.

Module QAK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qy3 Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YabN {F}(s:state 64 F)a b tab:memory s a=Word tab ->theWord(memory s a)=theWord(memory s b) ->memory s b=Word tab.
Proof. intros A E;rewrite A in E;cbn in E;destruct(memory s b)as[w];cbn in E;rewrite E;reflexivity. Qed.
Lemma warm152:List.In(Build_record_table 152 20 24 4)(owner_rows warm_fields). Proof. cbn;tauto. Qed.
Lemma warm160:List.In(Build_record_table 160 52 56 4)(owner_rows warm_fields). Proof. cbn;tauto. Qed.
 
Theorem Yhnt {F}(u:state 64 F)g c row ev rest b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped u ->Yak u bs pl rows n bo arr tx log builder msg fence first ->
w2n(YoM builder)<=w2n lo ->w2n buf<=w2n(Ypo builder tx) ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->Ybf u ev msg ->
(c,row)=(168,Build_record_table 152 20 24 4) \/(c,row)=(176,Build_record_table 160 52 56 4) ->
g=strlit "htab_set" \/g=strlit "htab_del" ->
QJ.entry_call u g(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w c)])::rest)b ls rt ->
QJL.builder_table_at(set_locals ls(dec_clock u))lo buf.
Proof.
intros M Ru Lo Hi Ev Links Cr Hg En.
destruct(YaV6 u g _ ev c rest b ls rt(proj1 M)Hg Ev En)as(tab & T & Slot).
destruct Links as(L1 & L2).
assert(Row:List.In row(owner_rows warm_fields) /\Yj u(owner_record warm_fields bs tx msg)(record_offset row)=Word tab).
{ unfold Yj in *;destruct Cr as[Cr|Cr];injection Cr as -> ->;split;[exact warm152| |exact warm160|];cbn[owner_record record_offset].
- exact(YabN u _ _ tab Slot L1).
- exact(YabN u _ _ tab Slot L2). }
destruct Row as(Row & Cell).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,warm_fields,row,tab.
split;[exact(Yhy u(set_locals ls(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)|].
split;[exact Row|split;[exact Cell|split;[exact T|split;[exact Lo|exact Hi]]]].
Qed.


 
Theorem warm_address_rows {F}(e y:state 64 F)p g args b ls rt ev bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ybf e ev msg ->
w2n(YoM builder)<=w2n lo ->w2n buf<=w2n(Ypo builder tx) ->
lreach(Yh guestFn_warm_address)e p y ->YJ p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
QJ.entry_call y g args b ls rt ->QJL.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Ev Links Lo Hi L Hc Hg En;pose proof Hg as Hg0.
cbn[Yh guestFn_warm_address body]in L.
destruct Hg as[->| ->];destruct(YaD7 _ e y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(Yhnt e _ 168(Build_record_table 152 20 24 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Ev Links(or_introl eq_refl)Hg0 En).
Qed.
Lemma YlTv:FLOOKUP Yi(strlit "sk_make")=Some(params(strlit "sk_make"),(Yh guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.
 
Theorem YlKM {F}(e y:state 64 F)p g args b ls rt ev bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):
mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->YG ev ->Ybf e ev msg ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n(YoM builder)<=w2n lo ->w2n buf<=w2n(Ypo builder tx) ->
lreach(Yh guestFn_warm_storage_key)e p y ->YJ p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->
QJ.entry_call y g args b ls rt ->QJL.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Ev Fr Links Sk Order Lo Hi L Hc Hg En;pose proof Hg as Hg0;pose proof(proj1 M)as C.
cbn[Yh guestFn_warm_storage_key body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)].
{ rewrite E0 in Hc;cbn[YJ]in Hc;destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q. }
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YlTv)as ->.
pose proof(Yhy e(set_locals ls1(dec_clock e))_ _ _ _ _ _ _ _ _ _ _ _ Re eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YGJ(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc Run1)as Rz.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run1)as(Gz & Uz).
destruct(evaluate_invariants _ _ _ _ Run1)as(Dz & _ & _ & _).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(R1:Yak x1 bs pl rows n bo arr tx log builder msg fence first)by exact(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M1:mapped x1)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C)|exact(eq_trans Dz(proj2 M))]).
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite Gz;exact Ev).
pose proof Re as(h & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
destruct Order as(KL & KH).
assert(Lw:forall k,k<=184 ->w2n(YE bs)+52<=w2n(ev+n2w k)%w)
by(intros k K;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);unfold Yo in Py;rewrite YD0 in Hy;change scratchStart with 2952790016 in EvLo;lia).
assert(Lm:forall k,k<=176 ->w2n(YE bs)+52<=w2n(msg+n2w k)%w)
by(intros k K;rewrite Yq by(pose proof(w2n_lt first);lia);lia).
assert(Links1:Ybf x1 ev msg).
{ destruct Links as(L1 & L2);unfold Ybf,Y8 in *;change(memory x1)with(memory z1).
rewrite !Uz by(right;first[apply Lw;lia|apply Lm;lia]);split;assumption. }
destruct Hg as[->| ->];destruct(YaD7 _ x1 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> & Eg & Ea);
[|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(Yhnt x1 _ 176(Build_record_table 160 52 56 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M1 R1 Lo Hi Ev1 Links1(or_intror eq_refl)Hg0 En).
Qed.
Definition warm_ready {F}(c:state 64 F)(lo buf:word 64):=exists ev bs pl rows n bo arr tx log builder msg fence first,
mapped c /\Yak c bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) /\YG ev /\Ybf c ev msg /\
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) /\Yah bs tx /\
w2n(YoM builder)<=w2n lo /\w2n buf<=w2n(Ypo builder tx).








 
End QAK.

Module QQH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QxC QGT Qgr Qbb QaT QaA QaO Qas.
Import QzQ Qby Qa6 QdL QbY QnW Qff QaL Qee Qan Qbe.
Import Qqa Qah Qba QbqV QeH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

Example sys_keeps_journal:keeps_key(strlit "journal")Ydm sys_body=true /\keeps_key(strlit "journal_cap")Ydm sys_body=true /\
keeps_key sk_key Ydm sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem Ybaa input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
exists key log bo,w2n key+64<=w2n log /\w2n log+YH<=w2n bo /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\
forall p u,reached sys_body sys p u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros D start Sys Time U P.
destruct(YdAM input ctxt s0 k sys lower D Sys Time U P)as(key & log & bo & Sk & J & Cap & Bo & Gap & Hi).
exists key,log,bo;split;[exact Gap|split;[exact Hi|split;[exact Bo|]]].
intros p u R.
assert(C:code sys=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys).
destruct journal_globals_fixed as[(_ & Jall)(_ & Call)].
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Tall & _).
destruct sys_keeps_journal as(Js & Cs & Ks).
rewrite(proj2(Yam _ _ Jall _ _ _ _ C Js R)),(proj2(Yam _ _ Call _ _ _ _ C Cs R)),(proj2(Yam _ _ Tall _ _ _ _ C Ks R)).
auto.
Qed.
Import Qbk Qb4 Qaz.
Example sys_cut_checks:Ye0 Yd6 YbzY YLF sys_body=false /\
keeps_key(strlit "bs")Ydm Yec=true /\forallb(Qah.entry_ok(strlit "bs")Ydm)(functions guestAst)=true /\
keeps_key(strlit "bs")Ydm sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YF9 input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body sys ->
exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\
forall p u,reached sys_body sys p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)).
Proof.
intros D start Sys.
assert(C:code(set_clock k s0)=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed & Init & _).
destruct sys_cut_checks as(Bad & Kt & Ball & Ks).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Sys)as(q & st & K & Reach & Sub).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs & Bs & Sk).
pose proof(YN _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_ & _ & _ & _ & Kst & Tall & _).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs))by(rewrite(proj2(Yam _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs).
assert(Ssys:FLOOKUP(globals sys)sk_key=Some(ValWord(YE bs)))by(rewrite(proj2(Yam _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk).
exists bs;split;[exact Bsys|intros p u R].
pose proof(YN _ _ C _ _ Sys)as Cs.
destruct sys_keeps_journal as(_ & _ & Kk).
rewrite(proj2(Yam _ _ Ball _ _ _ _ Cs Ks R)),(proj2(Yam _ _ Tall _ _ _ _ Cs Kk R));auto.
Qed.
 
Lemma YjkK(bs tx key log:word 64):Yah bs tx ->key=YE bs ->w2n key+64<=w2n log ->w2n bs+80<=w2n log.
Proof. intros(Lo & _) -> Gap;lia. Qed.
Theorem YheZ input ctxt s0 k sys lower bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start sys_body sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yah bs tx ->
exists log bo,w2n bs+80<=w2n log /\w2n log+YH<=w2n bo /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\
forall p u,reached sys_body sys p u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start Sys Time U P Bs Order.
destruct(Ybaa input ctxt s0 k sys lower D Sys Time U P)as(key & log & bo & Gap & Hi & Bo & G).
destruct(YF9 input ctxt s0 k sys D Sys)as(bs' & Bs' & K).
rewrite Bs in Bs';injection Bs' as <-.
assert(Key:key=YE bs).
{ destruct(G _ _(reached_root _ _))as(_ & _ & S1);destruct(K _ _(reached_root _ _))as(_ & S2);rewrite S1 in S2;injection S2 as ->;reflexivity. }
exists log,bo;split;[exact(YjkK bs tx key log Order Key Gap)|split;[exact Hi|split;[exact Bo|]]].
intros p u R;destruct(G p u R)as(J & C & _);destruct(K p u R)as(B & S);auto.
Qed.
End QQH.

Module QcXg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QacC Q6C QR6 QaAO QaMR Qa9 Qbx Qcd QF6 Qim Qaq Qar QaG Qck QaD QaL QaS.
Lemma Yf1R {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists base,Yo s base /\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base).
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(fresh_tx_site_heap start s Qc1.fresh_tx_call M B eq_refl Site)as(base & Ptr & Low & Fit & Al).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & v & u & Args & Look & Exec & _ & ->).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(YcSU st u base v Ms Ptr(conj Low Fit)Exec)as(Ts & stop & H & A & R & Rows)end.
exists base;exact(conj Ptr Ts).
Qed.
Theorem Yjc1 {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists key tx hp outer,FLOOKUP(globals(Y3C start))Yd2=Some(ValWord key) /\
sourceBase<=w2n key /\aligned 3 key /\w2n key+128<=w2n tx /\w2n tx+72<=w2n(Yv outer) /\
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\Yaj t tx 32(Yv outer) /\
Yas outer=20 /\Yo t hp /\YaM t hp outer /\
forall log addr,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
w2n log+YH<=w2n tx ->
YhcP t tx hp log outer[]addr key(fun b n=>b=log /\n=YH)[].
Proof.
intros M B Site Run;destruct(YFL start s Qc1.fresh_tx_call M B eq_refl Site)as(key & Base & Align & Install & _ & before & Hb & Klo & Klim).
destruct(Yf1R start s t M B Site Run)as(tx & Ht & Ts);unfold Yo in Ht;rewrite Hb in Ht;injection Ht as <-.
destruct(YMe start s t M B Site Run)as(tx & hp & _ & Next & Ts' & Heap & A & Size & Tables).
rewrite Ts in Ts';injection Ts' as <-.
set(spec:=Build_record_table 32 20 24 8).
destruct(YaCE t before _ hp tx_rows spec ltac:(unfold spec;vm_compute;tauto)Tables)as(tab & endp & Low & (Slot & Header & Empty) & Top).
destruct(YaNF t tab endp spec ltac:(lia)ltac:(unfold YMH,spec;vm_compute;intuition congruence)Empty)as(outer & Id & Width & Stride & Ready).
pose proof Empty as(ks & ns & ord & half & Layout & _);pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Count & _).
assert(Zero:Yaj t(Yv outer)24(n2w 0))by(rewrite Id;exact Count).
destruct(YbqZ t endp outer Ready Zero)as(Row & Z & O).
pose proof(Yqf t endp hp outer Row Top)as R.
exists key,before,hp,outer;refine(conj Install(conj Base(conj Align(conj Klo(conj _(conj Ts(conj _(conj Width(conj Heap(conj R _))))))))));[rewrite Id;lia|rewrite Id;exact Slot|].
intros log addr J C Fit.
assert(Away:Yat(fun b n=>b=log /\n=YH)outer).
{ intros b n c k[-> ->]D;pose proof(Yc1 t endp outer c k Ready D);unfold YS;rewrite Id in *;left;lia. }
assert(G:YcS t hp(fun b n=>b=log /\n=YH)[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)Away)|intros r q[<-|[]][<-|[]];congruence]. }
refine(conj Ts(conj _(conj _(conj A(conj G(conj _(conj(conj eq_refl eq_refl)(conj(or_introl Z)(conj R(conj Heap(conj(proj2 Size)(conj _(conj J(conj C(conj _ O))))))))))))))).
- rewrite Id;exact Slot.
- lia.
- intros b n[-> ->];lia.
- pose proof(w2n_lt before);lia.
- intros src[].
Qed.
End QcXg.

Module Qaax.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QacC Q6C QR6 QaAO QaMR Qa9 Qbx Qcd QF6 Qim Qaq Qar QaG Qck QaD QaL QaS.
Import QcXg Qbk Qba QeH QaU Qah Qd8 QxU Qaf Qaa Qct QcG.
Local Abbreviation fresh:=Qc1.fresh_tx_call.
Lemma Yf1e:
forallb(cut_entry Yd6 fresh_tx_site YLF)(functions guestAst)=true /\
Ye0 Yd6 fresh_tx_site YLF QG.entry_call=true /\
Ye0 Yd6 fresh_tx_site YLF fresh=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qaax.

Module QbSv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QacC Q6C QR6 QaAO QaMR Qa9 Qbx Qcd QF6 Qim Qaq Qar QaG Qck QaD QaL QaS.
Import QcXg Qbk Qba QeH QaU Qah Qd8 QxU Qaf Qaa Qct QcG.
Local Abbreviation fresh:=Qc1.fresh_tx_call.
Import Qaax Qu7 Qx2.
Theorem YdAY {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start fresh s ->evaluate(fresh,s)=(None,t) ->
exists key tx hp log outer,FLOOKUP(globals(Y3C start))Yd2=Some(ValWord key) /\
sourceBase<=w2n key /\aligned 3 key /\w2n key+128<=w2n tx /\w2n log+YH<=w2n tx /\w2n tx+72<=w2n(Yv outer) /\Yas outer=20 /\
Ym1 t tx hp log key outer[] /\forall addr,YKX t hp outer addr.
Proof.
intros M B Site Run;destruct Yf1e as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Safe Bad Site)as(q & st & Cut & Init & Next).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Cut)as Mem;rewrite unique_initialized_tail in Mem;destruct Mem as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
destruct(YBd start st M B Init)as(buf & log & stop & (_ & J & Cap & Pt) & _ & Size).
pose proof(Yo8 fresh_tx_site Yec st s fresh(w2n log+YH)
fresh_tx_writers_exclusion C(proj1(proj2 initialized_tail_checked))ltac:(exists stop;exact(conj Pt Size))Next eq_refl)as(front & H & Bound).
destruct(Yf1R start s t M B Site Run)as(tx0 & P & Tx);unfold Yo in P;rewrite H in P;injection P as <-.
destruct(Yjc1 start s t M B Site Run)as(key & tx & hp & outer & Install & Low & A & KL & OL & Ts & Slot & Width & Ptr & Row & Seed).
rewrite Tx in Ts;injection Ts as <-.
assert(Globals:forall k,Y3l k ->keeps_key k Ydm fresh=true ->FLOOKUP(globals t)k=FLOOKUP(globals st)k).
{ intros k(Stable & All)Here;rewrite(Yao _ _ All(_,s)(YN _ _ C _ _ Next)Here _ _ Run).
exact(proj2(Yam _ _ All _ _ _ _ C Stable Next)). }
destruct journal_globals_fixed as(Jf & Cf).
assert(Each:forall addr,YhcP t front hp log outer[]addr key(fun b n=>b=log /\n=YH)[])by
(intro addr;exact(Seed log addr(eq_trans(Globals _ Jf eq_refl)J)(eq_trans(Globals _ Cf eq_refl)Cap)(proj1 Bound))).
destruct(Each(n2w 0))as(Txg & St & Base & Align & _ & _ & _ & _ & R & Ht & Fit & _ & Jg & Cg & _ & Owned).
exists key,front,hp,log,outer;refine(conj Install(conj Low(conj A(conj KL(conj(proj1 Bound)(conj OL(conj Width(conj _ _)))))))).
- refine(conj Txg(conj St(conj Base(conj Align(conj Ht(conj Fit(conj Jg(conj Cg(conj _ Owned))))))))).
refine(conj R(conj _(conj _ _)));[lia|intros r[]|intros r q[]].
- intro addr;destruct(Each addr)as(_ & _ & _ & _ & _ & _ & _ & Q & _);exact Q.
Qed.
End QbSv.

Module Q17.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qht Qas QY QaI QQ Qa6 QdR Qai Qbn QZ Qc1 QJ QN Qar QG Qaz QaO QdD QjX Qad Qeu QaT Qae.

Open Scope N_scope.

Local Lemma YjT8 {F}(s:state 64 F)base lo hi specs:
records_in_order s base lo hi specs ->
forall row tab,List.In row specs ->Yj s base(record_offset row)=Word tab ->
w2n lo<=w2n tab.
Proof.
revert lo;induction specs as[|spec specs IH];intros lo Ordered row tab Member Field;[contradiction|].
destruct Ordered as(address & stop & Lower & (Slot & Span & _) & Limit & More).
destruct Member as[<-|Member].
- destruct Slot as(_ & Current);rewrite Field in Current;injection Current as <-;exact Lower.
- pose proof(IH stop More row tab Member Field);lia.
Qed.

Theorem Ybx1 {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists tx,FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\YbT t tx.
Proof.
intros Map Base Visit Run.
destruct(YMe start s t Map Base Visit Run)
as(tx & stop & _ & Floor & Tx & Ptr & Align & Span & Records).
exists tx;split;[exact Tx|].
intros row tab Member Field;rewrite <-Floor.
exact(YjT8 t tx(Yaa tx(n2w 72))stop tx_rows Records row tab Member Field).
Qed.
End Q17.

Module QaBA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QxC QGT Qgr Qbb QaT QaA QaO Qas.
Import QzQ Qby Qa6 QdL QbY QnW Qff QaL Qee Qan Qbe.
Import QQH QbSv Q17 Qc1 Qu7 Qau Qbn Q6C QacC QR6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition YbRj:=match sys_body with Seq _ r=>r |_=>panLang.Skip end.
Lemma YEk:sys_body=Seq Qc1.fresh_tx_call YbRj.
Proof. reflexivity. Qed.
 
End QaBA.

Module QEK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QxC QGT Qgr Qbb QaT QaA QaO Qas.
Import QzQ Qby Qa6 QdL QbY QnW Qff QaL Qee Qan.
Import Qy3 Qqa QeN QhY Qmt Qla Qav Qak QkV Qap QhF Qbc Qbe.
Import QNK Qgf Qhk Qcf QaE QaK QpH Qcr.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Fixpoint dsafe(p:prog 64):bool:=match p with
| panLang.Skip=>true
| If _ a b=>dsafe a && dsafe b
| Seq a b=>(dsafe a && dsafe b) || ends_path b
| panLang.Return _|Raise _ _=>true
| _=>false end.


Definition YhCt(q:prog 64):bool:=match q with panLang.Call _ _ _|DecCall _ _ _ _ _=>true |_=>false end.
Definition nocall(p:prog 64):bool:=forallb(fun q=>negb(YhCt q))(subs p).


Lemma nocall_child {F} p(s:state 64 F)q u:lchild p s q u ->nocall p=true ->nocall q=true.
Proof.
intros L N;unfold nocall in *;apply forallb_forall;intros r Ir.
apply(proj1(forallb_forall _ _)N);exact(Qcr.YdbK _ _ _(Qcr.lchild_sub _ _ _ _ L)Ir).
Qed.








 


 
Definition Ygfj {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(kb:word 64):=
forall hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,YhQ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n kb \/w2n kb+32<=w2n a.
Lemma YR6 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygfj s bs pl rows n bo arr tx log builder msg fence first kb ->
Ygfk s bs pl rows n bo arr tx log builder msg fence first kb.
Proof. intros(hp & old & fresh & warm & Lay)K;exists hp,old,fresh,warm;split;[exact Lay|exact(K hp old fresh warm Lay)]. Qed.
 
End QEK.

Module QaDp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QxC QGT Qgr Qbb QaT QaA QaO Qas.
Import QzQ Qby Qa6 QdL QbY QnW Qff QaL Qee Qan Qbe.
Import QQH QbSv Q17 Qc1 Qu7 Qbn.
Import QaBA QEK Qy3 Qax Qah Qba Q6C QgM QNK QaK Qqa QacC QR6 Qau Qab.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition dmark(q:prog 64):bool:=match q with panLang.Call _ f _=>bool_decide(f=strlit "op_dispatch") |_=>false end.
Definition fresh_names:=Eval vm_compute in call_closure 5000[] [strlit "state_fresh_tx"].
Definition Yf1f(f:funname):bool:=existsb(fun g=>bool_decide(g=f))fresh_names.
Example fresh_checks:forallb(YaE dmark Yf1f)(functions guestAst)=true /\
excludes_site dmark Yf1f Qc1.fresh_tx_call=true /\
keeps_key Yd2 YbIZ sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 


 
End QaDp.

Module Qblo.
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
Import QT QN Qad Qae QbY QaB QQ.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import QFQ.
Import QR6 Qac.
Import QoM.
Import Q6C QacC Qef.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YaFm(p:prog 64):=match p with
|panLang.Call(Some(Some(Global,k),None))f _=>bool_decide(k=strlit "bs" /\f=strlit "alloc")
|_=>false end.
Example block_key_marks:
forallb(YaE YaFm YZF)(functions guestAst)=true /\
forallb(YaE YaFm writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiD0 {F}(s t u:state 64 F)p:
mapped s ->Y7 s ->evaluate(YO7,s)=(None,t) ->
reached YC8 t p u ->YaFm p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YbYB s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yam _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(Ym0 YC8 t(w2n key+128)Ct _ YaFm(proj2 block_key_marks)Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(YaT _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma YcgB {F} p q(e u:state 64 F)target:
code e=Yi ->excludes_site YaFm YZF p=true ->YaFm target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 block_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma YhLB {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site YaFm YZF a && arena_check Yye a)xs=true ->
mapped e ->Y7 e ->YaFm p=true ->reached(YOi xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(YQC e(List.app xs[YO7])))Yd2=Some(ValWord key) /\
FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YcgB YO7 YC8 e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(YiD0 e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YcgB a(YOi rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(YP _ _ _ _ Run M)(YvL Yye YHz _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YQC;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem Yfvu {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YaFm p=true ->reached QG.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(Y3C start))Yd2=Some(ValWord key) /\
FLOOKUP(globals u)Yd2=Some(ValWord key) /\YaG(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Yf2(YOi Y5M))en p u)in Tail.
destruct(YcgB Yf2 _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(YhLB Y5M mid u p ltac:(vm_compute;reflexivity)(YP _ _ _ _ Mem M)(Yyi en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y3C,YQC;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qblo.

Module Qnz.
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
Import QcF Qw0 QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import QcM QaK.
Definition YbUp:=outside_names(map strlit["execute_block";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Definition Ya5v(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "op_dispatch")|_=>false end.
Example dispatch_after_init_checked:
forallb(cut_entry Yd6 Ya5v YbUp)(functions guestAst)=true /\
Ye0 Yd6 Ya5v YbUp QG.entry_call=true /\
Ye0 Yd6 Ya5v YbUp Yz=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Y3B input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->Yedp s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yb1f input ctxt s0 k st D Reach)as(bs & ws & B & W & Room).
pose proof(YN _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yam _ _ workspace_table_checked Yec st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qnz.

Module Qawa.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qan Qab.
Import Qdo Qats Qdq.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import alignment.
Import Qblo Q6C QacC QR6 Qnz QaK Qw0 QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yedq {F}(s:state 64 F):=exists bs key,aligned 3 key /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)Yd2=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem Ylj0 {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
Yedq t.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in *.
destruct(YgP _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u & last & Path & At & _ & Whole).
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(A:reached QG.entry_call start(Yk2(strlit "bs")80)u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(Yfvu start u(Yk2(strlit "bs")80)M Base eq_refl A)as(ws & BaseW & AlW & _ & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaB(Yk2(strlit "bs")80)YAa u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(Yr6 u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YrI _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact AlW|];split;[rewrite Gl,(Yao _ _(proj1 block_pointer_after_init) (YAa,mid) (proj1(YP _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (YAa,mid)(proj1(YP _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.

Theorem Ygau input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->Yedq st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ylj0 start _ _ _ M(Yad _ _ _ D)E Run).
Qed.

Theorem YJf input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->Yedq s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(Yc9 Yd6 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ygau input ctxt s0 k st D Reach)as(bs & ws & Al & B & W & Room).
pose proof(YN _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact Al|];split;[rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yam _ _(proj1(proj2(proj2 evm_startup_checks)))Yec st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qawa.

Module QFB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.
Import QxC QGT Qgr Qbb QaT QaA QaO Qas.
Import QzQ Qby Qa6 QdL QbY QnW Qff QaL Qee Qan Qbe.
Import QQH QbSv Q17 Qc1 Qu7 Qbn.
Import QaDp Qawa QaBA QEK Qy3 Qax Qah Qba Q6C QgM QNK QaK Qqa QacC QR6 Qau Qab.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.

 
Lemma YR5 {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:
88<=w2n kb ->w2n kb+128<=w2n bs ->Ygfj a bs pl rows n bo arr tx log builder msg fence first kb.
Proof.
intros Lo Ord hp old fresh warm Lay c Cell.
pose proof Lay as(_ & _ & _ & BsTx & TxFence & Fence & Msg & _ & _ & _ & _ & _ & _ & (Items & _) & _).
destruct Cell as[B|[T|[Mm|(r & b & len & In & Seg & W)]]];unfold YA in *;try(right;lia).
destruct(Items r In)as(_ & Apart).
assert(Own:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;split;reflexivity. }
pose proof(Apart _ _ _ _ Own Seg)as Sa;unfold YS in Sa.
change(w2n(n2w 88:word 64))with 88 in Sa;destruct Sa as[Sa|Sa];[right|left];lia.
Qed.
 
End QFB.

Module QHK.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaA QY QT QU QQ Qgr Qapo Qaf3 QaG QPs QN Qaq Qar QaO Qsz Qad Qa4 Qcd Qae.

Open Scope N_scope.

Definition YLE {F}(s:state 64 F)hp row key:=
YIV(Yv row)(array_order(table_arrays_at row))
(YcT(table_arrays_at row))key hp(Yas row) \/YbN3 s hp row key.

Theorem Yb9U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec row hp key value ret:
let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in
let owns:=YR bs pl rows n bo arr tx log builder fence first in
R s ->List.In spec(owner_rows owner) ->
Yj s(owner_record owner bs tx msg)(record_offset spec)=Word(Yv row) ->
YaM s hp row ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YLE s hp row key ->
mapped s ->Ya s(strlit "t")(Yv row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\
Yv target=Yv row /\Yas target=Yas row /\YaM t stop target /\
R t /\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros R owns Layout Member Field Linked Ptr Align Limit[Separated|Resident]Map T K V Run.
- exact(YbO5 s t bs pl rows n bo arr tx log builder msg fence first
owner spec row hp key value ret Layout Member Field Linked Ptr Align Limit Separated Map T K V Run).
- destruct(YgZZ false s t bs pl rows n bo arr tx log builder msg fence first
owner spec row hp key value ret Layout Member Field Linked Ptr Align Limit Resident Map T K V Run)
as(stop & target & Next & Span & _ & Address & Size & New & Tables & Keep).
exists stop,target;exact(conj Next(conj Span(conj Address(conj Size(conj New(conj Tables Keep)))))).
Qed.
End QHK.

Module Q6q.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qab Qbtv Qa0 Qgn Q4V Qa5i QbFW QbNo QWX QbA QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QY Qad Qak QdG QoZ Qnr Qfi QcE Qap Qay QaH QaY Qbeb QatI QsH Q9h QNH.
Import QbR4 Qcd QeE QbR5 QbNr Qjo Qar Qbf Qe0 QaZz QmG Qac.
Import Qb2a QzM QaG Qaq Qa4 QZ Qc9 QcV QAR.
Definition Ybib(m:YxR)child:=
52+8268*YbS5 m child 168 264+19788*YbS5 m child 176 272.
Theorem Ycwl {F}(s t:state 64 F)child hp account storage ret k:
mapped s ->Ya s(strlit "child")child ->w2n hp<=w2n child ->w2n child+280<=dimword 64 ->
Yv account=Y8(memory s)child 168 ->Yv storage=Y8(memory s)child 176 ->
Yas account=20 ->Yas storage=52 ->YaM s hp account ->YaM s hp storage ->
Yat(YV storage)account ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_rollback_child_access)s=Some k ->
k<=Ybib(memory s)child /\YaM t hp account /\YaM t hp storage /\Yva(fun addr=>YCM account addr \/YCM storage addr)(memory s)(memory t).
Proof.
intros M Ch Floor Room Ac St A20 S52 AR SR Away Run W.
destruct(Yax6(YT1 168 264)_ s t ret k(YlT(YT1 168 264)eq_refl)Run W)
as(mid & j & h & A & J & Rest & H & ->).
destruct(Yax6(YT1 176 272)_ mid t ret h(YlT(YT1 176 272)eq_refl)Rest H)
as(last & l & i & B & L & End & I & ->).
destruct(Yc2z s mid child 168 264 hp account 8234 j M Ch Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc & AM & Write & AC).
pose proof(proj1(evaluate_invariants _ _ _ _ A))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))as Byte.
pose proof(YbR0 s mid hp account storage SR Away Dom Byte Write)as SM.
assert(Child:Ya mid(strlit "child")child)by(unfold Ya;rewrite Loc;exact Ch).
assert(High:forall a,w2n hp<=w2n a ->memory mid a=memory s a).
{ intros a Above;apply Write;intros(b & len & Seg & Lo & Hi);destruct AR as((Base & Width & Wide & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);lia. }
assert(Slots:forall f,f=176 \/f=272 ->Y8(memory mid)child f=Y8(memory s)child f).
{ intros f Fld;unfold Y8;rewrite High;[reflexivity|rewrite Yq by(destruct Fld as[->| ->];lia);lia]. }
assert(StM:Yv storage=Y8(memory mid)child 176)by(rewrite Slots by auto;exact St).
destruct(Yc2z mid last child 176 272 hp storage 19754 l(YP _ _ _ _ A M)Child StM SM ltac:(rewrite S52;reflexivity)ltac:(rewrite S52;vm_compute;reflexivity)B L)as(_ & SL & Write2 & SC).
assert(Count:Y8(memory mid)(Yv storage)24=Y8(memory s)(Yv storage)24).
{ unfold Y8;f_equal;apply Write;apply(YazG account(Yv storage)88).
- intros c n d len[-> ->]Seg;apply(Away _ _ _ _(or_introl(conj eq_refl eq_refl))Seg).
- destruct SR as((_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & free & Layout & _) & _).
destruct Layout as((Lo & NR & OR) & _);unfold YA;rewrite Yq by(pose proof(w2n_lt(array_nodes(table_arrays_at storage)));lia);lia. }
assert(Delta:YbS5(memory mid)child 176 272=YbS5(memory s)child 176 272).
{ unfold YbS5;rewrite <-StM,<-St,Count,Slots by auto;reflexivity. }
pose proof(YbR0 mid last hp storage account AM(YCx _ _ Away)(proj1(evaluate_invariants _ _ _ _ B))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B))))Write2)as AL.
rewrite Ybn in I;injection I as <-.
split.
- change(1+(j+(1+(l+2)))<=Ybib(memory s)child);unfold Ybib;rewrite Delta in SC;lia.
- rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate].
split;[apply(Yhs last _ hp account);[reflexivity|reflexivity|reflexivity|exact AL]|split;[apply(Yhs last _ hp storage);[reflexivity|reflexivity|reflexivity|exact SL]|intros addr Outside;change(memory last addr=memory s addr);rewrite Write2 by tauto;apply Write;tauto]].
Qed.
End Q6q.

Module Qcr3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Import QLr QbfA QaAL Qavi.
Import QayJ.
Import QayK QbkZ.
Import Q80 QbWN QatI Qav.
Import Qb19 Qbeb QoZ QY QbA QdG.
Definition Yb9x(m:YCi)child Ywq saved_slot passes depth owned:=
let tab:=Y8 m child Ywq in let saved:=Y8 m child saved_slot in
framed_rollback_run passes depth m tab saved owned.
Theorem Yf02 {F}(s t:state 64 F)child ti ni passes depth owned:
mapped s ->Ya s(strlit "child")child ->Yb9x(memory s)child ti ni passes depth owned=true ->
evaluate(YT1 ti ni,s)=(None,t) ->
locals t=locals s /\(forall cell,owned cell=false ->memory t cell=memory s cell) /\
exists k,source_work YI(YT1 ti ni)s=Some k /\ k<=9+YbOJ passes.
Proof.
intros Map Child Checked E;pose proof(proj1 Map)as C.
set(tab:=Y8(memory s)child ti);set(saved:=Y8(memory s)child ni).
assert(T:Yj s child ti=Word tab)by apply loaded_word.
assert(N:Yj s child ni=Word saved)by apply loaded_word.
unfold YT1 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try discriminate E.
cbn[extra.OPT_MMAP]in A.
destruct(eval s(Ykx ti))as[table_value|]eqn:Tv in A;try discriminate A.
destruct(eval s(Ykx ni))as[saved_value|]eqn:Nv in A;try discriminate A;injection A as <-.
assert(get:forall i w v,Yj s child i=panSem.Word w -> eval s(Ykx i)=Some v -> v=ValWord w).
{ intros i w v Cell Read;change(eval s(panLang.Load One(QU.increment(strlit "child") (n2w i)))=Some v)in Read;cbn[eval]in Read;rewrite(Ybc s _ _(n2w i)Child)in Read.
cbn[ValWord is_wf_shape mem_load mem_load_f]in Read;destruct(classical_dec _)in Read;try discriminate Read.
unfold Yj in Cell;rewrite Cell in Read;injection Read as <-;reflexivity. }
pose proof(get _ _ _ T Tv)as ->;pose proof(get _ _ _ N Nv)as ->.
assert(Fn:FLOOKUP Yi(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(Yh guestFn_htab_truncate,One)))by(vm_compute;reflexivity).
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;try discriminate E.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(clock s=?0)eqn:Clock in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
lazymatch type of E with context[evaluate(?p,entry)]=>destruct(evaluate(p,entry))as[[r|]u]eqn:B in E end;try discriminate E.
destruct r;try discriminate E;destruct(negb _)in E;try discriminate E;injection E as <-.
destruct(YaQ YI(Yh guestFn_htab_truncate)entry)as(k & Work).
destruct(YiQY entry u tab saved passes depth owned v k Map eq_refl eq_refl Checked B Work)as(Paid & Frame).
split;[reflexivity|split;[exact Frame|exists(9+k);split;[|lia]]].
rewrite Ybn;unfold YT1;cbn[work_layer];unfold Yi4;cbn[extra.OPT_MMAP];rewrite Tv,Nv;cbn[option.OPTION_BIND Basics.compose];rewrite L,Clock;fold entry;rewrite B.
change(Ylp 9(Yto(source_work YI(Yh guestFn_htab_truncate)entry)(Some 0))=Some(9+k)).
rewrite Work;change(Some(9+(k+0))=Some(9+k));rewrite N.add_0_r;reflexivity.
Qed.
End Qcr3.

Module QcEU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Import QLr QbfA QaAL Qavi.
Import QayJ.
Import QayK QbkZ.
Import Q80 QbWN QatI Qav.
Import Qb19 Qbeb QoZ QY QbA QdG.
Import Qcr3.
Definition YfDe a b:=22+YbOJ a+YbOJ b.
Lemma YfGf {F}(s u:state 64 F)p q a b:evaluate(p,s)=(None,u) ->
source_work YI p s=Some a ->source_work YI q u=Some b ->
source_work YI(Seq p q)s=Some(1+(a+b)).
Proof. intros Run A B;rewrite Ybn;cbn[work_layer];rewrite Run,<-!Ybn,A,B;reflexivity. Qed.
Theorem YiQI {F}(s t:state 64 F)child a da b db account storage ret:
mapped s ->Ya s(strlit "child")child ->Yb9x(memory s)child 168 264 a da account=true ->
(forall m:YCi,(forall cell,account cell=false ->m cell=memory s cell) ->
Yb9x m child 176 272 b db storage=true) ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
(exists k,source_work YI(Yh guestFn_rollback_child_access)s=Some k /\ k<=YfDe a b) /\
forall cell,account cell=false ->storage cell=false ->memory t cell=memory s cell.
Proof.
intros Map Ch A B E;set(tail:=Seq(YT1 176 272)(panLang.Return(panLang.Const(n2w 0)))).
destruct(Ydl(YT1 168 264)tail s t ret(YlT(YT1 168 264)eq_refl)E)as(u & Acc & Next).
destruct(Yf02 s u child 168 264 a da account Map Ch A Acc)as(Loc & Frame & k1 & W1 & P1).
assert(Ch':Ya u(strlit "child")child)by(unfold Ya;rewrite Loc;exact Ch).
destruct(Ydl(YT1 176 272)(panLang.Return(panLang.Const(n2w 0)))u t ret(YlT(YT1 176 272)eq_refl)Next)as(v & Stor & End).
destruct(Yf02 u v child 176 272 b db storage(YP _ _ _ _ Acc Map)Ch' (B _ Frame)Stor)as(_ & Frame' & k2 & W2 & P2).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
split.
- exists(1+(k1+(1+(k2+2))));split.
+ change(source_work YI(Seq(YT1 168 264)tail)s=Some(1+(k1+(1+(k2+2)))));apply(YfGf s u _ _ _ _ Acc W1).
apply(YfGf u v _ _ _ _ Stor W2);rewrite Ybn;reflexivity.
+ unfold YfDe;lia.
- intros cell Ac St;change(memory v cell=memory s cell);rewrite Frame' by exact St;exact(Frame cell Ac).
Qed.
Lemma YlGi m child account:
let tab:=Y8 m child 176 in let saved:=Y8 m child 272 in
account(child+n2w 176)%w=false ->account(child+n2w 272)%w=false ->account(tab+n2w 24)%w=false ->
w2n(Y8 m tab 24)<=w2n saved ->
forall m':YCi,(forall cell,account cell=false ->m' cell=m cell) ->
Yb9x m' child 176 272 O O(fun _=>false)=true.
Proof.
intros tab saved AT AS AC Range other Frame;unfold Yb9x;cbn[framed_rollback_run].
assert(T:Y8 other child 176=tab)by(unfold tab,Y8;rewrite Frame by exact AT;reflexivity).
assert(Sv:Y8 other child 272=saved)by(unfold saved,Y8;rewrite Frame by exact AS;reflexivity).
assert(C:Y8 other tab 24=Y8 m tab 24)by(unfold Y8;rewrite Frame by exact AC;reflexivity).
rewrite T,Sv,C;apply N.leb_le in Range;rewrite Range;reflexivity.
Qed.
End QcEU.

Module QAo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Import QLr QbfA QaAL Qavi.
Import QayJ.
Import QayK QbkZ.
Import Q80 QbWN QatI Qav.
Import Qb19 Qbeb QoZ QY QbA QdG.
Import Qcr3.
Import QcEU Qa2 Qah Qqk.
Definition YHl(m:YCi)child ti ni :=
w2n(Y8 m(Y8 m child ti)24)<=w2n(Y8 m child ni).
Lemma YlFa m child ti ni :
YHl m child ti ni -> Yb9x m child ti ni O O(fun _=>false)=true.
Proof.
unfold YHl,Yb9x;cbn[framed_rollback_run].
intro H;apply N.leb_le in H;now rewrite H.
Qed.
Lemma YdTo {F}(s t:state 64 F)r key:
code s=Yi ->evaluate(Yht,s)=(r,t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
apply(YbD key _(Ybw key 12)Yht).
vm_compute;reflexivity.
Qed.
Theorem YddJ {F}(s t:state 64 F)child ret:
mapped s ->Ya s(strlit "child")child ->
YHl(memory s)child 168 264 ->YHl(memory s)child 176 272 ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->
(exists k,source_work YI(Yh guestFn_rollback_child_access)s=Some k /\ k<=52) /\
(forall cell,memory t cell=memory s cell).
Proof.
intros M Ch Ac St E.
destruct(YiQI s t child O O O O(fun _=>false)(fun _=>false)ret M Ch
(YlFa _ _ _ _ Ac)
(YlGi _ _(fun _=>false)eq_refl eq_refl eq_refl St)E)as(Work & Frame).
split;[exact Work|intro cell;exact(Frame cell eq_refl eq_refl)].
Qed.

Import Qnr.
Theorem YcEz {F}(s t:state 64 F)child k:
mapped s ->Ya s(strlit "child")child ->
YHl(memory s)child 168 264 ->YHl(memory s)child 176 272 ->
evaluate(Yht,s)=(None,t) ->source_work YI Yht s=Some k ->
k<=54 /\ (forall cell,memory t cell=memory s cell) /\
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ch Ac St E W.
destruct(YBG _ _ _ _ _ E W)as(vs & body & ls & sh & rv & z & j & A & L & Run & J & -> & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YddJ entry z child rv M eq_refl Ac St Run)as((g & G & Bound) & Frame)end.
lazymatch type of G with ?expr=Some g=>change(expr=Some j)in J end;rewrite J in G;injection G as <-.
split;[change(2+j<=54);lia|split;[exact Frame|intro key;exact(YdTo _ _ _ key(proj1 M)E)]].
Qed.

Import Qm4 Ql3 QaE QiG QaF.
Theorem YlFb {F}(s t:state 64 F)child ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Ya s(strlit "child")child ->
YHl(memory s)child 168 264 ->YHl(memory s)child 176 272 ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yht,s)=(None,t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch Ac St((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix)E.
destruct(YaQ YI Yht s)as(k & W).
destruct(YcEz s t child k M Ch Ac St E W)as(_ & Cells & Keys).
split.
- split;[unfold YD;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;unfold Yj in *;rewrite !Cells,!Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(YQG s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);auto.
Qed.
End QAo.

Module Qaij.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qab Qbtv Qa0 Qgn Q4V Qa5i QbFW QbNo QWX QbA QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QY Qad Qak QdG QoZ Qnr Qfi QcE Qap Qay QaH QaY Qbeb QatI QsH Q9h QNH.
Import QbR4 Qcd QeE QbR5 QbNr Qjo Qar Qbf Qe0 QaZz QmG Qac.
Import Qb2a QzM QaG Qaq Qa4 QZ Qc9 QcV QAR.
Import Q6q Qqk QAo Qcf QaE QdX.
Import finite_map.
Lemma Ydms {F}(s t:state 64 F)child hp account storage k:
mapped s ->Ya s(strlit "child")child ->w2n hp<=w2n child ->w2n child+280<=dimword 64 ->
Yv account=Y8(memory s)child 168 ->Yv storage=Y8(memory s)child 176 ->
Yas account=20 ->Yas storage=52 ->YaM s hp account ->YaM s hp storage ->
Yat(YV storage)account ->evaluate(Yht,s)=(None,t) ->source_work YI Yht s=Some k ->
k<=2+Ybib(memory s)child /\YaM t hp account /\YaM t hp storage /\
Yva(fun a=>YCM account a \/YCM storage a)(memory s)(memory t).
Proof.
intros M Ch Floor Room Ac St A20 S52 AR SR Away E W.
destruct(YBG _ _ _ _ _ E W)as(vs & body & ls & sh & rv & z & j & A & L & Run & J & -> & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Ycwl en z child hp account storage rv j M eq_refl Floor Room Ac St A20 S52(Yhs s en hp account eq_refl eq_refl eq_refl AR) (Yhs s en hp storage eq_refl eq_refl eq_refl SR)Away Run J)as(Price & AT & ST & Write)end.
change(j<=Ybib(memory s)child)in Price.
split;[change(2+j<=2+Ybib(memory s)child);lia|].
split;[apply(Yhs z _ hp _);[reflexivity|reflexivity|reflexivity|exact AT]|split;[apply(Yhs z _ hp _);[reflexivity|reflexivity|reflexivity|exact ST]|exact Write]].
Qed.
Lemma Yay8 {F}(s:state 64 F)hp row:
YaM s hp row ->forall a,YCM row a ->w2n a+8<=w2n hp.
Proof.
intros((Base & Width & Wide & Rep) & _)a(b & len & Seg & Lo & Hi).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Bound);lia.
Qed.
End Qaij.

Module QbjD.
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
Import Qjo QaG Qbf Qk2 Qe0 QaL.
Import QzM QbR5 QeE Qcd Q6q Qqk Qay QaH.
Lemma Yixi rows r q:
List.NoDup(map Yv rows) ->List.In r rows ->List.In q rows ->r<>q ->Yv r<>Yv q.
Proof.
induction rows as[|x xs IH];intros Unique R Q Ne Eq;[contradiction|].
inversion Unique as[|? ? Fresh Tail];subst.
destruct R as[<-|R],Q as[Q|Q].
- congruence.
- apply Fresh;rewrite Eq;now apply in_map.
- subst q;apply Fresh;rewrite <-Eq;now apply in_map.
- exact(IH Tail R Q Ne Eq).
Qed.
Theorem YgXZ {F}(s t:state 64 F)hp owns rows account storage:
YcS s hp owns rows ->List.NoDup(map Yv rows) ->
List.In account rows ->List.In storage rows ->
memaddrs t=memaddrs s ->be t=be s ->
Yva(fun a=>YCM account a \/YCM storage a)(memory s)(memory t) ->
YaM t hp account ->YaM t hp storage ->
YcS t hp owns rows /\forall b n a,owns b n ->YA b n a ->memory t a=memory s a.
Proof.
intros(Ready & Pairs)Unique A S Dom Byte Write AT ST.
assert(Outside:forall r q,List.In r rows ->List.In q rows ->r<>q ->
forall b n addr,YV q b n ->YA b n addr ->~YCM r addr).
{ intros r q R Q Diff b n addr Seg Cell;apply(YazG r b n addr);[|exact Cell].
intros c k d l[-> ->]D;exact(Pairs r q R Q(Yixi rows r q Unique R Q Diff)b n d l Seg D). }
split.
- split;[|exact Pairs];intros q Q;destruct(Ready q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
destruct(classical_dec(q=account))as[->|NA];[exact(proj1 AT)|].
destruct(classical_dec(q=storage))as[->|NS];[exact(proj1 ST)|].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Write;intros[W|W];[exact(Outside account q A Q ltac:(congruence)b n a Seg Cell W)|exact(Outside storage q S Q ltac:(congruence)b n a Seg Cell W)].
- intros b n a Owned Cell;apply Write;intros[W|W].
+ revert W;apply(YazG account b n a);[intros c k d l[-> ->]D;exact(proj2(Ready account A)b n d l Owned D)|exact Cell].
+ revert W;apply(YazG storage b n a);[intros c k d l[-> ->]D;exact(proj2(Ready storage S)b n d l Owned D)|exact Cell].
Qed.
End QbjD.

Module QakC.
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
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Import Qbo Qm4 QaE.
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Lemma YaGM(cold warm:list table_instance)r q:
List.NoDup(map Yv(cold++warm)) ->List.In r cold ->List.In q warm ->Yv r<>Yv q.
Proof.
induction cold as[|x xs IH];intros ND R Q Eq;[contradiction|].
inversion ND as[|? ? Fresh Tail];subst.
destruct R as[<-|R];[apply Fresh;rewrite Eq;apply in_map;apply in_or_app;auto|exact(IH Tail R Q Eq)].
Qed.
Definition YFq {F}(s:state 64 F)(bs tx msg fence first hp:word 64)old fresh warm(owns:word 64->N->Prop):=
Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
w2n bs+80<=w2n tx /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n hp /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\
YcS s hp owns((old++fresh)++warm) /\List.NoDup(map Yv((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Theorem YgX4 {F}(s t:state 64 F)bs tx msg fence first hp old fresh account storage owns:
YFq s bs tx msg fence first hp old fresh[account;storage]owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
Yva(fun a=>YCM account a \/YCM storage a)(memory s)(memory t) ->
YaM t hp account ->YaM t hp storage ->
YFq t bs tx msg fence first hp old fresh[account;storage]owns /\
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
Proof.
intros(H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)BsR TxR MsgR Keys Dom Byte Writes AT ST.

assert(A:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;now left).
assert(S:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;right;now left).
destruct(YgXZ s t hp owns _ account storage Group Unique A S Dom Byte Writes AT ST)as(Kept & W).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Keys;exact H).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Yne s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }

split.
- split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(Keys(strlit "bs"));exact Bs|split;[rewrite(Keys(strlit "ts"));exact Ts|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
* split.
-- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
-- exact(conj Kept(conj Unique Bounds)).
- intros a[B|[T|[Msg|(q & b & len & Q & Seg & Cell)]]].
+ exact(proj2 Bframe a B).
+ exact(proj2 Tframe a T).
+ exact(proj2 Mframe a Msg).
+ assert(I:List.In q((old++fresh)++[account;storage]))by(apply in_or_app;auto).
assert(Sep:forall r,List.In r[account;storage] ->~YCM r a).
{ intros r R;apply(YazG r b len a);[|exact Cell].
intros c k d l[-> ->]D;apply(proj2 Group r q);try assumption.
- apply in_or_app;auto.
- intros Eq;exact(YaGM _ _ q r Unique Q R(eq_sym Eq)).
}
apply Writes;intros[In|In];[exact(Sep account(or_introl eq_refl)In)|exact(Sep storage(or_intror(or_introl eq_refl))In)].
Qed.

Theorem YgX2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh[account;storage] ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
Yva(fun a=>YCM account a \/YCM storage a)(memory s)(memory t) ->
YaM t hp account ->YaM t hp storage ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first hp old fresh[account;storage] /\
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a).
Proof.
intros Layout;refine(YgX4 s t bs tx msg fence first hp old fresh account storage
(YR bs pl rows n bo arr tx log builder fence first)Layout _ _ _).
- left;left;left;auto.
- left;right;auto.
- right;auto.
Qed.
End QakC.

Module QA6.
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
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc Ql2 QPs QxW QeE.
Import Qg6.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Import Qbo Qm4 QaE.
Import QdL QaL Qaq.
Import Qcq Qbb Qjo QaVX Qaij QbjD QzM QgW Qcj QAo Qqk Q6q.
Import QaH Qay Qcf Qap QakC QQd QbW.
Lemma YSu {F}(s:state 64 F)hp floor child msg old fresh warm account storage owns:
List.Forall2(YaP s msg)message_access_rows warm ->YcS s hp owns((old++fresh)++warm) ->
YeH s floor child account storage ->Ybf s child msg ->
warm=[account;storage] /\YaM s hp account /\YaM s hp storage.
Proof.
intros Warm Group(Ac & St & _ & _ & AR & SR & _) (A & S).
unfold message_access_rows in Warm;inversion Warm as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & _);change(Yj s msg 152=Word(Yv a))in WordA.
destruct BindB as((_ & WordB) & _);change(Yj s msg 160=Word(Yv b))in WordB.
assert(AddrA:Yv account=Yv a)by(rewrite Ac,A;change(theWord(Yj s msg 152)=Yv a);now rewrite WordA).
assert(AddrB:Yv storage=Yv b)by(rewrite St,S;change(theWord(Yj s msg 160)=Yv b);now rewrite WordB).
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Ya6 s floor hp account a(proj1 AR)RA AddrA).
destruct(Ya6 s floor hp storage b(proj1 SR)RB AddrB).
exact(conj eq_refl(conj(conj RA(proj2 AR))(conj RB(proj2 SR)))).
Qed.
Theorem YfBv {F}(s t:state 64 F)child floor account storage k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
mapped s ->Ya s(strlit "child")child ->YG child ->
YeH s floor child account storage ->Ybf s child msg ->
YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
evaluate(Yht,s)=(None,t) ->source_work YI Yht s=Some k ->
k<=2+Ybib(memory s)child /\YUE t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
(forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M Ch(Low & Roof & _)Access Links(Layout & ((_ & Cache & Idx) & Order))E W.
pose proof Layout as(H & Al & Hi & _ & _ & _ & Msg & Top & _ & _ & _ & _ & Warm & Gr & _).
destruct(YSu s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> & AR & SR).
destruct Access as(A & B & A20 & S52 & _ & _ & Away & _).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(Ydms s t child hp account storage k M Ch ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)A B A20 S52 AR SR Away E W)as(Price & AT & ST & Write).
pose proof(fun key=>YdTo s t None key(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
destruct(YgX2 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New & Keep).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite Keys;exact H).
destruct(YeiI s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh[account;storage]Layout H Ptr(N.le_refl _)Cache Idx Dom Byte Keep)as(Ct & It).
assert(Slots:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Fit;unfold Y8;rewrite Keep;[reflexivity|right;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
split;[exact Price|split].
- split;[exact New|split;[split;[exists hp,old,fresh,[account;storage];exact New|exact(conj Ct It)]|unfold ordered_message_handles in *;now rewrite !Slots by lia]].
- intros addr High;apply Write;intros[In|In];[apply(Yay8 s hp account AR)in In|apply(Yay8 s hp storage SR)in In];lia.
Qed.

Import QRe QR5.
Theorem YfBw {F}(s t:state 64 F)child floor account storage parent previous bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Ya s(strlit "child")child ->YG child ->YG parent ->
YeH s floor child account storage ->Ybf s child msg ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
YxA s parent bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yht,s)=(None,t) ->
Yd0 t parent previous bs pl rows n bo arr tx log builder msg fence first /\YxA t parent bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch Fc Fp Access Links(Stack & Handles)Valid E.
destruct(YaQ YI Yht s)as(k & W).
assert(Carry:forall hp old fresh warm,YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YUE t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
Ya0 t parent previous /\forall i,i<=232 ->Yj t parent i=Yj s parent i).
{ intros hp old fresh warm L;destruct(YfBv s t child floor account storage k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Ch Fc Access Links L E W)as(_ & New & Keep).
pose proof(proj1 L)as(_ & _ & Limit & _);change(w2n hp<=scratchStart)in Limit.
destruct Fp as(Low & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:forall i,i<=232 ->Yj t parent i=Yj s parent i).
{ intros i Small;unfold Yj;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact New|split;[|exact Fields]].
destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & top & Facts).
pose proof(fun key=>YdTo s t None key(proj1 M)E)as Keys.
split;[unfold YD;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
destruct Valid as[Zero|(hp & old & fresh & warm & dst & cap & L & Dst & Cap & Fit & Away)].
- destruct(YzW _ _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Carry _ _ _ _ L)as(New & St & Cells);split;[exact(conj St(proj2 New))|left;now rewrite(Cells 216 ltac:(lia))].
- destruct(Carry _ _ _ _ L)as(New & St & Cells);split;[exact(conj St(proj2 New))|right].
exists hp,old,fresh,warm,dst,cap;rewrite(Cells 144 ltac:(lia)),(Cells 216 ltac:(lia));exact(conj New(conj Dst(conj Cap(conj Fit Away)))).
Qed.
End QA6.

Module QIX.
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
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QYV Qbf QR4.
Import Qafc.
Theorem YcfI {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let cap:=YcT a in
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready & Shape)Heap Limit M T K V Run cell High.
assert(Apart:Ynz cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)).
{ apply(proj1(YeZ(fun b n=>b=cell /\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w[-> ->]Seg;right;destruct Ready as(Base & Width & Wide & Contents);pose proof(Ycu s hp _ _ _ _ Contents Base Wide c w Seg)as(_ & _ & End);lia. }
assert(Own:YA cell 8 cell)by(unfold YA;lia).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
- exact(YbF6 s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- destruct Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & Rep).
destruct slots as[|i rest].
+ destruct(YbJm s r pos frontier live tag root Row)as(Fresh & rt & l & g & (Routed & Journal) & Bound).
destruct Row as(Lay & Head & Pool & Bal & Nx & _);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YbMB s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier(Word value)key ret _(proj1 Nx)ltac:(lia)ltac:(lia)_ Heap _ Limit M T V K Width Run cell High).
* split;[exact Fresh|exists rt,l,g;auto].
* change(1<=array_half a)in Min;unfold cap,YcT;lia.
* change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+ exact(YkjJ s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row M T V K Width Run cell 8 cell Apart Own).
Qed.
End QIX.

Module QDy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qdl Qap QN Qav.

Open Scope N_scope.

Theorem YD8 {F}(s t:state 64 F)buf ret:
code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
ret=ValWord buf.
Proof.
intros Code Buf Fit Run.
pose proof(proj1(Yjn s t buf ret Code Buf Fit Run))as Names.
change(evaluate(Seq Yblq(Seq YbQV YcbT),s)=
(Some(panSem.Return ret),t))in Run.
destruct(Ydl _ _ _ _ _(YlT Yblq eq_refl)Run)
as(u & First & Tail).
destruct(Ydl _ _ _ _ _(YlT YbQV eq_refl)Tail)
as(v & Second & End).
unfold YcbT in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End.
destruct(FLOOKUP(globals v)(strlit "sk_buf"))as[value|]eqn:Read in End;[|discriminate End].
destruct(_<=?_)in End;[|discriminate End].
injection End as <- <-;change(globals v=globals s)in Names.
rewrite Names,Buf in Read;now injection Read.
Qed.
End QDy.

Module Qt5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import Ql2 QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qar Qbf Qsz QrC Qbc QxD Qcd Qaq QbC QsA Qac.
Local Opaque Yi guestAst evaluate.
Lemma YJT:FLOOKUP Yi(strlit "is_warm_storage_key")=Some(params(strlit "is_warm_storage_key"),(Yh guestFn_is_warm_storage_key,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YDB:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.


Lemma YkMi {F}(s t:state 64 F)k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->
memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as _ <-;repeat split;reflexivity.
Qed.
 
Theorem YKH {F}(c z:state 64 F)v kaddr:code c=Yi ->FLOOKUP(globals c)sk_key=Some(ValWord kaddr) ->w2n kaddr+52<=dimword 64 ->
evaluate(Yh guestFn_is_warm_storage_key,c)=(Some(panSem.Return v),z) ->
globals z=globals c /\memaddrs z=memaddrs c /\be z=be c /\code z=Yi /\
(forall a,w2n a+8<=w2n kaddr \/w2n kaddr+52<=w2n a ->memory z a=memory c a) /\
(forall bs pl rows n bo arr tx log builder msg fence first,kaddr=YE bs ->Yah bs tx ->
Yak c bs pl rows n bo arr tx log builder msg fence first ->Yak z bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros C Sk Fit E;cbn[Yh guestFn_is_warm_storage_key body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
unfold lookup_code in L1;rewrite C,YDB in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
destruct(Yjn c1 z1 kaddr v1 C Sk Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs2 & b2 & ls2 & rt2 & v2 & z2 & u2 & _ & L2 & Run2 & Tail2 & ->).
assert(C1':code(set_var(strlit "k")v1(set_locals(locals c)z1))=Yi)by exact C1.
rewrite C1' in L2.
pose proof(YbP 8(strlit "htab_has")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 L2(set_locals ls2(dec_clock(set_var(strlit "k")v1(set_locals(locals c)z1))))z2 _ C1 Run2)as Data;injection Data as M2 G2.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
destruct(YkMi _ _ _ _ Tail2)as(Mu & Gu & Du & Bu & Cu).
cbn[set_var set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
unfold YcP;cbn[set_locals globals memaddrs be code memory].
assert(Mz:forall a,w2n a+8<=w2n kaddr \/w2n kaddr+52<=w2n a ->memory u2 a=memory c a).
{ intros a Out;rewrite Mu,M2;exact(U1 a Out). }
split;[rewrite Gu,G2;exact G1|split;[rewrite Du,D2;exact D1|split;[rewrite Bu,B2;exact B1|split;[rewrite Cu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)C1)|split;[exact Mz|]]]]].
intros bs pl rows n bo arr tx log builder msg fence first -> Order Rc.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc1 Run1)as Rz1.
refine(Yhy z1 _ _ _ _ _ _ _ _ _ _ _ _ _ Rz1 _ _ _ _).
- cbn[set_locals memory];rewrite Mu;exact M2.
- cbn[set_locals globals];rewrite Gu;exact G2.
- cbn[set_locals memaddrs];rewrite Du;exact D2.
- cbn[set_locals be];rewrite Bu;exact B2.
Qed.

Lemma seq_none {F}(s t:state 64 F)a b:evaluate(Seq a b,s)=(None,t) ->exists m,evaluate(a,s)=(None,m) /\evaluate(b,m)=(None,t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]m]eqn:Ea;[discriminate E|exists m;auto].
Qed.
Lemma if_none {F}(s t:state 64 F)g a b:evaluate(If g a b,s)=(None,t) ->evaluate(a,s)=(None,t) \/evaluate(b,s)=(None,t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _);auto.
Qed.
Lemma YaHK:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yv5:FLOOKUP Yi(strlit "warm_storage_key")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_warm_storage_key,One)).
Proof. vm_compute;reflexivity. Qed.
Example sk_setter_check:call_global_check sk_key(preserves_key sk_key 8)(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma seq_call_ret {F}(s t:state 64 F)f args q v:evaluate(Seq(panLang.Call(Some(None,None))f args)q,s)=(Some(panSem.Return v),t) ->
exists m,evaluate(panLang.Call(Some(None,None))f args,s)=(None,m) /\evaluate(q,m)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(None,None))f args,s))as[[r|]m]eqn:Ea.
- injection E as -> _;destruct(YbI _ _ s m _ Ea Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q.
- exists m;auto.
Qed.
Lemma YbjZ {F}(s t:state 64 F)w v:evaluate(panLang.Return(Const w),s)=(Some(panSem.Return v),t) ->
memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
injection E as _ <-;repeat split;reflexivity.
Qed.
Lemma Yav3 {F}(u:state 64 F)ev kv vs p ls rt:code u=Yi ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(locals u)(strlit "k")=Some(ValWord kv) ->
extra.OPT_MMAP(eval u)[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 176)]);Var Local(strlit "k");Const(n2w 1)]=Some vs ->
lookup_code(code u)(strlit "htab_set")vs=Some(p,(ls,rt)) ->
exists tab,p=Yh guestFn_htab_set /\Yj u ev 176=Word tab /\
Ya(set_locals ls(dec_clock u))(strlit "t")tab /\Ya(set_locals ls(dec_clock u))(strlit "key")kv /\
Ya(set_locals ls(dec_clock u))(strlit "value")(n2w 1).
Proof.
intros C Ev Kl Args Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 176)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad & A & ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Ev in A;cbn in A;injection A as <-.
cbn[eval extra.OPT_MMAP]in Args;rewrite Kl in Args;cbn in Args;injection Args as <-.
assert(Ad:(ev+(n2w 176+n2w 0))%w=(ev+n2w 176)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(ev+n2w 176)%w)as[tw]eqn:Mt.
unfold lookup_code in Lk;rewrite C,YaHK in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
exists tw;split;[reflexivity|split;[unfold Yj;exact Mt|]].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];split;[|split];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x /\Yak x bs pl rows n bo arr tx log builder msg fence first /\
(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) /\Ybf x ev msg.
Hypotheses(M:mapped h)(Rh:Yak h bs pl rows n bo arr tx log builder msg fence first)
(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:YG ev)(Links:Ybf h ev msg)
(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs)
(Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)))(Order:Yah bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):Ybf x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->Ybf y ev msg.
Proof.
intros(L1 & L2)K;unfold Ybf,Y8 in *.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)),
(K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
 
Lemma link_bounds a:link_cell a ->w2n tx<=w2n a /\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite YD0 in Hy.
intros[->|[->|[->| ->]]];rewrite Yq by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):Yak x bs pl rows n bo arr tx log builder msg fence first ->
rfq x bs pl rows n bo arr tx log builder msg fence first(YEn ev kb).
Proof. intros Rx;exact(YR7 x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(YR6 x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(YR5 x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
 
Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=Yi ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall a,~W a ->memory t a=memory x a) ->(forall a,YEn ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx & Rx & Gx & Lx)C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YaRn x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.


Lemma ev_off a k:k<=184 ->(YEn ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc]N1 N2 Q;subst a.
- destruct S as(S & _);pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_ & B);rewrite Yq in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
 
Definition cold(x:state 64 F):=exists fl a b,YeH x fl ev a b /\w2n fl<=w2n Yy /\
Yat(fun c l=>c=kb /\l=32)a /\Yat(fun c l=>c=kb /\l=32)b /\
w2n(YE bs)+59<=w2n(Y8(memory x)ev 176).
Lemma ev_high k:k<=184 ->w2n Yy<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(YsU ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite YD0,Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) ->
(forall a,link_cell a ->~W a) ->(forall a,W a ->w2n Yy<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl & a & b & (Pa & Pb & Wa & Wb & Ra & Rb & Ap & Ca & Cb) & Fl & Ka & Kb2 & Kk)D B Keep Lw Ww.
assert(L168:Y8(memory t)ev 168=Y8(memory x)ev 168)by(unfold Y8;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:Y8(memory t)ev 176=Y8(memory x)ev 176)by(unfold Y8;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,YaM x fl r ->Yat(fun c l=>c=kb /\l=32)r ->YaM t fl r).
{ intros r Row Sep;pose proof Row as((Base & Width & Wide & Contents) & _).
apply(Yed x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(Ycu x fl _ _ _ _ Contents Base Wide base len Seg)as(_ & _ & End).
unfold YA,YS in *;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|split;[exact Kb2|rewrite L176;exact Kk]]].
Qed.
 
Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z.
Proof.
intros(Mx & Rx & Gx & Lx)(fl & a & b & Car & _ & _ & _ & Older)E.
pose proof(proj1 Mx)as C.
pose proof Car as(_ & Pb0 & _ & Wb0 & _);rewrite<-Pb0 in Older.
destruct(YbI _ _ x z None E Logic.I)as(vs & p & ls & rt & v & u & _ & Lk & Run & _ & ->).
unfold lookup_code in Lk;rewrite C,Yv5 in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in *.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact(proj2 Gx).
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(_ & _ & Tb2).
assert(Key:YLE e hp b(YE bs)).
{ left;left;left;rewrite Wb0;lia. }
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
destruct(Yb9U e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(YE bs)(n2w 1)v2
Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as(stop & target & _ & _ & _ & _ & _ & Ru2 & Keep).
pose proof(YcfI e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(Yoy e u2 hp v2 Me Hp Al Lim Run2)as(Keys & _).
pose proof(YbD sk_key _(Ybw sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
assert(C2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(YbjZ _ _ _ _ Er)as(Mu & Gu & Du & Bu & Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq & oq & fq & wq & Hq & _ & LimH & _ & _ & FM & MF & FH & _).
pose proof(YsU ev Fr)as(EvHi & EvLo).
unfold YcP;cbn[set_locals].
match goal with |- sinv ?zz=>
assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;
assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;
set(zv:=zz)in * end.
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(Yhy u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+ rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+ rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(YE bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+ apply High;exact(ev_high 168 ltac:(lia)).
+ apply High;exact(ev_high 176 ltac:(lia)).
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YA;rewrite YD0 in LimH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YA;rewrite YD0 in LimH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[YJ]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
 
Theorem sload_calls(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YJ q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0 & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_op_sload body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[snc E0 Hc Hg|].
destruct(Yasw h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply Yl1 in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(Yh5 x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(Yhy x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply Yew in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(YbaI x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_ & Sa)Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia.
- intros a Wa;right;exact Wa. }
apply Yl1 in L;destruct L as[[E0 _]|(v4 & _ & _ & L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(Yh5 x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(Yhy x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply Yhi in L;destruct L as[[E0 _]|(b5 & ls5 & rt5 & v5 & z5 & En5 & Run5 & _ & _ & L)];[snc E0 Hc Hg|].
assert(C4:code x4=Yi)by exact(proj1(proj1 S4)).
pose proof(Qij.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 YJT)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(YE bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(YE bs)));destruct S4 as(_ & _ & Ga & _);exact(proj2 Ga). }
destruct(YKH(set_locals ls5(dec_clock x4))z5 v5(YE bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5 & D5 & B5 & C5 & M5 & R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(S5:sinv x5).
{ destruct S4 as(Ma & Ra & Ga & La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(Yhy z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order
(Yhy x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(YE bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T & _);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma & Ra & Ga & La);destruct Q4 as(fl & a & b & Car & Fl & Ka & Kb2 & Kk).
destruct(YaaA(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b
(Yhy x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)
(Yh5 x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5 & _).
assert(L176:Y8(memory z5)ev 176=Y8(memory x4)ev 176).
{ unfold Y8;f_equal;apply M5;right;destruct(link_bounds(ev+n2w 176)%w ltac:(right;left;reflexivity))as(T & _);destruct Order;lia. }
exists fl,a,b;split;[exact(Yh5 z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|split;[exact Kb2|change(w2n(YE bs)+59<=w2n(Y8(memory z5)ev 176));rewrite L176;exact Kk]]]. }
apply Yew in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[snc E0 Hc Hg| |].
{ apply YFo in L;destruct L as[[E0 _]|(w & _ & L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg.
- apply Yew in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(Ybcr x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E7)as(G7 & D7 & B7 & C7 & _ & M7).
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+ intros a Na;apply M7;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(Ybcr x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E)as(G6 & D6 & B6 & C6 & _ & M6).
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+ intros a Na;apply M6;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m & Em & Ew).
destruct(Ybcr x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))Em)as(Gm & Dm & Bm & Cm & _ & Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
apply(wsk_sinv m x6);[|exact Qm|exact Ew].
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+ intros a Na;apply Mm;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
apply Yhi in L;destruct L as[[E0 ->]|(b8 & ls8 & rt8 & v8 & z8 & _ & _ & _ & _ & L)];[exact S6|].
exfalso;destruct Hg as[->| ->];refine(YnX _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
 


End Sload.
End Qt5.

Module QLV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import Ql2 QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qar Qbf Qsz QrC Qbc QxD Qaq QbC QsA Qac.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qu7 Qx2 Qcd QlZ QZ Qas QBQ QBf Qr3 QaI QaT Qgr.
Local Opaque Yi guestAst evaluate.
 
Definition targ(q:prog 64):bool:=match q with panLang.Call _ _(Var Local k::_)=>bool_decide(k=strlit "t") |_=>false end.






 


 


 


 


 
End QLV.

Module QL3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import Ql2 QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qar Qbf Qsz QrC Qbc QxD Qaq QbC QsA Qac.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qu7 Qx2 Qcd QlZ QZ Qas QBQ QBf Qr3 QaI QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC.
Local Opaque Yi guestAst evaluate.


Lemma YkNd {F} ex(e:state 64 F)q y:lreach(panLang.Return ex)e q y ->q=panLang.Return ex.
Proof. induction 1 as[|p s q u R IH C];[reflexivity|subst;inversion C]. Qed.
Ltac nocall E0 Hc:=rewrite E0 in Hc;cbn[YJ]in Hc;destruct Hc.
 


Lemma restore_shape:Yh guestFn_state_restore=
Seq(While(Cmp asm.Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))journal_body)(panLang.Return(Const(n2w 0))).
Proof. vm_compute;reflexivity. Qed.
 
End QL3.

Module QqH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD Qaq QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 Qcd QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac Qge.
Import QdL QwO Qjo Ql2 QkQ Qar QaA QbC Qb5 Qbn QaG Qbf QaL.
Local Opaque Yi guestAst evaluate.
 
Definition YFn(owns:word 64->N->Prop)(items:list table_instance)(b:word 64)(n:N):=owns b n \/exists m,List.In m items /\YV m b n.
Lemma Yb2o {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YhQ bs tx msg((old++fresh)++warm)a ->
exists b len,YFn(YR bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\YA b len a.
Proof.
intros Lay Cell;pose proof Lay as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
destruct Cell as[Cb|[Ct|[Cm|(m & b & len & Im & Sg & Cc)]]].
- assert(O:YR bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;split;reflexivity).
destruct(Bounds _ _ O)as(L & N & E);exists bs,80;exact(conj(or_introl O)(conj L(conj N(conj E Cb)))).
- assert(O:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
destruct(Bounds _ _ O)as(L & N & E);exists tx,72;exact(conj(or_introl O)(conj L(conj N(conj E Ct)))).
- assert(O:YR bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ O)as(L & N & E);exists fence,(w2n first-w2n fence);split;[exact(or_introl O)|split;[exact L|split;[exact N|split;[exact E|]]]].
unfold YA in *;lia.
- pose proof(proj1(proj1 Gr m Im))as(L & W & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep L Wide b len Sg)as(Lb & Ln & Eb).
exists b,len;split;[right;exists m;exact(conj Im Sg)|exact(conj Lb(conj Ln(conj Eb Cc)))].
Qed.
 
Theorem YjeS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first r key rv(deleting:bool):
(forall hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ybb s hp r /\
Yat(YFn(YR bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r) ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->(deleting=false ->exists value,Ya s(strlit "value")value) ->
evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),s)=(Some(panSem.Return rv),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Sep(hp & old & fresh & warm & Lay)M T K V Run.
destruct(Sep hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct deleting.
- pose proof(Yu7 s t r hp rv Ready(proj1 M)T Run)as Writes.
assert(Ht:Yo t hp)by(unfold Yo in *;rewrite(QkQ.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Run);exact H).
exists hp,old,fresh,warm.
refine(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Ht Al(conj(N.le_refl _)Lim)
(QkQ.delete_global_read s t(strlit "bs")rv ltac:(cbn;tauto)(proj1 M)Run)
(QkQ.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Run)D B _).
intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(Yb2o s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YS,YA in *;lia.
- destruct(V eq_refl)as(value & Vv).
destruct(Yoy s t hp rv M H Al Lim Run)as(Names & top & Pt & Alt & Span).
exists top,old,fresh,warm.
refine(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Alt Span
(Names(strlit "bs")ltac:(cbn;tauto))(Names(strlit "ts")ltac:(cbn;tauto))D B _).
intros a La;apply(YF4 s t hp r key value rv a Ready H Lim M T K Vv Run).
destruct(Yb2o s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YeZ _ r)Apart b len Reg)Cc)))).
Qed.
End QqH.

Module QKl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD Qaq QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac Qge.
Import QdL QwO Qjo Ql2 QkQ Qar QaA QbC Qb5 Qbn QaG Qbf QaL.
Import QqH QaR QbW Qa9 Qcd.
Local Opaque Yi guestAst evaluate.
Lemma Yxw {F}(s:state 64 F)base rws hp hq:forall xs ys,List.Forall2(YaP s base)rws xs ->List.Forall2(YaP s base)rws ys ->
(forall x,List.In x xs ->Ybb s hp x) ->(forall y,List.In y ys ->Ybb s hq y) ->xs=ys.
Proof.
intros xs ys Fx;revert ys;induction Fx as[|row x rws' xs' Rx Fx IH];intros ys Fy Rdx Rdy;inversion Fy as[|row' y rws'' ys' Ry Fy' E1 E2];subst;[reflexivity|].
f_equal.
- destruct Rx as((_ & Sx) & _);destruct Ry as((_ & Sy) & _).
rewrite Sx in Sy;injection Sy as Ea.
exact(Ya6 s hp hq x y(Rdx x(or_introl eq_refl))(Rdy y(or_introl eq_refl))Ea).
- apply IH;[exact Fy'|intros x0 I;apply Rdx;right;exact I|intros y0 I;apply Rdy;right;exact I].
Qed.
 


 
End QKl.

Module QzN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD Qaq QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac Qge.
Import QdL QwO Qjo Ql2 QkQ Qar QaA QbC Qb5 Qbn QaG Qbf QaL.
Import QqH QaR QbW Qa9 Qcd.
Import QKl.
Local Opaque Yi guestAst evaluate.
 
Definition YtL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(inners:list table_instance):=
forall hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcS s hp(YR bs pl rows n bo arr tx log builder fence first)(inners++(old++fresh)++warm) /\
forall r m,List.In r inners ->List.In m((old++fresh)++warm) ->Yv r<>Yv m.
Theorem YBL {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r:
YtL s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
forall hp old fresh warm,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Ybb s hp r /\
Yat(YFn(YR bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r.
Proof.
intros Ext Ir hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Ir':List.In r(inners++(old++fresh)++warm))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gr r Ir')as(Ready & Own);split;[exact Ready|].
intros b len c k[Ob|(m & Im & Sm)]Sr;[exact(Own b len c k Ob Sr)|].
assert(Im':List.In m(inners++(old++fresh)++warm))by(apply in_or_app;right;exact Im).
exact(proj2 Gr r m Ir' Im'(Ne r m Ir Im)b len c k Sm Sr).
Qed.
 
Theorem YeA7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r key rv(deleting:bool):
YtL s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->(deleting=false ->exists value,Ya s(strlit "value")value) ->
evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),s)=(Some(panSem.Return rv),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Ext Ir Rs M T K V Run.
exact(YjeS s t bs pl rows n bo arr tx log builder msg fence first r key rv deleting
(YBL s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir)Rs M T K V Run).
Qed.
End QzN.

Module QJl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD Qaq QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac Qge.
Import QdL QwO Qjo Ql2 QkQ Qar QaA QbC Qb5 Qbn Qbf QaL.
Import QqH QaR QbW Qa9 Qcd.
Import QKl.
Import QzN QH4 Qbs Qah Qgt QaG.
Local Opaque Yi guestAst evaluate.
Lemma YjeE:forallb(fun key=>forallb(entry_ok key YQr)(functions guestAst) && keeps_key key YQr(Yh guestFn_htab_new))[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydqf {F}(s t:state 64 F)name k:List.In k[strlit "bs";strlit "ts"] ->mapped s ->
evaluate(Yb34 name,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I M Run.
destruct(YcW s t(Some name)_ _ Run)as(body & ls & sh & ret & u & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YjeE k I)as Check;apply andb_true_iff in Check as[Closed Checked].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exact(Yao _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
Qed.
Lemma Yaf5 {F}(s:state 64 F)hp owns l1 l2:(forall x,List.In x l1 <->List.In x l2) ->
YcS s hp owns l1 ->YcS s hp owns l2.
Proof.
intros E(A & B);split;[intros r I;exact(A r(proj2(E r)I))|intros r q Ir Iq Ne;exact(B r q(proj2(E r)Ir)(proj2(E q)Iq)Ne)].
Qed.
 
End QJl.

Module QLk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD Qaq QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac.
Import QdL QwO Qjo Ql2 QkQ Qar QaA QbC Qb5 Qbn Qbf QaL.
Import QqH QaR QbW Qa9 Qcd.
Import QKl.
Import QzN QH4 Qbs Qgt QaG.
Import QJl Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Local Opaque Yi guestAst evaluate.
 










 
Definition Yar7 f:=Ydm f && negb(existsb(fun n=>bool_decide(f=strlit n))["state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";"process_general_purpose_requests"]).
Example miss_layout_keys:forallb(fun key=>forallb(Qah.entry_ok key Yar7)(functions guestAst) &&
keeps_key key Yar7 Yqn)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
End QLk.

Module QJB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD Qaq QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac.
Import QdL QwO Qjo Ql2 QkQ Qar QaA QbC Qb5 Qbn Qbf QaL.
Import QqH QaR QbW Qcd.
Import QKl.
Import QzN QH4 Qbs Qgt QaG.
Import QJl Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm Qa9.
Local Opaque Yi guestAst evaluate.
Lemma Ywe {F}(s:state 64 F)hp owns l1 l2:(forall x,List.In x l2 ->List.In x l1) ->
YcS s hp owns l1 ->YcS s hp owns l2.
Proof. intros E(A & B);split;[intros r I;exact(A r(E r I))|intros r q Ir Iq Ne;exact(B r q(E r Ir)(E q Iq)Ne)]. Qed.
 
Lemma YjqN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->
(forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory t x=memory s x) ->
YcS t top(YR bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm) ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first top old fresh warm.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Stop Al Span BG TG Dom Keep Gt.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Gt|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
Qed.
 
End QJB.

Module QLJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac.
Import QdL Qjo QkQ Qar QaA QbC Qb5 Qbn Qbf QaL.
Import QqH QaR QbW Qcd.
Import QKl.
Import QzN QH4 Qbs Qgt QaG.
Import QJl Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm Qa9.
Import QJB QxW QFy Qjc QDl QwO QFW Ql2 Qli Qaq.
Local Opaque Yi guestAst evaluate.
 
Theorem YbO4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi(Yv r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcT(table_arrays_at r))(table_stride r)key(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready.
assert(Keep:forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
Ynz base bytes(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r) ->
YA base bytes addr ->memory t addr=memory s addr).
{ intros base bytes addr(B1 & B2 & B3)Out Cell;apply(YF4 s t hp r key value ret addr Ready H Limit M T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
destruct(Yoy s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(Y8U s t hp r key value ret R H Al Limit Rel M T K V Run)as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- pose proof(YpT t hp stop r(proj1 Span)Same)as New.
exact(proj1(YdUc s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg Keep)).
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exact(proj1(Ye3U s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg Keep)).
Qed.
 
Theorem Yj0a {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YV5 hp r key ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Member Field R H Al Limit JK M T K V Run.
exact(YbO4 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit
(YbIP hp r key JK)M T K V Run).
Qed.
End QLJ.

Module QFN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac.
Import QdL Qjo QkQ Qar QaA QbC Qb5 Qbn Qbf QaL.
Import QqH QaR QbW Qcd.
Import QKl.
Import QzN QH4 Qbs Qgt QaG.
Import QJl Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm Qa9.
Import QJB QxW QFy Qjc QDl QwO QFW Ql2 Qli Qaq.
Import QLJ QEF QrK Qoi.
Local Opaque Yi guestAst evaluate.
 
Lemma YaMf {F}(t:state 64 F)(X:word 64->N->Prop)r hp stop ns ord:
Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->YaM t stop(relocated_row r hp ns ord) ->
Yat X(relocated_row r hp ns ord).
Proof.
intros Ap Below((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)b n0 c k Xb Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
pose proof(Below b n0 Xb)as Bb.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- exact(Ap b n0 _ _ Xb(or_introl(conj eq_refl eq_refl))).
- left;cbn[relocated_row Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[relocated_row Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[relocated_row Yv table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
 
Theorem Ygx5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YV5 hp r key ->
Yat(fun b n0=>b=log /\n0=YH)r ->88<=w2n log ->w2n log+YH<=w2n hp ->c<=YbC ->
Ykv s log c hp r ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
exists stop r',Yo t stop /\w2n hp<=w2n stop /\Yv r'=Yv r /\YaM t stop r' /\
Ykv t log c stop r' /\Yat(fun b n0=>b=log /\n0=YH)r' /\
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split;[exact(Yj0a s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit JK M T K V Run)|].
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off I Off;unfold Yj;apply(YF4 s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(Yxp log i ltac:(lia)Fit)as(Pos & End).
exists log,YH;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(YeZ _ r)Away log YH(conj eq_refl eq_refl)).
- unfold YA;rewrite Yq by lia;destruct Off as[->| ->];lia. }
destruct(Yoy s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(Y8U s t hp r key value ret R H Al Limit(YbIP hp r key JK)M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(YpT t hp stop r(proj1 Span)Same)|]]]].
split;[exact(YJ7 s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>Y5L hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(YJ7 s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame
(fun k Rg=>YdB0 t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(YaMf t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(YaMf t X r hp stop ns ord AX BX Grown).
Qed.
End QFN.

Module QMV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import Ql2 QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qar Qbf Qsz QrC Qbc QxD Qaq QbC QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 Qcd QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn QrK Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ QHP Qac Qge.
Local Opaque Yi guestAst evaluate.
Lemma Ye3J {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yl t=Yl s ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Rs Fr;exact(Yhy s t _ _ _ _ _ _ _ _ _ _ _ _ Rs(f_equal(@memory 64 F)Fr:memory t=memory s)(f_equal(@globals 64 F)Fr:globals t=globals s)
(f_equal(@memaddrs 64 F)Fr:memaddrs t=memaddrs s)(f_equal(@be 64 F)Fr:be t=be s)).
Qed.
 
Lemma rt_jn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first v:w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yl t=Yl(set_global journal_key v s) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Rs Fr;pose proof Rs as(h & _ & _ & _ & Py & Ay & Hy & _).
assert(Gt:globals t=globals s |+(journal_key,v))by exact(f_equal(@globals 64 F)Fr).
assert(Mt:memory t=memory s)by exact(f_equal(@memory 64 F)Fr).
refine(YaRs s t bs pl rows n bo arr tx log builder msg fence first h h Rs Py _ Ay(conj(N.le_refl _)Hy)Before After _ _
(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(fun a _ _=>ltac:(rewrite Mt;reflexivity))).
- unfold Yo in *;rewrite Gt,FLOOKUP_UPDATE;exact Py.
- rewrite Gt,FLOOKUP_UPDATE;reflexivity.
- rewrite Gt,FLOOKUP_UPDATE;reflexivity.
Qed.
 


 
End QMV.

Module QJ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QeE QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas QaT Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3 QaI.
Import QCQ Qac.
Import QdL Qjo QkQ Qar QaA QbC Qb5 Qbn Qbf QaL.
Import QqH QaR QbW Qcd.
Import QKl.
Import QzN QH4 Qbs Qgt QaG.
Import QJl Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm Qa9.
Import QJB QxW QFy Qjc QDl QwO QFW Ql2 Qli Qaq.
Import QLJ QEF QrK Qoi.
Import QFN QMV QHP.
Local Opaque Yi guestAst evaluate.
 


 
Definition Yte {F}(w:state 64 F)(tx log:word 64):=
forall hp jn,Yo w hp ->FLOOKUP(globals w)journal_key=Some(ValWord jn) ->
forall off,List.In off[16;48;64] ->exists r,Yj w tx off=Word(Yv r) /\YaM w hp r /\
Yat(fun b n0=>b=log /\n0=YH)r /\Ykv w log(w2n jn)hp r.
 
End QJ7.

Module QEb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qjo QkQ Qar QaA QbC Qb5 Qbn Qbf QaL.
Import QqH QaR QbW Qcd.
Import QKl.
Import QzN QH4 Qbs Qgt QaG.
Import QJl Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm.
Import QJB QxW QFy QDl QwO QFW Ql2 Qli Qaq.
Import QLJ QEF Qoi.
Import QMV QHP.
Import QJ7 QFN QaT Qa9 QaI QeE Qjc QrK.
Local Opaque Yi guestAst evaluate.
Lemma YNg {A}(l1 l2:list A):List.NoDup(l1++l2) ->List.NoDup l1 /\List.NoDup l2.
Proof.
induction l1 as[|a l IH];intros N;cbn in N;[split;[constructor|exact N]|].
inversion N as[|x y Ni Nt];subst;destruct(IH Nt)as(N1 & N2);split;[constructor;[intro I;apply Ni;apply in_or_app;left;exact I|exact N1]|exact N2].
Qed.
 
Lemma Ycc8 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f16 f48 f64,List.In f16 fresh /\List.In f48 fresh /\List.In f64 fresh /\
Yj s tx 16=Word(Yv f16) /\Yj s tx 48=Word(Yv f48) /\Yj s tx 64=Word(Yv f64) /\
Yv f16<>Yv f48 /\Yv f16<>Yv f64 /\Yv f48<>Yv f64.
Proof.
intros Lay;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tl & _ & _ & ND & _).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YNg _ _ ND)as(ND1 & _);destruct(YNg _ _ ND1)as(_ & Nf).
cbn[List.map]in Nf.
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst.
exists y1,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]].
split;[intro E;apply N1;rewrite E;cbn;tauto|split;[intro E;apply N1;rewrite E;cbn;tauto|intro E;apply N5;rewrite E;cbn;tauto]].
Qed.
Lemma Yc0y {F}(w:state 64 F)tx f16 f48 f64 off1 off2 r1 r2:
Yj w tx 16=Word(Yv f16) ->Yj w tx 48=Word(Yv f48) ->Yj w tx 64=Word(Yv f64) ->
Yv f16<>Yv f48 ->Yv f16<>Yv f64 ->Yv f48<>Yv f64 ->
List.In off1[16;48;64] ->List.In off2[16;48;64] ->off1<>off2 ->
Yj w tx off1=Word(Yv r1) ->Yj w tx off2=Word(Yv r2) ->Yv r1<>Yv r2.
Proof.
intros S16 S48 S64 D1 D2 D3 I1 I2 Ne E1 E2 E.
cbn[List.In]in I1,I2;destruct I1 as[<-|[<-|[<-|[]]]];destruct I2 as[<-|[<-|[<-|[]]]];try(apply Ne;reflexivity);
[rewrite S16 in E1;rewrite S48 in E2|rewrite S16 in E1;rewrite S64 in E2|rewrite S48 in E1;rewrite S16 in E2
|rewrite S48 in E1;rewrite S64 in E2|rewrite S64 in E1;rewrite S16 in E2|rewrite S64 in E1;rewrite S48 in E2];
injection E1 as E1;injection E2 as E2;rewrite<-E1,<-E2 in E;auto.
Qed.
Lemma Y1D {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:
Yf5 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In off[16;48;64] ->Yj w tx off=Word(Yv r0) ->YaM w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Tr;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
destruct(Ycc8 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & I16 & I48 & I64 & S16 & S48 & S64 & _).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[]]]];
[rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];
injection S as E;rewrite(Ya6 w hp hp r0 _(proj1 Tr)(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
 
Theorem Yj0b {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv off:
Yak w bs pl rows n bo arr tx log builder msg fence first ->Yte w tx log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n count<=YbC ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)) ->
FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)) ->
(exists value,Ya en(strlit "value")value) ->mapped en ->
List.In off[16;48;64] ->Yj w(YgA log(count-n2w 1)%w)0=Yj w tx off ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
Yak fin bs pl rows n bo arr tx log builder msg fence first /\Yte fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos FrEn T K(value & V)Me Ioff Target Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp count H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Hist _ Lt ltac:(rewrite Target;exact Sr))as(key & Kw & JK).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yo en hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After
(Yhy w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:YaM en hp r)by exact(Yhs w en hp r Mem Dom Byt Tr).
assert(Ten:Ya en(strlit "t")(Yv r))by(unfold Ya;rewrite T,Target,Sr;reflexivity).
assert(Ken:Ya en(strlit "key")key)by(unfold Ya;rewrite K,Kw;reflexivity).
assert(Hen':Ykv en log(w2n(count-n2w 1)%w)hp r).
{ refine(YJ7 w en log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 _ _;unfold Yj;rewrite Mem;reflexivity. }
assert(LogHp:w2n log+YH<=w2n hp)by lia.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y1D w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
Ynz base bytes(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r) ->
YA base bytes a ->memory fin a=memory w a).
{ intros base bytes a B1 B2 B3 Out Cell;rewrite<-Mem;apply(YF4 en fin hp r key value rv a(proj1 Tren)Hen Lim Me Ten Ken V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yj fin tx o0=Yj w tx o0).
{ intros o0 O;unfold Yj;destruct(Bnd tx 72 Otx)as(L1 & L2 & L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(YeZ _ r)ApO tx 72 Otx)|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->Yj fin(YgA log i)o0=Yj w(YgA log i)o0).
{ intros i o0 I Oo;unfold Yj;destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
apply(FS log YH);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(YeZ _ r)Ap log YH(conj eq_refl eq_refl))|].
unfold YA;rewrite Yq by lia;destruct Oo as[->| ->];lia. }
destruct(Ygx5 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields
(match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end)
r hp key value rv(w2n(count-n2w 1)%w)Ren ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)
ltac:(cbn[owner_record];unfold Yj in *;rewrite Mem;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)
Tren Hen Al Lim JK Ap Low LogHp ltac:(lia)Hen' Me Ten Ken V Run)
as(Rf & stop & r' & Pst & Grow & Ida & Tf & Kf & ApJ' & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(Yc7 fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp count H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(Y1D w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(Ycc8 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(Yc0y w tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+ apply(YpT fin hp stop r2 Grow).
apply(Yed w fin hp r2 Tr2 ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L & W & Wide & Rep).
destruct(Ycu w hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(FS b len x Lb Ln Eb(proj1(YeZ _ r)A12 b len Seg)Cell).
+ split;[exact Ap2|].
refine(YJ7 w fin log(w2n(count-n2w 1)%w)(w2n count)hp stop r2 r2 ltac:(lia)eq_refl _
(fun k Rg=>Y5L hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
End QEb.

Module QNc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm.
Import QJB QxW QFy QDl QwO QFW Ql2 Qli Qaq.
Import QLJ QEF Qoi.
Import QMV QHP.
Import QJ7 QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QkQ QaL.
Local Opaque Yi guestAst evaluate.
 
Lemma Ygx0 {F}(w fin:state 64 F)tx log hp count stop:
Yo w hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->Yte w tx log ->
Yo fin stop ->w2n hp<=w2n stop ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
memaddrs fin=memaddrs w ->be fin=be w ->
(forall off r0,List.In off[16;48;64] ->Yj w tx off=Word(Yv r0) ->YaM w hp r0 ->
forall b len x,YV r0 b len ->YA b len x ->memory fin x=memory w x) ->
(forall o0,o0+8<=72 ->Yj fin tx o0=Yj w tx o0) ->
(forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->Yj fin(YgA log i)o0=Yj w(YgA log i)o0) ->
Yte fin tx log.
Proof.
intros H Count Pos OH Pst Grow Cf D B SegKeep TxKeep JKeep hp' jn' H' C' off Ioff.
pose proof(Yc7 fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(OH hp count H Count off Ioff)as(r0 & S0 & T0 & A0 & K0).
exists r0;split;[rewrite TxKeep by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);exact S0|].
split;[exact(YpT fin hp stop r0 Grow(Yed w fin hp r0 T0 D B(SegKeep off r0 Ioff S0 T0)))|].
split;[exact A0|].
refine(YJ7 w fin log(w2n(count-n2w 1)%w)(w2n count)hp stop r0 r0 ltac:(lia)eq_refl _
(fun k Rg=>Y5L hp r0 k stop Rg Grow)K0).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
 
Theorem YjeY {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):
Yak w bs pl rows n bo arr tx log builder msg fence first ->Yte w tx log ->
YtL w bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n count<=YbC ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Ya en(strlit "t")(Yv r) ->Ya en(strlit "key")key ->(deleting=false ->exists value,Ya en(strlit "value")value) ->
mapped en ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
Yak fin bs pl rows n bo arr tx log builder msg fence first /\Yte fin tx log.
Proof.
intros Rw OH Ext Ir LogOwn Before After Low Cap Count Pos FrEn Ten Ken V Me Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & ND & Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=YR bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yo en hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After
(Yhy w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Layen:Yf5 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Yqk w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:YcS en hp owns(inners++items))
by exact(Yki w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Exten:YtL en bs pl rows n bo arr tx log builder msg fence first inners).
{ intros hq o2 f2 w2 Lay2.
pose proof Layen as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 en hp hq Hen Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x items ->Ybb en hp x)by(intros x I;exact(proj1(proj1 Gen x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb en hp x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw en bs _ hp hp o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw en tx _ hp hp f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw en msg _ hp hp w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gen Ne). }
split;[exact(YeA7 en fin bs pl rows n bo arr tx log builder msg fence first inners r key rv deleting Exten Ir Ren Me Ten Ken V Run)|].
assert(Iri:List.In r(inners++items))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
 
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YS b len c k) ->
YA b len x ->memory fin x=memory w x).
{ intros b len x B1 B2 B3 Ap Cell;rewrite<-Mem.
destruct deleting.
- apply(Yu7 en fin r hp rv Ready(proj1 Me)Ten Run);intros(c & k & Seg & Cin).
pose proof(Ap c k Seg)as Sp;unfold YS,YA in *;lia.
- destruct(V eq_refl)as(value & Vv);apply(YF4 en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YeZ(fun b0 n0=>b0=b /\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
assert(OwnKeep:forall b len x,owns b len ->YA b len x ->memory fin x=memory w x).
{ intros b len x O Cell;destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
assert(Hfin:exists stop,Yo fin stop /\w2n hp<=w2n stop).
{ destruct deleting.
- exists hp;split;[unfold Yo in *;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|lia].
- destruct(Yoy en fin hp rv Me Hen Al Lim Run)as(_ & stop & Pst & _ & Span);exists stop;exact(conj Pst(proj1 Span)). }
destruct Hfin as(stop & Pst & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(Ygx0 w fin tx log hp count stop H Count Pos OH Pst Grow Cf ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
pose proof(Y1D w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0 Lay Ioff S0 T0)as I0.
assert(I0':List.In r0(inners++items))by(apply in_or_app;right;exact I0).
pose proof(proj2 Gen r r0 Iri I0'(Ne r r0 Ir I0)b len)as A0.
destruct(proj1 T0)as(L & W & Wide & Rep);destruct(Ycu w hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(Keep b len x Lb Ln Eb(fun c k Sr=>A0 c k Seg Sr)Cell).
- intros o0 O;unfold Yj;apply(OwnKeep tx 72);[left;right;split;reflexivity|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros i o0 I Oo;unfold Yj;destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
apply(OwnKeep log YH _ LogOwn);unfold YA;rewrite Yq by lia;destruct Oo as[->| ->];lia.
Qed.
End QNc.

Module QMO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV QHP.
Import QJ7 QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QkQ QaL.
Import QNc QJB QnD QDl QFW Qoi QnS.
Local Opaque Yi guestAst evaluate.
Lemma apart_sym a b:Yat(YV a)b ->Yat(YV b)a.
Proof. intros H x n0 c k Sb Sa;exact(YcfD _ _ _ _(H c k x n0 Sa Sb)). Qed.
Lemma YbHw {F}(s:state 64 F)hp owns x rws:YcS s hp owns rws ->Ybb s hp x ->Yat owns x ->
(forall q,List.In q rws ->Yv x<>Yv q ->Yat(YV q)x /\Yat(YV x)q) ->
YcS s hp owns(x::rws).
Proof.
intros(A & B)Rx Ox P;split.
- intros r[<-|I];[exact(conj Rx Ox)|exact(A r I)].
- intros r q[<-|Ir][<-|Iq]Ne.
+ contradiction.
+ exact(proj1(P q Iq Ne)).
+ exact(proj2(P r Ir(fun E=>Ne(eq_sym E)))).
+ exact(B r q Ir Iq Ne).
Qed.
 
Theorem YjeX {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):
Yak w bs pl rows n bo arr tx log builder msg fence first ->
YtL w bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
(forall hp,Yo w hp ->YaM w hp r) ->(deleting=false ->forall hp,Yo w hp ->YV5 hp r key) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Ya en(strlit "t")(Yv r) ->Ya en(strlit "key")key ->(deleting=false ->exists value,Ya en(strlit "value")value) ->
mapped en ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
exists r',Yv r'=Yv r /\
YtL fin bs pl rows n bo arr tx log builder msg fence first(r'::List.filter(fun q=>negb(bool_decide(Yv q=Yv r)))inners).
Proof.
intros Rw Ext Ir TrW JKW Before After FrEn Ten Ken V Me Run.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & ND & Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=YR bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yo en hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yf5 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Yqk w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:YcS en hp owns(inners++items))
by exact(Yki w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Iri:List.In r(inners++items))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Tren:YaM en hp r)by exact(Yhs w en hp r Mem Dom Byt(TrW hp H)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YS b len c k) ->
YA b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 Ap Cell.
destruct deleting.
- apply(Yu7 en fin r hp rv Ready(proj1 Me)Ten Run);intros(c & k & Seg & Cin).
pose proof(Ap c k Seg)as Sp;unfold YS,YA in *;lia.
- destruct(V eq_refl)as(value & Vv);apply(YF4 en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YeZ(fun b0 n0=>b0=b /\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
 
assert(Post:exists stop r',Yo fin stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
Yv r'=Yv r /\YaM fin stop r' /\
forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r').
{ destruct deleting.
- destruct(Yadt en fin hp r rv Ready(proj2 Tren)(proj1 Me)Ten Run)as(Cont & Link).
exists hp,r;split;[unfold Yo in *;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[exact Al|split;[lia|]].
split;[exact(QkQ.delete_global_read en fin(strlit "bs")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[exact(QkQ.delete_global_read en fin(strlit "ts")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[reflexivity|split;[|intros X AX _;exact AX]].
destruct Ready as(B1 & B2 & B3 & _);exact(conj(conj B1(conj B2(conj B3 Cont)))Link).
- destruct(V eq_refl)as(value & Vv).
destruct(Yoy en fin hp rv Me Hen Al Lim Run)as(Names & stop & Pst & Alt & Span).
destruct(Y8U en fin hp r key value rv Tren Hen Al Lim(YbIP hp r key(JKW eq_refl hp H))Me Ten Ken Vv Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
+ exists stop,r;refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))(conj eq_refl(conj _ _)))))));
[exact(YpT fin hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
+ unfold Yo in Hp2,Pst;rewrite Pst in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))(conj eq_refl(conj Grown _)))))));
intros X AX BX;exact(YaMf fin X r hp stop ns ord AX BX Grown). }
destruct Post as(stop & r' & Pst & Alt & Span & Gbs & Gts & Ida & Tr' & ApT).
set(others:=List.filter(fun q=>negb(bool_decide(Yv q=Yv r)))inners++items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yv q<>Yv r).
{ intros q I;apply in_app_or in I as[I|I].
- apply filter_In in I as(I & Q);split;[apply in_or_app;left;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q].
- split;[apply in_or_app;right;exact I|intro E;exact(Ne r q Ir I(eq_sym E))]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(Ycu en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:YcS fin stop owns others).
{ apply(Yki en fin hp stop owns others(Ywe en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1 & L2 & L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:YcS fin stop owns(r'::others)).
{ apply(YbHw fin stop owns r' others Gothers(proj1 Tr')).
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
exists r';split;[exact Ida|].
assert(Rec:forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len /\YA b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YA in *;lia]. }
destruct Ow as(b & len & O & Cell);destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
assert(Layf:Yf5 fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YjqN en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layen Pst Alt Span Gbs Gts Dfin Rec).
apply(Ywe fin stop owns(r'::others));[|exact Gnew].
intros x I;right;apply in_or_app;right;exact I. }
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x items ->Ybb fin stop x)
by(intros x I;exact(proj1(proj1 Gnew x(or_intror(in_or_app _ _ _(or_intror I)))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw fin bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw fin tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw fin msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gnew|].
intros q m[<-|Iq]Im.
- rewrite Ida;intro E;exact(Ne r m Ir Im E).
- apply filter_In in Iq as(Iq & _);exact(Ne q m Iq Im).
Qed.
End QMO.

Module QNl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV QHP.
Import QJ7 QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QMO QkQ QnD.
Local Opaque Yi guestAst evaluate.
 
Theorem YjZ3 {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv off:
Yak w bs pl rows n bo arr tx log builder msg fence first ->Yte w tx log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n count<=YbC ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)) ->mapped en ->
List.In off[16;48;64] ->Yj w(YgA log(count-n2w 1)%w)0=Yj w tx off ->
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
Yak fin bs pl rows n bo arr tx log builder msg fence first /\Yte fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos FrEn T Me Ioff Target Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp count H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yo en hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After
(Yhy w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:YaM en hp r)by exact(Yhs w en hp r Mem Dom Byt Tr).
assert(Ten:Ya en(strlit "t")(Yv r))by(unfold Ya;rewrite T,Target,Sr;reflexivity).
assert(LogHp:w2n log+YH<=w2n hp)by lia.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y1D w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
set(row:=match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end).
assert(Irow:List.In row(owner_rows transaction_fields))by(unfold row;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto).
assert(Field:Yj en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(Yv r))
by(unfold row;cbn[owner_record];unfold Yj in *;rewrite Mem;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr).
destruct(Yadt en fin hp r rv(proj1 Tren)(proj2 Tren)(proj1 Me)Ten Run)as(Cont & Link).
destruct(Ycz6 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row(Yv r)rv Ren Irow Field Me Ten Run)
as(Rf & _ & _).
{ intros _ hq r0 Hq Rep Rd.
pose proof(Yc7 en hp hq Hen Hq)as E;subst hq.
destruct Rep as((_ & S0) & _);rewrite Field in S0;injection S0 as E0.
rewrite(Ya6 en hp hp r0 r Rd(proj1 Tren)(eq_sym E0));exact Cont. }
split;[exact Rf|].
pose proof(Yu7 en fin r hp rv(proj1 Tren)(proj1 Me)Ten Run)as Writes.
assert(Keep:forall b len x,(forall c k,YV r c k ->YS b len c k) ->YA b len x ->memory fin x=memory w x).
{ intros b len x A Cell;rewrite<-Mem;apply Writes;intros(c & k & Seg & Cin);pose proof(A c k Seg)as Sp;unfold YS,YA in *;lia. }
assert(Hfin:Yo fin hp).
{ unfold Yo in *;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Otx:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yj fin tx o0=Yj w tx o0).
{ intros o0 O;unfold Yj;apply(Keep tx 72);[intros c k Seg;exact(ApO tx 72 c k Otx Seg)|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(Bnd tx 72 Otx);lia. }
assert(JKeep:forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->Yj fin(YgA log i)o0=Yj w(YgA log i)o0).
{ intros i o0 I Oo;unfold Yj;destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
apply(Keep log YH);[intros c k Seg;exact(Ap log YH c k(conj eq_refl eq_refl)Seg)|].
unfold YA;rewrite Yq by lia;destruct Oo as[->| ->];lia. }
intros hp' jn' H' C' off2 Ioff2.
pose proof(Yc7 fin hp hp' Hfin H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r;split;[rewrite TxKeep by(exact(O8 off Ioff));exact Sr|].
split;[destruct(proj1 Tren)as(B1 & B2 & B3 & _);exact(conj(conj B1(conj B2(conj B3 Cont)))Link)|split;[exact Ap|]].
refine(YJ7 w fin log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
- destruct(OH hp count H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(Y1D w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(Ycc8 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(Yc0y w tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split;[apply(Yed w fin hp r2 Tr2 ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt));intros b len x Seg Cell;exact(Keep b len x(fun c k Sr0=>A12 b len c k Seg Sr0)Cell)|].
split;[exact Ap2|].
refine(YJ7 w fin log(w2n(count-n2w 1)%w)(w2n count)hp hp r2 r2 ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist2).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
End QNl.

Module QLb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk Qbm.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV QHP.
Import QJ7 QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QMO QkQ QnD.
Import QNl.
Local Opaque Yi guestAst evaluate.
 
Lemma Yhk1 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
exists f32,List.In f32 fresh /\Yj s tx 32=Word(Yv f32) /\
forall off r0,List.In off[16;48;64] ->Yj s tx off=Word(Yv r0) ->Yv r0<>Yv f32.
Proof.
intros Lay;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tl & _ & _ & ND & _).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;
inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;
inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YNg _ _ ND)as(ND1 & _);destruct(YNg _ _ ND1)as(_ & Nf).
cbn[List.map]in Nf.
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;
inversion Nf3 as[|a3 l3 N3 Nf4];subst.
exists y3;split;[cbn;tauto|split;[exact(proj2(proj1 R3))|]].
intros off r0 Io S E;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]].
- pose proof(proj2(proj1 R1))as G1;cbn[record_offset]in G1;rewrite G1 in S;injection S as S;apply N1;rewrite S,E;cbn;tauto.
- pose proof(proj2(proj1 R5))as G5;cbn[record_offset]in G5;rewrite G5 in S;injection S as S;apply N3;rewrite<-E,<-S;cbn;tauto.
- pose proof(proj2(proj1 R7))as G7;cbn[record_offset]in G7;rewrite G7 in S;injection S as S;apply N3;rewrite<-E,<-S;cbn;tauto.
Qed.
Lemma Yaa0 {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:
Yf5 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yj w tx 32=Word(Yv r0) ->YaM w hp r0 ->List.In r0((old++fresh)++warm) /\
forall off r1,List.In off[16;48;64] ->Yj w tx off=Word(Yv r1) ->Yv r1<>Yv r0.
Proof.
intros Lay S Tr;pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
destruct(Yhk1 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f32 & I32 & S32 & D).
rewrite S32 in S;injection S as E.
assert(If:List.In f32((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact I32).
rewrite(Ya6 w hp hp r0 f32(proj1 Tr)(proj1(proj1 Gr f32 If))(eq_sym E));split;[exact If|exact D].
Qed.
 
Theorem YjXb {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv r(deleting:bool):
Yak w bs pl rows n bo arr tx log builder msg fence first ->Yte w tx log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n count<=YbC ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
Yj w tx 32=Word(Yv r) ->(forall hp,Yo w hp ->YaM w hp r) ->
Yat(fun b n0=>b=log /\n0=YH)r ->(forall hp,Yo w hp ->Ykv w log(w2n count)hp r) ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)) ->
FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)) ->
(deleting=false ->exists value,Ya en(strlit "value")value) ->mapped en ->
Yj w(YgA log(count-n2w 1)%w)0=Yj w tx 32 ->
evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
Yak fin bs pl rows n bo arr tx log builder msg fence first /\Yte fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos Sr TrW Ap HistW FrEn T K V Me Target Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
pose proof(TrW hp H)as Tr;pose proof(HistW hp H)as Hist.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yo en hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After
(Yhy w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:YaM en hp r)by exact(Yhs w en hp r Mem Dom Byt Tr).
assert(Ten:Ya en(strlit "t")(Yv r))by(unfold Ya;rewrite T,Target,Sr;reflexivity).
assert(LogHp:w2n log+YH<=w2n hp)by lia.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(Yaa0 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Sr Tr)as(Ir & Dout).
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(Irow:List.In(Build_record_table 32 20 24 8)(owner_rows transaction_fields))by(cbn;tauto).
assert(Field:Yj en(owner_record transaction_fields bs tx msg)(record_offset(Build_record_table 32 20 24 8))=Word(Yv r))
by(cbn[owner_record record_offset];unfold Yj in *;rewrite Mem;exact Sr).
 
assert(Post:exists stop,Yo fin stop /\w2n hp<=w2n stop /\Yak fin bs pl rows n bo arr tx log builder msg fence first /\
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YS b len c k) ->
YA b len x ->memory fin x=memory w x).
{ destruct deleting.
- destruct(Yadt en fin hp r rv(proj1 Tren)(proj2 Tren)(proj1 Me)Ten Run)as(Cont & Link).
destruct(Ycz6 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields _(Yv r)rv Ren Irow Field Me Ten Run)as(Rf & _ & _).
{ intros _ hq r0 Hq Rep Rd;pose proof(Yc7 en hp hq Hen Hq)as E;subst hq.
destruct Rep as((_ & S0) & _);rewrite Field in S0;injection S0 as E0.
rewrite(Ya6 en hp hp r0 r Rd(proj1 Tren)(eq_sym E0));exact Cont. }
exists hp;split;[unfold Yo in *;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[lia|split;[exact Rf|]].
intros b len x _ _ _ A Cell;rewrite<-Mem;apply(Yu7 en fin r hp rv(proj1 Tren)(proj1 Me)Ten Run);intros(c & k & Seg & Cin).
pose proof(A c k Seg)as Sp;unfold YS,YA in *;lia.
- destruct(V eq_refl)as(value & Vv).
destruct(Hist _ Lt ltac:(rewrite Target;exact Sr))as(key & Kw & JK).
assert(Ken:Ya en(strlit "key")key)by(unfold Ya;rewrite K,Kw;reflexivity).
assert(Hen':Ykv en log(w2n(count-n2w 1)%w)hp r).
{ refine(YJ7 w en log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 _ _;unfold Yj;rewrite Mem;reflexivity. }
destruct(Ygx5 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 32 20 24 8)
r hp key value rv(w2n(count-n2w 1)%w)Ren Irow Field Tren Hen Al Lim JK Ap Low LogHp ltac:(lia)Hen' Me Ten Ken Vv Run)
as(Rf & stop & r' & Pst & Grow & _ & _ & _ & _ & _).
exists stop;split;[exact Pst|split;[exact Grow|split;[exact Rf|]]].
intros b len x B1 B2 B3 A Cell;rewrite<-Mem;apply(YF4 en fin hp r key value rv x(proj1 Tren)Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YeZ(fun b0 n0=>b0=b /\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(A c k Seg))b len(conj eq_refl eq_refl)). }
destruct Post as(stop & Pst & Grow & Rf & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
split;[exact Rf|].
apply(Ygx0 w fin tx log hp count stop H Count Pos OH Pst Grow Cf ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
pose proof(Y1D w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0 Lay Ioff S0 T0)as I0.
pose proof(proj2 Gr r r0 Ir I0(fun E=>Dout off r0 Ioff S0(eq_sym E)))as A0.
destruct(proj1 T0)as(L & W & Wide & Rep);destruct(Ycu w hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(Keep b len x Lb Ln Eb(fun c k Sr0=>A0 b len c k Seg Sr0)Cell).
- intros o0 O;unfold Yj;assert(Otx:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
destruct(Bnd tx 72 Otx)as(L1 & L2 & L3).
apply(Keep tx 72 _ L1 L2 L3(fun c k Seg=>ApO tx 72 c k Otx Seg));unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold Yj;destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
apply(Keep log YH _ Low ltac:(change(24<=16777216);lia)LogHp(fun c k Seg=>Ap log YH c k(conj eq_refl eq_refl)Seg)).
unfold YA;rewrite Yq by lia;destruct Oo as[->| ->];lia.
Qed.
End QLb.

Module QNh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV QHP.
Import QJ7 QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Local Opaque Yi guestAst evaluate.
Definition YaQ6(r r' q:table_instance):=if bool_decide(Yv q=Yv r)then r' else q.
Lemma YcyL r r' q:Yv r'=Yv r ->Yv(YaQ6 r r' q)=Yv q.
Proof. intros E;unfold YaQ6;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;congruence|reflexivity]. Qed.
Lemma Ybuq {F}(s:state 64 F)base r r' rws:forall xs,List.Forall2(YaP s base)rws xs ->
(forall q,List.In q xs ->Yv q=Yv r ->q=r) ->
Yv r'=Yv r ->Yas r'=Yas r ->table_stride r'=table_stride r ->
List.Forall2(YaP s base)rws(List.map(YaQ6 r r')xs).
Proof.
intros xs Fx Uq Ea Eb Es;induction Fx as[|row x rws' xs' Rx Fx IH];[constructor|cbn[List.map];constructor].
- unfold YaQ6;destruct(bool_decide _)eqn:B;[|exact Rx].
apply bool_decide_spec in B;pose proof(Uq x(or_introl eq_refl)B)as ->.
unfold YaP in *;rewrite Ea,Eb,Es;exact Rx.
- apply IH;intros q I;apply Uq;right;exact I.
Qed.
 
Lemma YdDd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm old' fresh' warm':
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
List.Forall2(YaP t bs)(block_rows++[YaC])old' ->List.Forall2(YaP t tx)tx_rows fresh' ->
List.Forall2(YaP t msg)message_access_rows warm' ->
YcS t top(YR bs pl rows n bo arr tx log builder fence first)((old'++fresh')++warm') ->
List.NoDup(List.map Yv((old'++fresh')++warm')) ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first top old' fresh' warm'.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & _ & _ & _ & _ & _ & Bounds)Stop Al Span BG TG Fo Ft Fw Gt ND.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split;[exact Fo|split;[exact Ft|split;[exact Fw|split;[exact Gt|split;[exact ND|intros b len O;specialize(Bounds b len O);lia]]]]].
Qed.
 
Theorem YiGL {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Yf5 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcS en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yv q<>Yv m) ->
List.In r items ->
Yo fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YS b len c k) ->
YA b len x ->memory fin x=memory en x) ->
Yv r'=Yv r ->Yas r'=Yas r ->table_stride r'=table_stride r ->Ybb fin stop r' ->
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r') ->
YtL fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Uq:forall q,List.In q items ->Yv q=Yv r ->q=r).
{ intros q I E;exact(Ya6 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yv q=Yv r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yv q<>Yv r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I & Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b /\24<=n0 /\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L & W & Wide & Rep);exact(Ycu en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:YcS fin stop owns others).
{ apply(Yki en fin hp stop owns others(Ywe en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' & Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1 & L2 & L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:YcS fin stop owns(r'::others)).
{ apply(YbHw fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' & Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len /\YA b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YA in *;lia]. }
destruct Ow as(b & len & O & Cell);destruct(Bnd b len O)as(L1 & L2 & L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(YaP fin bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaP fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaP fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YaQ6 r r').
assert(UqO:forall q,List.In q old ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yv q=Yv r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q & <- & Iq).
unfold rp,YaQ6;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YaQ6;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Yf5 fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YdDd en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts
(Ybuq fin bs r r' _ old Bo UqO Ea Eb Es)(Ybuq fin tx r r' _ fresh To UqF Ea Eb Es)(Ybuq fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(Ywe fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yv(rp x))Yv(fun q=>YcyL r r' q Ea));exact ND. }
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl' & Tl' & Wl' & _).
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(Yc7 fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybb fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yxw fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yxw fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yxw fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(Ywe fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0 & <- & Im0).
unfold rp;rewrite(YcyL r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End QNh.

Module QNz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QL3 QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV QHP.
Import QJ7 QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Local Opaque Yi guestAst evaluate.
 
Theorem Ygoc {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):
Yak w bs pl rows n bo arr tx log builder msg fence first ->
YtL w bs pl rows n bo arr tx log builder msg fence first inners ->
(forall hp old fresh warm,Yf5 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm)) ->
(forall hp,Yo w hp ->YaM w hp r) ->(deleting=false ->forall hp,Yo w hp ->YV5 hp r key) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
Ya en(strlit "t")(Yv r) ->Ya en(strlit "key")key ->(deleting=false ->exists value,Ya en(strlit "value")value) ->
mapped en ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
YtL fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros Rw Ext IrW TrW JKW Before After FrEn Ten Ken V Me Run.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & ND & Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
pose proof(IrW hp old fresh warm Lay)as Ir.
set(owns:=YR bs pl rows n bo arr tx log builder fence first)in *.
set(items:=(old++fresh)++warm)in *.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yo en hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yf5 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Yqk w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)
ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:YcS en hp owns(inners++items))
by exact(Yki w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready & ApO).
assert(Tren:YaM en hp r)by exact(Yhs w en hp r Mem Dom Byt(TrW hp H)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YS b len c k) ->
YA b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 Ap Cell.
destruct deleting.
- apply(Yu7 en fin r hp rv Ready(proj1 Me)Ten Run);intros(c & k & Seg & Cin).
pose proof(Ap c k Seg)as Sp;unfold YS,YA in *;lia.
- destruct(V eq_refl)as(value & Vv);apply(YF4 en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YeZ(fun b0 n0=>b0=b /\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
assert(Post:exists stop r',Yo fin stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
Yv r'=Yv r /\Yas r'=Yas r /\table_stride r'=table_stride r /\YaM fin stop r' /\
forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r').
{ destruct deleting.
- destruct(Yadt en fin hp r rv Ready(proj2 Tren)(proj1 Me)Ten Run)as(Cont & Link).
exists hp,r;split;[unfold Yo in *;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[exact Al|split;[lia|]].
split;[exact(QkQ.delete_global_read en fin(strlit "bs")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[exact(QkQ.delete_global_read en fin(strlit "ts")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|intros X AX _;exact AX]]]].
destruct Ready as(B1 & B2 & B3 & _);exact(conj(conj B1(conj B2(conj B3 Cont)))Link).
- destruct(V eq_refl)as(value & Vv).
destruct(Yoy en fin hp rv Me Hen Al Lim Run)as(Names & stop & Pst & Alt & Span).
destruct(Y8U en fin hp r key value rv Tren Hen Al Lim(YbIP hp r key(JKW eq_refl hp H))Me Ten Ken Vv Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
+ exists stop,r;refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))
(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))))));
[exact(YpT fin hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
+ unfold Yo in Hp2,Pst;rewrite Pst in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))
(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))))));
intros X AX BX;exact(YaMf fin X r hp stop ns ord AX BX Grown). }
destruct Post as(stop & r' & Pst & Alt & Span & Gbs & Gts & Ea & Eb & Es & Tr' & ApT).
exact(YiGL en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin
Keep Ea Eb Es(proj1 Tr')ApT).
Qed.
End QNz.

Module QNE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr Qx2 QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QBf QFG Qdf QIv QIc QF7 QIT Qim Qab QGZ QBQ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV.
Import QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Local Opaque Yi guestAst evaluate.
 


 
Lemma YfWk {F}(u:state 64 F)bs pl rows n bo arr tx log builder msg fence first(L M:list table_instance):
YtL u bs pl rows n bo arr tx log builder msg fence first L ->
(forall q,List.In q M ->exists q',List.In q' L /\Yv q'=Yv q) ->
(forall q hp,List.In q M ->Yo u hp ->Ybb u hp q) ->
YtL u bs pl rows n bo arr tx log builder msg fence first M.
Proof.
intros Ext Sub Rd hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
pose proof Lay as(H & _).
assert(In:forall q,List.In q M ->List.In q L).
{ intros q I;destruct(Sub q I)as(q' & I' & E).
rewrite(Ya6 u hp hp q q'(Rd q hp I H)(proj1(proj1 Gr q'(in_or_app _ _ _(or_introl I'))))(eq_sym E));exact I'. }
split.
- apply(Ywe u hp _(L++(old++fresh)++warm));[|exact Gr].
intros x I;apply in_app_or in I as[I|I];apply in_or_app;[left;exact(In x I)|right;exact I].
- intros q m Iq Im;exact(Ne q m(In q Iq)Im).
Qed.
Lemma Yeyv {F}(x y:state 64 F)tx log:Yl y=Yl x ->Yte x tx log ->Yte y tx log.
Proof.
intros E Hx hp jn H C off Io.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
destruct(Hx hp jn ltac:(unfold Yo in *;rewrite<-Gl;exact H)ltac:(rewrite<-Gl;exact C)off Io)as(r & S & T & A & K).
exists r;split;[unfold Yj in *;rewrite Mem;exact S|split;[exact(Yhs x y hp r Mem Dom Byt T)|split;[exact A|]]].
refine(YJ7 x y log(w2n jn)(w2n jn)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)K).
intros i o0 _ _;unfold Yj;rewrite Mem;reflexivity.
Qed.
Lemma Yer5 {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:Yl y=Yl x ->
YtL x bs pl rows n bo arr tx log builder msg fence first L ->YtL y bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros E Hx hp old fresh warm Lay.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
pose proof Lay as(H & Al & Lim & _).
assert(Layx:Yf5 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(Yqk y x bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay
ltac:(unfold Yo in *;rewrite<-Gl;exact H)Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity)
(eq_sym Dom)(eq_sym Byt)_).
intros a _;rewrite Mem;reflexivity. }
destruct(Hx hp old fresh warm Layx)as(Gx & Ne);split;[|exact Ne].
exact(Yki x y hp hp _ _ Gx(N.le_refl _)Dom Byt(fun r0 b n0 a _ _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End QNE.

Module QNN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV.
Import QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Local Opaque Yi guestAst evaluate.
 
Definition YcOt {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf address prior:=
forall hp outer rws,Yo w hp ->Yv outer=address ->
(forall ptr,YfM rws ptr <->YfM prior ptr) ->
Ym1 w tx hp log kbuf outer rws ->
YtL w bs pl rows n bo arr tx log builder msg fence first(List.filter(fun r=>bool_decide(Yas r=32))rws).
Lemma Yiuk {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf address prior:
w2n tx+72<=w2n address ->Yl y=Yl x ->
YcOt x bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->YcOt y bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros Ord E Dx hp outer rws H Id Reg Dir.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
pose proof Dir as(_ & _ & _ & Al & _ & Lim & _ & _ & (Ro & _) & _).
pose proof(Yil _ hp outer _ _ Ro(or_introl(conj eq_refl eq_refl)))as Header.
assert(Hx:Yo x hp)by(unfold Yo in *;rewrite<-Gl;exact H).
apply(Yer5 x y _ _ _ _ _ _ _ _ _ _ _ _ _ E).
apply(Dx hp outer rws Hx Id Reg).
refine(Ybaz y x tx hp hp log kbuf outer rws Dir ltac:(rewrite<-Id in Ord;lia)Hx Al(conj(N.le_refl _)Lim)_
(eq_sym Dom)(eq_sym Byt)_).
- intros k _;rewrite Gl;reflexivity.
- intros b n0 a _ _;rewrite Mem;reflexivity.
Qed.
Definition Yc6X {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf address prior:=
Yak w bs pl rows n bo arr tx log builder msg fence first /\Yte w tx log /\
YcOt w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
 


 
End QNN.

Module QcEV.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qa4 Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 QaI Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7 QFG QaZZ.
Import Qb9n QBf.



Import FunctionalExtensionality PropExtensionality.
Definition f32(rws:list table_instance):=List.filter(fun r=>bool_decide(Yas r=32))rws.
Lemma in_f32 q rws:List.In q(f32 rws) <->List.In q rws /\Yas q=32.
Proof. unfold f32;rewrite filter_In;split;intros(I & B);split;[exact I|apply bool_decide_spec in B;exact B|exact I|apply bool_decide_spec;exact B]. Qed.
Lemma YeYq rws:YfM(f32 rws)=YfM rws.
Proof.
apply functional_extensionality;intros p;apply propositional_extensionality;split.
- intros(src & I & A & B);exists src;exact(conj(proj1(proj1(in_f32 src rws)I))(conj A B)).
- intros(src & I & A & B);exists src;exact(conj(proj2(in_f32 src rws)(conj I B))(conj A B)).
Qed.
 
Lemma YfPW {F}(u:state 64 F)tx floor log buf address prior c:
YM3 u tx floor log buf address prior c ->
exists hp outer rows,(forall ptr,YfM rows ptr <->YfM prior ptr) /\
w2n floor<=w2n hp /\Yv outer=address /\Ym1 u tx hp log buf outer rows /\
YwZ u log c outer rows /\Ykv u log c hp outer /\YUH u tx log c hp rows /\
forall r,List.In r rows ->Yas r=32.
Proof.
intros(hp & outer & rows & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
exists hp,outer,(f32 rows);rewrite YeYq.
split;[exact Reg|split;[exact Grow|split;[exact Id|]]].
split.
- destruct Dir as(Ts & Os & Bs & Al & H & Lim & J & C & (Ro & OL & Rows & Ap) & Own).
refine(conj Ts(conj Os(conj Bs(conj Al(conj H(conj Lim(conj J(conj C(conj(conj Ro(conj OL(conj _ _)))_))))))))).
+ intros r I;exact(Rows r(proj1(proj1(in_f32 r rows)I))).
+ intros r q Ir Iq;exact(Ap r q(proj1(proj1(in_f32 r rows)Ir))(proj1(proj1(in_f32 q rows)Iq))).
+ rewrite YeYq;exact Own.
- split;[unfold YwZ in *;rewrite YeYq;exact Ptr|split;[exact Keys|split]].
+ intros r I;exact(Inner r(proj1(proj1(in_f32 r rows)I))).
+ intros r I;exact(proj2(proj1(in_f32 r rows)I)).
Qed.
Theorem YiTc {F}(s u v:state 64 F)tx floor log buf address prior(n:word 64)cnt(A:word 64 -> word 64 -> Prop):
mapped s ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n n<=YbC ->
YrX s log(w2n n)A ->
(forall(deleting:bool)en hp outer rows tab key,reached journal_body u(Yh(if deleting then guestFn_htab_del else guestFn_htab_set))en ->
Yl en=Yl(set_global journal_key(ValWord(cnt-n2w 1)%w)u) ->(forall r,List.In r rows ->Yas r=32) ->
Ym1 en tx hp log buf outer rows ->Yv outer=address ->
(forall ptr,YfM rows ptr <->YfM prior ptr) ->Yag6 s en tx log ->tab<>address ->A tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(YbeD en tx hp log outer rows \/exists src,List.In src rows /\tab=Yv src)) ->
reached(Yh guestFn_state_restore)s journal_body u ->
FLOOKUP(globals u)journal_key=Some(ValWord cnt) ->0<w2n cnt<=w2n n ->
YM3 u tx floor log buf address prior(w2n cnt) ->Yag6 s u tx log ->
evaluate(journal_body,u)=(None,v) ->
Yag6 u v tx log /\YM3 v tx floor log buf address prior(w2n(cnt-n2w 1)%w).
Proof.
intros M Tx Ord Low Cap Hist Targets Visit Cnt Range Seed Keep Body.
destruct(classic(Yj u(YgA log(cnt-n2w 1)%w)0=Word address))as[Target|Other].
{ exact(YkTx u v tx floor log buf address prior cnt(path_mapped _ _ _ _ M Visit)Tx Ord Low ltac:(lia)Cnt Seed Target Body). }
destruct(YfPW u tx floor log buf address prior _ Seed)as(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner & W32).
pose proof(path_mapped _ _ _ _ M Visit)as Mu;pose proof Dir as(_ & _ & _ & _ & _ & _ & J & _ & (R & L & _) & _).
pose proof(Yil u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite <-Id in Ord;lia).
destruct(YbxS u v log cnt(proj1 Mu)J Cnt(proj1 Range)Body)as(en & fin & out & T & K & Before & After & Branch).
pose proof(YeCX s u log(w2n cnt)(w2n n)A Hist ltac:(lia)Cap ltac:(pose proof(w2n_lt hp);lia) (fun x Cell=>Keep x(or_intror Cell)))as Current.
assert(Lt:w2n(cnt-n2w 1)%w<w2n cnt)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cnt);lia);change(w2n cnt-1<w2n cnt);lia).
destruct(Current _ Lt)as(tab & key & val & Tab0 & Key0 & Val0 & Allowed).
rewrite Tab0 in T;rewrite Key0 in K;assert(Distinct:tab<>address)by(congruence).
assert(Off:~Ya en(strlit "t")address).
{ unfold Ya;rewrite T;intro E;injection E as E;congruence. }
pose proof(Ydq5 u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:Yag6 s en tx log).
{ intros x Cell;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)Before)(Keep x Cell)). }
assert(Mem:memory en=memory u)by(exact(f_equal(@memory 64 F)Before)).
assert(HistEn:YUH en tx log(w2n cnt)hp rows)by(unfold YUH,Ykv,Yj;rewrite Mem;exact Inner).
assert(RecT:Yj en(YgA log(cnt-n2w 1)%w)0=Word tab)by(unfold Yj;rewrite Mem;exact Tab0).
assert(RecK:Yj en(YgA log(cnt-n2w 1)%w)8=Word key)by(unfold Yj;rewrite Mem;exact Key0).
assert(Result:exists top rs,w2n hp<=w2n top /\(forall ptr,YfM rs ptr <->YfM rows ptr) /\
Ym1 fin tx top log buf outer rs /\Yag6 en fin tx log /\YUH fin tx log(w2n(cnt-n2w 1)%w)top rs).
{ destruct Branch as[(At & Del)|(At & SetRun & V)].
all:pose proof(path_mapped _ _ _ _ Mu At)as Me.
- pose proof(Targets true en hp outer rows tab key At Before W32 Den Id Registry Entry Distinct Allowed T K)as Kind.
apply(Ygst en fin tx hp log buf outer rows(w2n cnt)(cnt-n2w 1)%w tab key out Den Tx TxEnd Low ltac:(lia)Me Lt ltac:(lia)HistEn RecT RecK T K).
+ destruct Kind as[E|(src & I & EQ)];[left;exact E|right;exists src;auto].
+ right;exact Del.
- rewrite Val0 in V;pose proof(Targets false en hp outer rows tab key At Before W32 Den Id Registry Entry Distinct Allowed T K)as Kind.
apply(Ygst en fin tx hp log buf outer rows(w2n cnt)(cnt-n2w 1)%w tab key out Den Tx TxEnd Low ltac:(lia)Me Lt ltac:(lia)HistEn RecT RecK T K).
+ destruct Kind as[E|(src & I & EQ)];[left;exact E|right;exists src;auto].
+ left;exists val;auto. }
destruct Result as(top & rs & More & Reg & Done & Saved & FinalKeys).
assert(Word:Yag6 u v tx log).
{ intros x Cell;change(memory(Yl v)x=memory u x);rewrite After;change(memory fin x=memory u x);rewrite(Saved x Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(Below:w2n(cnt-n2w 1)%w<w2n cnt)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cnt);lia);change(w2n cnt-1<w2n cnt);lia).
split;[exact Word|];exists top,outer,rs;refine(conj _(conj(N.le_trans _ _ _ Grow More)(conj Id(conj(Ybay fin v _ _ _ _ _ _ After Done)(conj _(conj _ _)))))).
- intro p;rewrite Reg;apply Registry.
- pose proof(Ye07 u v log(w2n cnt)outer rows ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) (fun x Cell=>Word x(or_intror Cell))Ptr)as Pres.
intros i I Target Flag;destruct(Pres i ltac:(lia)Target Flag)as(p & E & O);exists p;split;[exact E|apply(proj2(Reg p));exact O].
- refine(YJ7 u v log(w2n(cnt-n2w 1)%w) (w2n cnt)hp top outer outer ltac:(lia)eq_refl _ _ Keys).
+ intros i off I Offs;destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Pos & End).
unfold Yj;apply Word;right;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Offs;lia.
+ intros k0 Region;exact(Y5L hp outer k0 top Region More).
- unfold YUH,Ykv,Yj in FinalKeys|-*;rewrite(f_equal(@memory 64 F)After:memory v=memory fin);exact FinalKeys.
Qed.


 
End QcEV.

Module QMm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV.
Import QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QcEV.
Local Opaque Yi guestAst evaluate.
Definition Yb0i {F}(e w:state 64 F)tx floor log buf address prior(rn:word 64):=
reached(Yh guestFn_state_restore)e YEQ w /\memaddrs w=memaddrs e /\
exists count,w2n count<=w2n rn /\FLOOKUP(globals w)journal_key=Some(ValWord count) /\Yag6 e w tx log /\
YM3 w tx floor log buf address prior(w2n count).
 
Theorem YkLw {F}(e:state 64 F)(Q:state 64 F->Prop)tx floor log buf address prior rn(A:word 64->word 64->Prop):
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbC ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YM3 e tx floor log buf address prior(w2n rn) ->
YrX e log(w2n rn)A ->
(forall x y,Yl y=Yl x ->Q x ->Q y) ->Q e ->
(forall w count,witer Qj8.journal_guard journal_body e w ->Yb0i e w tx floor log buf address prior rn ->Q w ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
forall(deleting:bool)en hp outer rows tab key,reached journal_body(dec_clock w)(Yh(if deleting then guestFn_htab_del else guestFn_htab_set))en ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->(forall r,List.In r rows ->Yas r=32) ->
Ym1 en tx hp log buf outer rows ->Yv outer=address ->
(forall ptr,YfM rows ptr <->YfM prior ptr) ->Yag6 e en tx log ->tab<>address ->A tab key ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(YbeD en tx hp log outer rows \/exists src,List.In src rows /\tab=Yv src)) ->
(forall w count en fin rv(deleting:bool),witer Qj8.journal_guard journal_body e w ->Yb0i e w tx floor log buf address prior rn ->Q w ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)) ->
FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)) ->
(deleting=false ->exists value,Ya en(strlit "value")value) ->
reached journal_body(dec_clock w)(Yh(if deleting then guestFn_htab_del else guestFn_htab_set))en ->
evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->Q fin) ->
forall w,witer Qj8.journal_guard journal_body e w ->Yb0i e w tx floor log buf address prior rn /\Q w.
Proof.
intros M Tx Ord Low Cap N Seed Hist QF Qe TQ Step w Wi.
induction Wi as[|w wv r u Wi IH G Nz Tick B Rr].
- split;[|exact Qe].
split;[change(reached(Seq YEQ(panLang.Return(Const(n2w 0))))e YEQ e);eapply reached_child;[apply reached_root|apply seq_left_run]|].
split;[reflexivity|exists rn;split;[lia|split;[exact N|split;[intros x _;reflexivity|exact Seed]]]].
- destruct IH as(Hw & Qw);pose proof Hw as(At & Dw & count & Le & Count & Keep & Dir).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfQ journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
assert(Visit:reached(Yh guestFn_state_restore)e journal_body(dec_clock w))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ _ G Nz Tick)]).
destruct(Yaj1 w wv G Nz)as(snap & m & _ & Found & Pos).
rewrite Count in Found;injection Found as Em;subst m.
pose proof(path_mapped _ _ _ _ M Visit)as Mv.
destruct(YiTc e(dec_clock w)u tx floor log buf address prior rn count A M Tx Ord Low Cap Hist
ltac:(intros d en hp outer rows tab key At2 Fr2 W2;exact(TQ w count Wi Hw Qw Count ltac:(lia)d en hp outer rows tab key At2 Fr2 W2))
Visit Count ltac:(lia)(YevB w(dec_clock w)_ _ _ _ _ _ _ eq_refl Dir)Keep B)as(Delta & After).
assert(Hu:Yb0i e u tx floor log buf address prior rn).
{ split;[exact(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))|].
split;[destruct(evaluate_invariants _ _ _ _ B)as(Du & _);rewrite Du;exact Dw|].
exists(count-n2w 1)%w.
split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<=w2n rn);lia|].
split;[exact(Ye0Q _ _ count Mv Count B)|split;[intros x Cell;exact(eq_trans(Delta x Cell)(Keep x Cell))|exact After]]. }
split;[exact Hu|].
pose proof Dir as(hp & outer & rws & _ & _ & _ & Dr & _).
pose proof Dr as(_ & _ & _ & _ & _ & _ & Jl & _).
pose proof(path_mapped _ _ _ _ M At)as Mw.
destruct(YbxS(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en & fin & rv & T & K & FrEn & FrU & Branch).
pose proof(Ye0Q _ _ count Mv Count B)as Cu.
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w))by(rewrite<-(f_equal(@globals 64 F)FrU:globals u=globals fin);exact Cu).
apply(QF fin u FrU).
destruct Branch as[(Reach & Run)|(Reach & Run & Vl)].
+ exact(Step w count en fin rv true Wi Hw Qw Count ltac:(lia)FrEn T K ltac:(discriminate)Reach Run Cf).
+ refine(Step w count en fin rv false Wi Hw Qw Count ltac:(lia)FrEn T K _ Reach Run Cf).
intros _;lazymatch type of Vl with FLOOKUP _ _=Some(Val ?g)=>exists(theWord g);unfold Ya;rewrite Vl;destruct g;reflexivity end.
Qed.
End QMm.

Module QNU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV.
Import QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE Qx2 QF7 QBQ QBf.
Import QNN QcEV.
Import QMm QGZ QGG.
Local Opaque Yi guestAst evaluate.
 
Theorem Ylw3 {F}(e w en:state 64 F)tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first
hp outer rws tab key:
w2n tx+72<=w2n address ->Yb0i e w tx floor log kbuf address prior rn ->
Yc6X w bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->(forall r,List.In r rws ->Yas r=32) ->
Ym1 en tx hp log kbuf outer rws ->Yv outer=address ->
(forall ptr,YfM rws ptr <->YfM prior ptr) ->Yag6 e en tx log ->tab<>address ->
Yvx e tx address prior tab key ->Ya en(strlit "t")tab ->
YbeD en tx hp log outer rws \/exists src,List.In src rws /\tab=Yv src.
Proof.
intros Ord Hf(Rw & OH & DE)Count FrEn W32 Dir Id Reg Pres Ne Known T.
destruct Known as[(off & Ioff & _ & Sl)|[Eo|Rg]];[|contradiction|].
2:{ right;destruct(proj2(Reg tab)Rg)as(src & I & A & _);exists src;exact(conj I(eq_sym A)). }
left.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
pose proof Dir as(_ & Os & _ & Al & He & Lim & _ & _ & (Ro & OL & Rows & ApR) & _).
assert(Hw:Yo w hp)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE in He;exact He).
pose proof Rw as(hq & old & fresh & warm & Lay).
pose proof Lay as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _ & Bnd).
pose proof(Yc7 w hp hq Hw Hq)as E;subst hq.
destruct(OH hp count Hw Count off Ioff)as(r & Sr & Tr & Ap & _).
assert(Txw:forall o0,o0+8<=72 ->Yj en tx o0=Yj e tx o0).
{ intros o0 O;unfold Yj;apply Pres;left;unfold YA;rewrite Yq by(pose proof(w2n_lt address);lia);lia. }
assert(O8:off+8<=72)by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia).
assert(Er:tab=Yv r).
{ pose proof(Txw off O8)as X;rewrite Sl in X;unfold Yj in X,Sr;rewrite Mem,Sr in X;injection X as X;exact(eq_sym X). }
subst tab.
exists r;split;[exact T|split;[exact(proj1(Yhs w en hp r Mem Dom Byt Tr))|]].
pose proof(Y1D w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
assert(Trout:YaM w hp outer)by exact(Yhs en w hp outer(eq_sym Mem)(eq_sym Dom)(eq_sym Byt)Ro).
assert(Osw:Yj w tx 32=Word(Yv outer))by(unfold Yj in *;rewrite<-Mem;exact(proj2 Os)).
destruct(Yaa0 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay Osw Trout)as(Io & Dout).
assert(Dirw:Ym1 w tx hp log kbuf outer rws).
{ pose proof(Yil _ hp outer _ _ Ro(or_introl(conj eq_refl eq_refl)))as Header.
refine(Ybaz en w tx hp hp log kbuf outer rws Dir ltac:(rewrite<-Id in Ord;lia)Hw Al(conj(N.le_refl _)Lim)_
(eq_sym Dom)(eq_sym Byt)_).
- intros k Ik;rewrite Gl,FLOOKUP_UPDATE;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]];reflexivity.
- intros b0 n0 a _ _;rewrite Mem;reflexivity. }
destruct(DE hp outer rws Hw Id Reg Dirw hp old fresh warm Lay)as(Gx & Nx).
intros b len c k Rg0 Seg.
destruct Rg0 as[[(-> & ->)|[So|(r0 & I0 & S0)]]|(-> & ->)].
- assert(Otx:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
exact(proj2(proj1 Gr r Ir)tx 72 c k Otx Seg).
- exact(proj2 Gr r outer Ir Io(Dout off r Ioff Sr)b len c k So Seg).
- assert(If0:List.In r0(List.filter(fun q=>bool_decide(Yas q=32))rws))by(apply filter_In;split;[exact I0|apply bool_decide_spec;exact(W32 r0 I0)]).
assert(Ir':List.In r(List.filter(fun q=>bool_decide(Yas q=32))rws++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
assert(I0':List.In r0(List.filter(fun q=>bool_decide(Yas q=32))rws++(old++fresh)++warm))by(apply in_or_app;left;exact If0).
exact(proj2 Gx r r0 Ir' I0'(fun E0=>Nx r0 r If0 Ir(eq_sym E0))b len c k S0 Seg).
- exact(Ap log YH c k(conj eq_refl eq_refl)Seg).
Qed.
End QNU.

Module QN2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qli Qaq.
Import QLJ QEF.
Import QMV.
Import QFN QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QNc QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Local Opaque Yi guestAst evaluate.
Theorem YkTE {F}(e w en fin:state 64 F)tx floor log kbuf address prior rn count rv(deleting:bool)bs pl rows n bo arr builder msg fence first:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbC ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YM3 e tx floor log kbuf address prior(w2n rn) ->
YrX e log(w2n rn)(Yvx e tx address prior) ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
witer Qj8.journal_guard journal_body e w ->Yb0i e w tx floor log kbuf address prior rn ->Yc6X w bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(YgA log(count-n2w 1)%w)0)) ->
FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(YgA log(count-n2w 1)%w)8)) ->
(deleting=false ->exists value,Ya en(strlit "value")value) ->
evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->
Yc6X fin bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf(Rw & OH & DE)Count Pos FrEn T K V Run Cf.
destruct Hf as(At & Dw & cnt & Le & Cnt & Keep & Dfull).
rewrite Count in Cnt;injection Cnt as Ec;subst cnt.
destruct Dfull as(hp & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & OutSlot & Base & Al & H & Lim & Jl & JC & SD & Owned).
pose proof SD as(Ro & OuterLog & RowsF & ApartR).
set(f32:=List.filter(fun r=>bool_decide(Yas r=32))).
pose proof(DE hp outer rws H Id Reg Dir)as Ext.
assert(InF:forall q,List.In q(f32 rws) <->List.In q rws /\Yas q=32)
by(intros q;unfold f32;rewrite filter_In;split;intros(I & B);split;[exact I|apply bool_decide_spec in B;exact B|exact I|apply bool_decide_spec;exact B]).
pose proof(path_mapped _ _ _ _ M At)as Mw.
assert(Me:mapped en)by(split;[exact(eq_trans(f_equal(@code 64 F)FrEn:code en=code w)(proj1 Mw))|exact(eq_trans(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs w)(proj2 Mw))]).
assert(CapC:w2n count<=YbC)by lia.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt(Yv outer));lia).
pose proof(YeCX e(dec_clock w)log(w2n count)(w2n rn)_ Hist Le Cap Fit(fun x Cx=>Keep x(or_intror Cx)))as Hd.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Hd _ Lt)as(tab & key & old & Tab & Key & _ & Known).
assert(Tab':Yj w(YgA log(count-n2w 1)%w)0=Word tab)by exact Tab.
assert(Key':Yj w(YgA log(count-n2w 1)%w)8=Word key)by exact Key.
assert(Tt:Ya en(strlit "t")tab)by(unfold Ya;rewrite T,Tab';reflexivity).
assert(Ken:Ya en(strlit "key")key)by(unfold Ya;rewrite K,Key';reflexivity).
assert(Region:forall r0 hp0,Ykv w log(w2n count)hp0 r0 ->Yv r0=tab ->YV5 hp0 r0 key).
{ intros r0 hp0 Rk Ea;destruct(Rk _ Lt ltac:(rewrite Tab',Ea;reflexivity))as(k0 & K0 & G0);rewrite Key' in K0;injection K0 as Ek;subst k0;exact G0. }
assert(DirFin:forall L,YtL fin bs pl rows n bo arr tx log builder msg fence first L ->
(forall q,List.In q(f32 rws) ->exists q',List.In q' L /\Yv q'=Yv q) ->
YcOt fin bs pl rows n bo arr tx log builder msg fence first kbuf address prior).
{ intros L ExtL Cover hpf outerf rwsf Hf Idf Regf Dirf.
apply(YfWk fin _ _ _ _ _ _ _ _ _ _ _ _ L _ ExtL).
- intros q Iq;apply filter_In in Iq as(Iq & Bq);apply bool_decide_spec in Bq.
assert(Rq:YfM rwsf(Yv q))by(exists q;exact(conj Iq(conj eq_refl Bq))).
destruct(proj2(Reg _)(proj1(Regf _)Rq))as(q0 & I0 & A0 & B0).
destruct(Cover q0(proj2(InF q0)(conj I0 B0)))as(q' & I' & A');exists q';split;[exact I'|rewrite A',A0;reflexivity].
- intros q hq Iq Hq;apply filter_In in Iq as(Iq & _);pose proof Dirf as(_ & _ & _ & _ & Hf' & _ & _ & _ & (_ & _ & RowsFf & _) & _).
pose proof(Yc7 fin hpf hq Hf' Hq)as E;subst hq;exact(proj1(proj1(RowsFf q Iq))). }
assert(SameCover:forall q,List.In q(f32 rws) ->exists q',List.In q' (f32 rws) /\Yv q'=Yv q)by(intros q I;exists q;auto).
destruct Known as[(off & Ioff & _ & Sl)|[Eo|Rg]].
-  
assert(Txe:Yj w tx off=Word tab).
{ unfold Yj;rewrite Keep;[exact Sl|left;unfold YA;rewrite Yq by(pose proof(w2n_lt address);cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);
cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
assert(Target:Yj w(YgA log(count-n2w 1)%w)0=Yj w tx off)by(rewrite Tab',Txe;reflexivity).
destruct(OH hp count H Count off Ioff)as(r & Sr & Tr & Ap & HistR).
assert(Er:Yv r=tab)by(rewrite Txe in Sr;injection Sr as E;exact(eq_sym E)).
assert(RfO:Yak fin bs pl rows n bo arr tx log builder msg fence first /\Yte fin tx log).
{ destruct deleting;[exact(YjZ3 w en fin bs pl rows n bo arr tx log builder msg fence first count rv off Rw OH Before After Low CapC Count Pos FrEn T Me Ioff Target Run Cf)|].
exact(Yj0b w en fin bs pl rows n bo arr tx log builder msg fence first count rv off Rw OH Before After Low CapC Count Pos FrEn T K(V eq_refl)Me Ioff Target Run Cf). }
destruct RfO as(Rf & OHf);split;[exact Rf|split;[exact OHf|]].
apply(DirFin(f32 rws));[|exact SameCover].
refine(Ygoc w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)r key deleting Rw Ext _ _ _ Before After FrEn
ltac:(rewrite Er;exact Tt)Ken V Me Run).
+ intros hq o f wa Lay;pose proof Lay as(Hq & _);pose proof(Yc7 w hp hq H Hq)as E;subst hq.
exact(Y1D w bs pl rows n bo arr tx log builder msg fence first hp o f wa off r Lay Ioff Sr Tr).
+ intros hq Hq;pose proof(Yc7 w hp hq H Hq)as E;subst hq;exact Tr.
+ intros _ hq Hq;pose proof(Yc7 w hp hq H Hq)as E;subst hq;exact(Region r hp HistR Er).
-  
assert(Er:Yv outer=tab)by(rewrite Id;exact(eq_sym Eo)).
assert(Os:Yj w tx 32=Word(Yv outer))by exact(proj2 OutSlot).
assert(Target:Yj w(YgA log(count-n2w 1)%w)0=Yj w tx 32)by(rewrite Tab',Os,Er;reflexivity).
assert(TrW:forall hq,Yo w hq ->YaM w hq outer)by(intros hq Hq;pose proof(Yc7 w hp hq H Hq)as E;subst hq;exact Ro).
assert(Ap:Yat(fun b n0=>b=log /\n0=YH)outer)by exact(YHK w hp log outer Ro OuterLog).
assert(HW:forall hq,Yo w hq ->Ykv w log(w2n count)hq outer)by(intros hq Hq;pose proof(Yc7 w hp hq H Hq)as E;subst hq;exact Keys).
destruct(YjXb w en fin bs pl rows n bo arr tx log builder msg fence first count rv outer deleting Rw OH Before After Low CapC Count Pos
Os TrW Ap HW FrEn T K V Me Target Run Cf)as(Rf & OHf).
split;[exact Rf|split;[exact OHf|]].
apply(DirFin(f32 rws));[|exact SameCover].
refine(Ygoc w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)outer key deleting Rw Ext _ TrW _ Before After FrEn
ltac:(rewrite Er;exact Tt)Ken V Me Run).
+ intros hq o f wa Lay;pose proof Lay as(Hq & _);pose proof(Yc7 w hp hq H Hq)as E;subst hq.
exact(proj1(Yaa0 w bs pl rows n bo arr tx log builder msg fence first hp o f wa outer Lay Os Ro)).
+ intros _ hq Hq;pose proof(Yc7 w hp hq H Hq)as E;subst hq;exact(Region outer hp Keys Er).
-  
destruct(proj2(Reg tab)Rg)as(src & Isrc0 & Asrc & Bsrc).
assert(Isrc:List.In src(f32 rws))by exact(proj2(InF src)(conj Isrc0 Bsrc)).
assert(Ts':Ya en(strlit "t")(Yv src))by(rewrite Asrc;exact Tt).
destruct(YjeY w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)src key deleting Rw OH Ext Isrc LogOwn Before After Low CapC
Count Pos FrEn Ts' Ken V Me Run Cf)as(Rf & OHf).
split;[exact Rf|split;[exact OHf|]].
destruct(YjeX w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)src key deleting Rw Ext Isrc
ltac:(intros hq Hq;pose proof(Yc7 w hp hq H Hq)as E;subst hq;exact(proj1(RowsF src Isrc0)))
ltac:(intros _ hq Hq;pose proof(Yc7 w hp hq H Hq)as E;subst hq;exact(Region src hp(proj2(Inner src Isrc0))Asrc))
Before After FrEn Ts' Ken V Me Run)as(r' & Ida & ExtF).
apply(DirFin _ ExtF).
intros q Iq;destruct(bool_decide(Yv q=Yv src))eqn:B.
+ apply bool_decide_spec in B;exists r';split;[left;reflexivity|rewrite Ida,B;reflexivity].
+ exists q;split;[right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]|reflexivity].
Qed.
 
End QN2.

Module QLt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw Qge QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi QnS.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Local Opaque Yi guestAst evaluate.
Theorem Yj0d {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yoi(Yv r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r)key(Yas r) ->
Yat(fun b n0=>b=log /\n0=YH)r ->88<=w2n log ->w2n log+YH<=w2n hp ->c<=YbC ->
Ykv s log c hp r ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
exists stop r',Yo t stop /\w2n hp<=w2n stop /\Yv r'=Yv r /\YaM t stop r' /\
Ykv t log c stop r' /\Yat(fun b n0=>b=log /\n0=YH)r' /\
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split;[exact(YbO4 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit JK M T K V Run)|].
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->Yj t(YgA log i)off=Yj s(YgA log i)off).
{ intros i off I Off;unfold Yj;apply(YF4 s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(Yxp log i ltac:(lia)Fit)as(Pos & End).
exists log,YH;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(YeZ _ r)Away log YH(conj eq_refl eq_refl)).
- unfold YA;rewrite Yq by lia;destruct Off as[->| ->];lia. }
destruct(Yoy s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(Y8U s t hp r key value ret R H Al Limit JK M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(YpT t hp stop r(proj1 Span)Same)|]]]].
split;[exact(YJ7 s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>Y5L hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(YJ7 s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame
(fun k Rg=>YdB0 t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(YaMf t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(YaMf t X r hp stop ns ord AX BX Grown).
Qed.
Lemma YaCN {F}(w fin:state 64 F)tx log hp count stop c:
Yo w hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n c<=w2n count ->Yte w tx log ->
Yo fin stop ->w2n hp<=w2n stop ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->
memaddrs fin=memaddrs w ->be fin=be w ->
(forall off r0,List.In off[16;48;64] ->Yj w tx off=Word(Yv r0) ->YaM w hp r0 ->
forall b len x,YV r0 b len ->YA b len x ->memory fin x=memory w x) ->
(forall o0,o0+8<=72 ->Yj fin tx o0=Yj w tx o0) ->
(forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->Yj fin(YgA log i)o0=Yj w(YgA log i)o0) ->
Yte fin tx log.
Proof.
intros H Count Le OH Pst Grow Cf D B SegKeep TxKeep JKeep hp' jn' H' C' off Ioff.
pose proof(Yc7 fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
destruct(OH hp count H Count off Ioff)as(r0 & S0 & T0 & A0 & K0).
exists r0;split;[rewrite TxKeep by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);exact S0|].
split;[exact(YpT fin hp stop r0 Grow(Yed w fin hp r0 T0 D B(SegKeep off r0 Ioff S0 T0)))|].
split;[exact A0|].
refine(YJ7 w fin log(w2n c)(w2n count)hp stop r0 r0 Le eq_refl _
(fun k Rg=>Y5L hp r0 k stop Rg Grow)K0).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
Import QEb.
 
Theorem Yj0c {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first c rv off key value:
Yak en bs pl rows n bo arr tx log builder msg fence first ->Yte en tx log ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n c<=YbC ->
FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] ->
(forall hp r,Yo en hp ->Yj en tx off=Word(Yv r) ->YaM en hp r ->
Yoi(Yv r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcT(table_arrays_at r))(table_stride r)key(Yas r)) ->
Ya en(strlit "t")(theWord(Yj en tx off)) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->mapped en ->
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->
Yak fin bs pl rows n bo arr tx log builder msg fence first /\Yte fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Ioff RQ T0 K V Me Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp c H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(T:Ya en(strlit "t")(Yv r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+YH<=w2n hp)by lia.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y1D en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
Ynz base bytes(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r) ->
YA base bytes a ->memory fin a=memory en a).
{ intros base bytes a B1 B2 B3 Out Cell;apply(YF4 en fin hp r key value rv a(proj1 Tr)H Lim Me T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yj fin tx o0=Yj en tx o0).
{ intros o0 O;unfold Yj;destruct(Bnd tx 72 Otx)as(L1 & L2 & L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(YeZ _ r)ApO tx 72 Otx)|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->Yj fin(YgA log i)o0=Yj en(YgA log i)o0).
{ intros i o0 I Oo;unfold Yj;destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
apply(FS log YH);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(YeZ _ r)Ap log YH(conj eq_refl eq_refl))|].
unfold YA;rewrite Yq by lia;destruct Oo as[->| ->];lia. }
destruct(Yj0d en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields
(match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end)
r hp key value rv(w2n c)Rw ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)
ltac:(cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)
Tr H Al Lim(RQ hp r H Sr Tr)Ap Low LogHp Cap Hist Me T K V Run)
as(Rf & stop & r' & Pst & Grow & Ida & Tf & Kf & ApJ' & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(Yc7 fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp c H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(Y1D en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(Ycc8 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(Yc0y en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+ apply(YpT fin hp stop r2 Grow).
apply(Yed en fin hp r2 Tr2 Dfin Bfin).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L & W & Wide & Rep).
destruct(Ycu en hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(FS b len x Lb Ln Eb(proj1(YeZ _ r)A12 b len Seg)Cell).
+ split;[exact Ap2|].
refine(YJ7 en fin log(w2n c)(w2n c)hp stop r2 r2(N.le_refl _)eq_refl _
(fun k Rg=>Y5L hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
End QLt.

Module QNd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import QaT Qa9 QaI QeE Qjc QrK.
Import QEb QzN QqH QJl Qjo QaL.
Import QJB QDl QFW Qoi.
Import QkQ QnD.
Import QNl.
Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt Qge QnS.
Local Opaque Yi guestAst evaluate.
 
Lemma YdKi {F}(s z en:state 64 F)tx log hp top n:
Yte s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->Yo s hp ->
YwP s z hp log ->memaddrs z=memaddrs s ->be z=be s ->Yo z top ->w2n hp<=w2n top ->
w2n log+YH<=w2n tx ->w2n tx+72<=w2n hp ->
(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)top outer) ->
Yl en=Yl(set_global journal_key(ValWord(n+n2w 1)%w)z) ->w2n n+1<dimword 64 ->
Yte en tx log.
Proof.
intros OH Cs Hs Older Dz Bz Hz Grow LogTx TxHp RetZ FrEn Fit hq jn Hq Cq off Ioff.
assert(Mem:memory en=memory z)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs z)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be z)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals z |+(journal_key,ValWord(n+n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yo en top)by(unfold Yo in *;rewrite Gl,FLOOKUP_UPDATE;exact Hz).
pose proof(Yc7 en top hq Hen Hq)as E;subst hq.
rewrite Gl,FLOOKUP_UPDATE in Cq;injection Cq as Ej;subst jn.
destruct(OH hp n Hs Cs off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(Keep:forall b len x,(forall c k,YV r c k ->True) ->w2n b+len<=w2n hp ->YS b len log YH ->
YA b len x ->memory en x=memory s x).
{ intros b len x _ Bl Sp Cell;rewrite Mem;apply Older;[unfold YA in Cell;lia|intro Q;unfold YS,YA in *;lia]. }
assert(O8:off+8<=72)by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia).
exists r;split.
- unfold Yj in *;rewrite(Keep tx 72 _(fun _ _ _=>I)TxHp ltac:(unfold YS;lia));[exact Sr|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact Ap|]].
+ apply(YpT en hp top r Grow).
apply(Yed s en hp r Tr ltac:(rewrite Dom;exact Dz)ltac:(rewrite Byt;exact Bz)).
intros b len x Seg Cell;destruct(proj1 Tr)as(L & W & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(Keep b len x(fun _ _ _=>I)Eb(YcfD _ _ _ _(Ap log YH b len(conj eq_refl eq_refl)Seg))Cell).
+ assert(Wn:w2n(n+n2w 1)%w=w2n n+1)by(rewrite Yq by lia;reflexivity).
rewrite Wn;refine(YJ7 z en log(w2n n+1)(w2n n+1)top top r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)(RetZ r Tr Hist)).
intros i o0 _ _;unfold Yj;rewrite Mem;reflexivity.
Qed.
Import QrK Qav Qt5 Qah Qba QCQ.
Definition Ybtm f:=Ydm f && negb(existsb(fun m=>bool_decide(f=strlit m))["state_fresh_tx";"jset";"jdel";"state_restore";"process_withdrawals";
"set_account";"set_storage";"destroy_storage";"set_transient_storage";"set_code";"frame_epilogue";"finish_child";"process_message";"process_create_message";
"process_unchecked_system_transaction";"process_checked_system_transaction";"process_transaction";"execute_block";"destroy_account";"modify_state_commit";
"clear_account_preserving_balance";"op_sstore";"op_tstore";"set_delegation";"run_frames";"start_child";"create_finish";"process_message_call";
"process_general_purpose_requests";"move_ether";"create_ether";"set_account_balance";"increment_nonce";"op_dispatch";"depth0_prepare";"generic_create";
"generic_call";"op_selfdestruct";"frame_prologue";"op_create";"op_create2";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"frame_start"]).
Example jn_set_check:forallb(Qah.entry_ok journal_key Ybtm)(functions guestAst) && keeps_key journal_key Ybtm(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yk8p {F}(en u:state 64 F)r:code en=Yi ->evaluate(Yh guestFn_htab_set,en)=(r,u) ->
FLOOKUP(globals u)journal_key=FLOOKUP(globals en)journal_key.
Proof. intros C Run;pose proof jn_set_check as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yao _ _ Closed(_,en)C Checked _ _ Run). Qed.
Lemma YcS3 {F}(x y:state 64 F)tx log:memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Yte x tx log ->Yte y tx log.
Proof.
intros Mem Gl Dom Byt Hx hp jn H C off Io.
destruct(Hx hp jn ltac:(unfold Yo in *;rewrite<-Gl;exact H)ltac:(rewrite<-Gl;exact C)off Io)as(r & S & T & A & K).
exists r;split;[unfold Yj in *;rewrite Mem;exact S|split;[exact(Yhs x y hp r Mem Dom Byt T)|split;[exact A|]]].
refine(YJ7 x y log(w2n jn)(w2n jn)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)K).
intros i o0 _ _;unfold Yj;rewrite Mem;reflexivity.
Qed.
Lemma Yfro {F}(z z1:state 64 F)nj:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj) ->
evaluate(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]),z)=(None,z1) ->
Yl z1=Yl(set_global journal_key(ValWord(nj+n2w 1)%w)z) /\locals z1=locals z /\code z1=code z.
Proof.
intros N E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(Ad:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(nj+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite Ad in E;destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
split;[reflexivity|split;reflexivity].
Qed.
 



Import QG4.
Lemma Yi1g:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Example jn_del_check:forallb(Qah.entry_ok journal_key Ybtm)(functions guestAst) && keeps_key journal_key Ybtm(Yh guestFn_htab_del)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yiob {F}(en u:state 64 F)r:code en=Yi ->evaluate(Yh guestFn_htab_del,en)=(r,u) ->
FLOOKUP(globals u)journal_key=FLOOKUP(globals en)journal_key.
Proof. intros C Run;pose proof jn_del_check as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yao _ _ Closed(_,en)C Checked _ _ Run). Qed.
End QNd.

Module QcXh.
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
Import Qak QaI QcD QWF Qaf Qat Qag Qbe QfI QT QFe QY.
Import QG Qaa Qvy Qdf Qbv QaP Qav QaW.
Import QazD Qbs QcE QKy Qc0 Qam QaB QaZ.
Import Qq8 QaL QZ QaJ.
Import QG4.
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Import QZ.
Import QFW Qdk Qc9 QaI Qat.
Import Qbe QaB QT Q8d QU QaD QrK QQ QbD QJ Qac Qe4 QN Qad Qae.

Import QEF.
Import QG4 QbhS QbjC Qay2 QbhR QapY QyX Qag QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QaHU Qbzb Qb9m QbSu Qge Qth Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YkkE {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->w2n log+YH<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(YaHX deleting tail)s ->evaluate(YaHX deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
globals z=globals s /\Yb1V z(YgA log n)table copy(YaxT deleting flag)old /\
(forall i off,w2n i<w2n n ->off+8<=32 ->Yj z(YgA log i)off=Yj s(YgA log i)off) /\Yva(YanB(YgA log n))(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(YaHY s log n J N)as Addr.
unfold YaHX in At,Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Sh & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(YgA log n))s)in *.
destruct(Yxp log n Room Fit)as(Pos & End).
destruct(Ygd2 root start en last deleting tail(YgA log n)table copy flag old ret ltac:(lia)
ltac:(apply YaS)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z & Next & Final & Names & Payload & Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
split;[|exact Away].
intros i off Earlier Size;destruct(Yxp log i ltac:(lia)Fit)as(I & Ei).
unfold Yj;apply Away;unfold YanB;rewrite Yq by lia;lia.
Qed.
End QcXh.

Module QNV.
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
Import Qak QaI QcD QWF Qaf Qat Qag Qbe QfI QT QFe QY.
Import QG Qaa Qvy Qdf Qbv QaP Qav QaW.
Import QazD Qbs QcE QKy Qc0 Qam QaB QaZ.
Import Qq8 QaL QZ QaJ.
Import QG4.
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Import QZ.
Import QFW Qdk Qc9 QaI Qat.
Import Qbe QaB QT Q8d QU QaD QrK QQ QbD QJ Qac Qe4 QN Qad Qae.

Import QEF.
Import QG4 QbhS QbjC Qay2 QbhR QapY QyX Qag QlE Qr3 Qar Qim Qcd Qaf Qgh Qs5 QY.
Import QaHU Qbzb Qb9m QbSu Qge Qth Qbl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcXh.
Definition YcwC {F}(s t:state 64 F):=forall arg,List.In arg[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals t)arg=FLOOKUP(locals s)arg.
Lemma YjkL {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:
w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(Yagi(Yb8h deleting)tail)s ->evaluate(Yagi(Yb8h deleting)tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s /\globals z=globals s /\Yb1V z slot table copy(YaxT deleting flag)old /\
Yva(YanB slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:Yb8h deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(YaxT deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[YaxT eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[Yagi fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At =>
let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in
destruct(YaB(Store(YaBZ off)exp)_ st t ret eq_refl Run)as(u & Write & Tail);
let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;
let A:=fresh "Address" in assert(A:eval st(YaBZ off)=Some(ValWord(slot+n2w off)%w))by
(apply Ycqd;unfold Ya in *;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;exact R);
let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;reflexivity]);
let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(YaR4 _ _ _ _ _ _ A V Write)as(_ & Hit & Miss);
let Global:=fresh "G" in pose proof(proj2(Ybi _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(Ybi _ _ _ _ Write))as Eq;clear Run At Write A V)
in repeat lazymatch goal with Run:evaluate(Seq(Store(YaBZ ?off)?e)?q,?st)=_,At:reached ?root ?start(Seq(Store(YaBZ ?off)?e)?q)?st |- _ =>
lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e(YaxT deleting flag)Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z,Ev:evaluate(tail,?z)=_ |- _=>exists z;refine(conj At(conj Ev(conj _(conj _(conj _ _)))))end.
all:try solve[congruence].
all:try solve[unfold Yb1V,Yj;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia)end]].
all:intros a Outside;unfold YanB in Outside;
repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intros ->;apply Outside;rewrite Yq by lia;lia)end].
Qed.
Theorem YkkD {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->w2n log+YH<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(YaHX deleting tail)s ->evaluate(YaHX deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\
globals z=globals s /\Yb1V z(YgA log n)table copy(YaxT deleting flag)old /\
(forall i off,w2n i<w2n n ->off+8<=32 ->Yj z(YgA log i)off=Yj s(YgA log i)off) /\Yva(YanB(YgA log n))(memory s)(memory z) /\YcwC s z.
Proof.
intros J N Room Fit T K O At Run;pose proof(YaHY s log n J N)as Addr.
unfold YaHX in At,Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Sh & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(YgA log n))s)in *.
destruct(Yxp log n Room Fit)as(Pos & End).
destruct(YjkL root start en last deleting tail(YgA log n)table copy flag old ret ltac:(lia)
ltac:(apply YaS)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z & Next & Final & Loc & Names & Payload & Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
split;[|split;[exact Away|]].
2:{ intros arg I;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
intros i off Earlier Size;destruct(Yxp log i ltac:(lia)Fit)as(I & Ei).
unfold Yj;apply Away;unfold YanB;rewrite Yq by lia;lia.
Qed.
Theorem Yf4G {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->
reached root start(YaBt deleting tail)s ->evaluate(YaBt deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s Ya5A=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n hp+w2n bytes<=w2n(Yaa hp bytes)<=w2n Yy /\Yo z(Yaa hp bytes) /\(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)(Yaa hp bytes)outer) /\YwP s z hp log /\globals z=globals s |+(strlit "heap_ptr",ValWord(Yaa hp bytes)) /\YcwC s z.
Proof.
intros M H Fit LogEnd J N Room T O Align At Run.
unfold YaBt in At,Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgA log i)off=Yj s(YgA log i)off).
{ intros i off In Size;destruct(Yxp log i ltac:(lia)Bound)as(Pos & End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }
destruct(YkkD root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z & fin & Next & Pub & Fz & Names & (Target & Copy & _) & Keep & Away & ArgsZ).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold Yo;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
split;[|split;[|split;[exact(eq_trans Names G)|]]].
3:{ intros arg I;rewrite(ArgsZ arg I),L;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
2:{ intros a Low Out;rewrite(Away a);[exact(W a(or_introl Low))|].
unfold YanB;destruct(Yxp log n Room Bound);lia. }
intros outer Row Past i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key & K0 & Reg);exists key;split.
+ rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+ exact(Y5L hp outer key(Yaa hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(YeK6 s hp outer(Yaa hp bytes)Row Align).
+ unfold Yaa;apply aligned_align.
+ rewrite Id in T;rewrite <-(YbIN s hp outer bytes Row T Read);exact Span.
Qed.
Theorem YeC0 {F} root(start s t:state 64 F)hp log n tab ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
aligned 3 hp ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)top outer) /\YwP s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\YcwC s z.
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(Yf4G root start b last false YEL hp log n tab(Word x)(Word y)ret Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe & Older & Globals & Params).
assert(Post:(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)(Yaa hp bytes)outer) /\YwP s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord(Yaa hp bytes)) /\YcwC s z).
{ split;[intros r Row Past;apply(Safe r(Yhs s b hp r Mem Dom Byte Row));unfold Ykv,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(YbN _ _ _ _ Next')(eq_sym(YbN _ _ _ _ At)))|split;[exact(eq_trans(Qth.reached_byte_order _ _ _ _ Next')(eq_sym(Qth.reached_byte_order _ _ _ _ At)))|split;[rewrite Globals,G;reflexivity|intros arg I;rewrite(Params arg I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity]]]. }
exists(Yaa hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Post))))))).
- lia.
- unfold Yaa;apply aligned_align.
Qed.
Theorem Yjj8 {F} root(start s t:state 64 F)hp log n tab ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
aligned 3 hp ->
reached root start(Yh guestFn_jdel)s ->
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(Yx t=Yx s) \/exists top z fin,reached root start YJ5 z /\evaluate(YJ5,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin /\w2n n<YbC /\w2n hp<=w2n top<=w2n Yy /\aligned 3 top /\Yo z top /\(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)top outer) /\YwP s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord top) /\YcwC s z.
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_delete_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yl last=Yl b ->Yx t=Yx s).
{ intro Fm;change(Yx(Yl t)=Yx s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn Y98)in Body;
cbn[Y98 Ybu1 evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(YbFY root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(YaB YaAG Y97 b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaUF b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<YbC)in Room.
assert(V:reached root start Y97 b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(Yf4G root start b last true YJ5 hp log n tab(Word x)(Word y)ret Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe & Older & Globals & Params).
assert(Post:(forall outer,YaM s hp outer ->Ykv s log(w2n n)hp outer ->Ykv z log(w2n n+1)(Yaa hp bytes)outer) /\YwP s z hp log /\memaddrs z=memaddrs s /\be z=be s /\globals z=globals s |+(strlit "heap_ptr",ValWord(Yaa hp bytes)) /\YcwC s z).
{ split;[intros r Row Past;apply(Safe r(Yhs s b hp r Mem Dom Byte Row));unfold Ykv,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(YbN _ _ _ _ Next')(eq_sym(YbN _ _ _ _ At)))|split;[exact(eq_trans(Qth.reached_byte_order _ _ _ _ Next')(eq_sym(Qth.reached_byte_order _ _ _ _ At)))|split;[rewrite Globals,G;reflexivity|intros arg I;rewrite(Params arg I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity]]]. }
exists(Yaa hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Post))))))).
- lia.
- unfold Yaa;apply aligned_align.
Qed.
End QNV.

Module QOB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7 Qr3.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import QaT Qa9 QaI QeE Qjc.
Import QEb QzN QqH QJl.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QNE QGG Qx2 QF7 QBQ QBf.
Import QNN QMm QNU.
Import QN2 QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Local Opaque Yi guestAst evaluate.
 
Theorem YjZ4 {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first c rv off:
Yak en bs pl rows n bo arr tx log builder msg fence first ->Yte en tx log ->
w2n log+YH<=w2n tx ->w2n c<=YbC ->
FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] ->
Ya en(strlit "t")(theWord(Yj en tx off)) ->mapped en ->
evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->
Yak fin bs pl rows n bo arr tx log builder msg fence first /\Yte fin tx log.
Proof.
intros Rw OH After Cap Count Ioff T0 Me Run Cf.
pose proof Rw as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & ND & Bnd).
destruct(OH hp c H Count off Ioff)as(r & Sr & Tr & Ap & Hist).
assert(Ten:Ya en(strlit "t")(Yv r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+YH<=w2n hp)by lia.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y1D en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
set(row:=match off with 16=>Build_record_table 16 20 24 32 |48=>Build_record_table 48 32 32 8 |_=>Build_record_table 64 52 56 8 end).
assert(Irow:List.In row(owner_rows transaction_fields))by(unfold row;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto).
assert(Field:Yj en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(Yv r))
by(unfold row;cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr).
destruct(Yadt en fin hp r rv(proj1 Tr)(proj2 Tr)(proj1 Me)Ten Run)as(Cont & Link).
destruct(Ycz6 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row(Yv r)rv Rw Irow Field Me Ten Run)
as(Rf & _ & _).
{ intros _ hq r0 Hq Rep Rd;pose proof(Yc7 en hp hq H Hq)as E;subst hq.
destruct Rep as((_ & S0) & _);rewrite Field in S0;injection S0 as E0.
rewrite(Ya6 en hp hp r0 r Rd(proj1 Tr)(eq_sym E0));exact Cont. }
split;[exact Rf|].
pose proof(Yu7 en fin r hp rv(proj1 Tr)(proj1 Me)Ten Run)as Writes.
assert(Keep:forall b len x,(forall c0 k,YV r c0 k ->YS b len c0 k) ->YA b len x ->memory fin x=memory en x).
{ intros b len x A Cell;apply Writes;intros(c0 & k & Seg & Cin);pose proof(A c0 k Seg)as Sp;unfold YS,YA in *;lia. }
assert(Hfin:Yo fin hp).
{ unfold Yo in *;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact H. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
assert(Otx:YR bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yj fin tx o0=Yj en tx o0).
{ intros o0 O;unfold Yj;apply(Keep tx 72);[intros c0 k Seg;exact(ApO tx 72 c0 k Otx Seg)|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(Bnd tx 72 Otx);lia. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->Yj fin(YgA log i)o0=Yj en(YgA log i)o0).
{ intros i o0 I Oo;unfold Yj;destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
apply(Keep log YH);[intros c0 k Seg;exact(Ap log YH c0 k(conj eq_refl eq_refl)Seg)|].
unfold YA;rewrite Yq by lia;destruct Oo as[->| ->];lia. }
intros hp' jn' H' C' off2 Ioff2.
pose proof(Yc7 fin hp hp' Hfin H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r;split;[rewrite TxKeep by(exact(O8 off Ioff));exact Sr|].
split;[destruct(proj1 Tr)as(B1 & B2 & B3 & _);exact(conj(conj B1(conj B2(conj B3 Cont)))Link)|split;[exact Ap|]].
refine(YJ7 en fin log(w2n c)(w2n c)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
- destruct(OH hp c H Count off2 Ioff2)as(r2 & Sr2 & Tr2 & Ap2 & Hist2).
pose proof(Y1D en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(Ycc8 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & _ & _ & _ & S16 & S48 & S64 & D1 & D2 & D3).
pose proof(Yc0y en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split;[apply(Yed en fin hp r2 Tr2 Dfin Bfin);intros b len x Seg Cell;exact(Keep b len x(fun c0 k Sr0=>A12 b len c0 k Seg Sr0)Cell)|].
split;[exact Ap2|].
refine(YJ7 en fin log(w2n c)(w2n c)hp hp r2 r2(N.le_refl _)eq_refl _(fun k Rg=>Rg)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
 
Theorem Ygsu {F}(en fin:state 64 F)tx log c hp g key rv(deleting:bool):
Yte en tx log ->Yo en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)journal_key=Some(ValWord c) ->mapped en ->
Ybb en hp g ->Ya en(strlit "t")(Yv g) ->Ya en(strlit "key")key ->
(deleting=false ->exists value,Ya en(strlit "value")value) ->
88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+YH<=w2n hp ->w2n c<=YbC ->
Yat(fun b n0=>b=tx /\n0=72)g ->Yat(fun b n0=>b=log /\n0=YH)g ->
(forall off r0,List.In off[16;48;64] ->Yj en tx off=Word(Yv r0) ->YaM en hp r0 ->Yat(YV r0)g) ->
evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->
FLOOKUP(globals fin)journal_key=Some(ValWord c) ->Yte fin tx log.
Proof.
intros OH H Al Lim Count Me Ready T K V Tx TxHp Low LogHp Cap ApTx ApJ ApOwn Run Cf.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c0 k,YV g c0 k ->YS b len c0 k) ->
YA b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 A Cell.
destruct deleting.
- apply(Yu7 en fin g hp rv Ready(proj1 Me)T Run);intros(c0 & k & Seg & Cin).
pose proof(A c0 k Seg)as Sp;unfold YS,YA in *;lia.
- destruct(V eq_refl)as(value & Vv);apply(YF4 en fin hp g key value rv x Ready H Lim Me T K Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YeZ(fun b0 n0=>b0=b /\n0=len)g)ltac:(intros b0 n0 c0 k[-> ->]Seg;exact(A c0 k Seg))b len(conj eq_refl eq_refl)). }
assert(Post:exists stop,Yo fin stop /\w2n hp<=w2n stop).
{ destruct deleting.
- exists hp;split;[unfold Yo in *;rewrite(QkQ.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact H|lia].
- destruct(Yoy en fin hp rv Me H Al Lim Run)as(_ & stop & Pst & _ & Span);exists stop;exact(conj Pst(proj1 Span)). }
destruct Post as(stop & Pst & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin & _ & Bfin & _).
apply(YaCN en fin tx log hp c stop c H Count(N.le_refl _)OH Pst Grow Cf Dfin Bfin).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
destruct(proj1 T0)as(L & W & Wide & Rep);destruct(Ycu en hp _ _ _ _ Rep L Wide b len Seg)as(Lb & Ln & Eb).
exact(Keep b len x Lb Ln Eb(fun c0 k Sg=>ApOwn off r0 Ioff S0 T0 b len c0 k Seg Sg)Cell).
- intros o0 O;unfold Yj;apply(Keep tx 72 _ Tx ltac:(lia)TxHp(fun c0 k Sg=>ApTx tx 72 c0 k(conj eq_refl eq_refl)Sg)).
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold Yj;destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
apply(Keep log YH _ Low ltac:(change(24<=16777216);lia)LogHp(fun c0 k Sg=>ApJ log YH c0 k(conj eq_refl eq_refl)Sg)).
unfold YA;rewrite Yq by lia;destruct Oo as[->| ->];lia.
Qed.
Import QLb QzN.
 
End QOB.

Module QOQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import QaT Qa9 QaI QeE Qjc.
Import QEb QzN QqH QJl.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QGG Qx2 QF7 QBQ QBf.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Local Opaque Yi guestAst evaluate.
 
Theorem YeoB {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf address prior L:
YtL w bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,YfM prior p ->exists q,List.In q L /\Yv q=p) ->
YcOt w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros Ext Cover hp outer rws H Id Reg Dir.
apply(YfWk w _ _ _ _ _ _ _ _ _ _ _ _ L _ Ext).
- intros q Iq;apply filter_In in Iq as(Iq & Bq);apply bool_decide_spec in Bq.
destruct(Cover(Yv q)(proj1(Reg _)(ex_intro _ q(conj Iq(conj eq_refl Bq)))))as(q' & I' & A');exists q';exact(conj I' A').
- intros q hq Iq Hq;apply filter_In in Iq as(Iq & _);pose proof Dir as(_ & _ & _ & _ & H' & _ & _ & _ & (_ & _ & Rows & _) & _).
pose proof(Yc7 w hp hq H' Hq)as E;subst hq;exact(proj1(proj1(Rows q Iq))).
Qed.
 


 
End QOQ.

Module QOD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import QdL Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb QzN QqH QJl.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QGG Qx2 QF7 QBQ QBf.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QOQ QdR QaO Qco QaT Qsj.
Local Opaque Yi guestAst evaluate.
 
Theorem YjZ5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
(forall off,List.In off[16;48;64] ->exists tab,Yj s tx off=Word tab /\Yd5 s tab) ->
Yte s tx log.
Proof.
intros(hq & old & fresh & warm & Lay)LogOwn C0 Empty hp jn H C off Ioff.
pose proof Lay as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gr & _).
pose proof(Yc7 s hp hq H Hq)as E;subst hq.
rewrite C0 in C;injection C as Ej;subst jn.
destruct(Ycc8 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16 & f48 & f64 & I16 & I48 & I64 & S16 & S48 & S64 & _).
assert(Pick:exists f,List.In f fresh /\Yj s tx off=Word(Yv f)).
{ cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];auto. }
destruct Pick as(f & If & Sf).
assert(If':List.In f((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact If).
destruct(proj1 Gr f If')as(Ready & ApO).
destruct(Empty off Ioff)as(tab & St & Et).
rewrite Sf in St;injection St as Ea.
exists f;split;[exact Sf|split;[split;[exact Ready|left;rewrite Ea;exact Et]|split]].
- intros b n0 c k[-> ->]Seg;exact(ApO log YH c k LogOwn Seg).
- intros i I;change(w2n(n2w 0:word 64))with 0 in I;lia.
Qed.

 
Lemma YkAj {F}(t:state 64 F)base:forall rws lo hi,records_in_order t base lo hi rws ->
forall r,List.In r rws ->exists tab,Yj t base(record_offset r)=Word tab /\Yd5 t tab.
Proof.
induction rws as[|r0 more IH];intros lo hi Ord r I;[destruct I|].
destruct Ord as(tab & stop & _ & (Slot & _ & (ks & ns & ord & half & _ & _ & Em & _)) & _ & Rest).
destruct I as[<-|I];[exists tab;exact(conj(proj2 Slot)Em)|exact(IH stop hi Rest r I)].
Qed.
 


 
End QOD.

Module QOZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qj8 QCH Qi8 QxC Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QL3 QHP.
Import QGG Qx2 QF7 QBQ QBf.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QOQ QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Local Opaque Yi guestAst evaluate.
 
Theorem Ydju {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
YtL t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(hq & old & fresh & warm & Lay)Ext H Pt At Span Gbs Gts Dom Byt Keep.
pose proof Lay as(Hq & _).
pose proof(Yc7 s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Layt:Yf5 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Gbs Gts Dom Byt).
intros a La;apply Keep;exact(Ysq s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Lay a La). }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:YcS t stop(YR bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;destruct(proj1(proj1 Gr r I))as(B & W & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep B Wide b len Seg)as(_ & _ & End);unfold YA in Cell;lia. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(Yc7 t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
Import QLt QrK.
 
Theorem YgxZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop c:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yte s tx log ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
FLOOKUP(globals s)journal_key=Some(ValWord c) ->FLOOKUP(globals t)journal_key=Some(ValWord c) ->w2n c<=YbC ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->
Yte t tx log.
Proof.
intros Rs OH H Pt Grow Cs Ct Cap Before After Dom Byt Keep.
pose proof Rs as(hq & _ & _ & _ & Hq & _ & Lim & _ & TxF & FM & MF & FH & _).
pose proof(Yc7 s hp hq H Hq)as E;subst hq.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(YaCN s t tx log hp c stop c H Cs(N.le_refl _)OH Pt Grow Ct Dom Byt).
- intros off r0 _ _ T0 b len x Seg Cell;apply Keep;destruct(proj1 T0)as(B & W & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep B Wide b len Seg)as(_ & _ & End);unfold YA in Cell;lia.
- intros o0 O;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold Yj;apply Keep;destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
rewrite Yq by lia;destruct Oo as[->| ->];lia.
Qed.
End QOZ.

Module QaWO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Local Opaque Yi guestAst evaluate.
Definition YaRc:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");Const(n2w 24)]).
Lemma Yh43 {F}(s:state 64 F)e w:
eval s(Cmp NotEqual e(Const(n2w 0)))=Some(ValWord w) ->w<>n2w 0 ->
exists w1,eval s e=Some(ValWord w1) /\w1<>n2w 0.
Proof.
intros G N;cbn[eval]in G;destruct(eval s e)as[[[w1]| |]|];try discriminate G.
cbn in G;injection G as G;exists w1;split;[reflexivity|].
intro E;subst w1;apply N;rewrite<-G;unfold word_cmp;cbn;reflexivity.
Qed.
Lemma YjAE {F}(s:state 64 F)q u:lreach panLang.Skip s q u ->q=panLang.Skip.
Proof. induction 1 as[|p s0 q0 u0 R IH C];[reflexivity|subst p;inversion C]. Qed.
 
Lemma YfUu {F}(en u:state 64 F)q f args:
lreach(Yh guestFn_frame_epilogue)en q u ->YJ q f args ->
u=en /\f=strlit "state_restore" /\args=[YaRc] /\
exists flag,eval en(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 160)]))=Some(ValWord flag) /\flag<>n2w 0.
Proof.
intros L Hc;cbn[Yh guestFn_frame_epilogue body]in L.
apply Yew in L;destruct L as[[E0 _]|[L|(m & _ & L)]].
- rewrite E0 in Hc;cbn[YJ]in Hc;destruct Hc.
- apply YFo in L;destruct L as[[E0 _]|(w & G & L)];[rewrite E0 in Hc;cbn[YJ]in Hc;destruct Hc|].
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
+ destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YJ]in Hc;destruct Hc as(<- & <-).
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
apply(Yh43 _ _ w G);intro E;subst w;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B.
+ apply YjAE in L;subst q;cbn[YJ]in Hc;destruct Hc.
- apply YkNd in L;subst q;cbn[YJ]in Hc;destruct Hc.
Qed.
 
Lemma YfUv {F}(u:state 64 F)b ls rt:code u=Yi ->
QJ.entry_call u(strlit "state_restore")[YaRc]b ls rt ->
exists w,eval u YaRc=Some(ValWord w) /\b=Yh guestFn_state_restore /\
Ya(set_locals ls(dec_clock u))(strlit "snap")w /\Yl(set_locals ls(dec_clock u))=Yl u.
Proof.
intros C(vs & Args & Lk & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval u YaRc)as[v|]eqn:A;[|discriminate Args];cbn in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;destruct(_ && _)%bool eqn:Lc in Lk;[injection Lk as <- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct v as[[w]| |];cbn in Sh;try discriminate Sh.
exists w;split;[reflexivity|split;[reflexivity|split;[|reflexivity]]].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

 
End QaWO.

Module Qv2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.

Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QaWO QOZ QNE QMV QGG Qim QEF QapY QFW Qaq QrK QZ Qbo.
Local Opaque Yi guestAst evaluate.
 
Definition Yrm {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:=
exists rn prior L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbC /\
YM3 x tx floor log kbuf address prior(w2n rn) /\
YrX x log(w2n rn)(Yvx x tx address prior) /\
Yak x bs pl rows n bo arr tx log builder msg fence first /\Yte x tx log /\
YtL x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,YfM prior p ->exists q,List.In q L /\Yv q=p).
Lemma Y6v {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
Yl y=Yl x ->Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->
Yrm y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Fr(rn & prior & L & N & Cap & D & T & R & O & E & Cv).
exists rn,prior,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(YevB x y _ _ _ _ _ _ _ Fr D).
- change(YrX(Yl y)log(w2n rn)(Yvx(Yl y)tx address prior));rewrite Fr;exact T.
- exact(Ye3J x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(Yeyv x y _ _ Fr O).
- exact(Yer5 x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.
 
Lemma Yawo {F}(x y:state 64 F)(log tx hp i:word 64)off:
w2n i<YbC ->w2n log+YH<=w2n tx ->w2n tx<w2n hp ->off+8<=32 ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Yj y(YgA log i)off=Yj x(YgA log i)off.
Proof.
intros I After Below O Keep;assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(Yxp log i I Fit)as(Ps & Es);unfold Yj;apply Keep;rewrite Yq by lia;lia.
Qed.
Lemma YdTk {F}(x y:state 64 F)(log tx hp stop:word 64)c r:
Ykv x log c hp r ->c<=YbC ->w2n log+YH<=w2n tx ->w2n tx<w2n hp ->w2n hp<=w2n stop ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Ykv y log c stop r.
Proof.
intros K Cap After Below Grow Keep i I C0.
rewrite(Yawo x y log tx hp i 0 ltac:(lia)After Below ltac:(lia)Keep)in C0.
destruct(K i I C0)as(key & K8 & st & A1 & A2 & B1 & B2 & Sep).
exists key;split;[rewrite(Yawo x y log tx hp i 8 ltac:(lia)After Below ltac:(lia)Keep);exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
 
Theorem YdTq {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yrm y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros(rn & prior & L & N & Cap & D & T & R & O & E & Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(Yc7 x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(Ydju x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry & Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(YgxZ x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,prior,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(Yc7 x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(Ybaz x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;apply Keep;unfold YA in Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- lia.
-- pose proof(Yil x hp outer b n0 Tro Seg);lia.
-- pose proof(Yil x hp r b n0(proj1(Rws r Ir))Seg);lia.
+ intros i I C0 C16.
rewrite(Yawo x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C0.
rewrite(Yawo x y log tx hp i 16 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(Yawo x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep);exact P24.
+ exact(YdTk x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(YdTk x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(Yawo x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(Yawo x y log tx hp i 8 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(Yawo x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold Yj in *;rewrite Keep;[exact Gc|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.
 
End Qv2.

Module Qbre.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qaf Qac QT QN Qhj Qav Qam QdH QaK5 QaB QcE QU QQ QaJ QaF QZ Qaa QaE Qit Q4i Qre Qfc QdE.
Open Scope N_scope.
Import Parameters.
Import Qi8.
Lemma YhpH {F} g p(s s1 t:state 64 F)wv r:eval s g=Some(ValWord wv) ->wv<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,s1) ->
(r=None \/r=Some panSem.Continue) ->witer g p s1 t ->witer g p s t.
Proof.
intros G N C E R W;induction W as[|w wv' r' u W IH G' N' C' E' R'].
- exact(wi1 g p s s wv r s1(wi0 g p s)G N C E R).
- exact(wi1 g p s w wv' r' u IH G' N' C' E' R').
Qed.
Lemma while_exit {F} g p(s t:state 64 F):(forall(x y:state 64 F),evaluate(p,x)<>(Some panSem.Break,y)) ->
evaluate(While g p,s)=(None,t) ->witer g p s t /\eval t g=Some(ValWord(n2w 0)).
Proof.
intros NB;remember(clock s)as c eqn:Ec;revert s t Ec;induction c as[c IH]using(well_founded_induction N.lt_wf_0);intros s t Ec Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[wv]| |]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(wv=n2w 0)))eqn:B.
- destruct(clock s=?0)eqn:Cz;[discriminate Run|].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[r s1]eqn:E.
assert(N:wv<>n2w 0)by(intro Z;assert(T:bool_decide(wv=n2w 0)=true)by(apply bool_decide_spec;exact Z);rewrite T in B;discriminate B).
apply N.eqb_neq in Cz.
assert(Lt:clock s1<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as K;cbn[dec_clock clock]in K|-*;unfold dec_clock in K;cbn in K;lia).
destruct r as[res|].
+ destruct res;try discriminate Run;[exfalso;exact(NB _ _ E)|].
destruct(IH(clock s1)ltac:(lia)s1 t eq_refl Run)as(W & Z);split;[|exact Z].
exact(YhpH g p s s1 t wv _ G N Cz E(or_intror eq_refl)W).
+ destruct(IH(clock s1)ltac:(lia)s1 t eq_refl Run)as(W & Z);split;[|exact Z].
exact(YhpH g p s s1 t wv _ G N Cz E(or_introl eq_refl)W).
- injection Run as <-;split;[apply wi0|].
destruct(bool_decide(wv=n2w 0))eqn:B2;[apply bool_decide_spec in B2;subst wv;exact G|discriminate B].
Qed.
Import Qf2.
Lemma YlLS {F} g p(s t:state 64 F)r:(forall(x y:state 64 F)r0,evaluate(p,x)=(r0,y) ->Yaw8 r0) ->
evaluate(While g p,s)=(r,t) ->Yaw8 r.
Proof.
intros Ok;remember(clock s)as c eqn:Ec;revert s t r Ec;induction c as[c IH]using(well_founded_induction N.lt_wf_0);intros s t r Ec Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[wv]| |]|];try(injection Run as <- _;exact Logic.I).
destruct(negb _);[|injection Run as <- _;exact Logic.I].
destruct(clock s=?0)eqn:Cz;[injection Run as <- _;exact Logic.I|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(p,dec_clock s))as[r0 s1]eqn:E.
apply N.eqb_neq in Cz.
assert(Lt:clock s1<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as K;unfold dec_clock in K;cbn in K;lia).
pose proof(Ok _ _ _ E)as O.
destruct r0 as[res|];[destruct res;cbn in O;try contradiction O;injection Run as <- _;exact Logic.I|exact(IH(clock s1)ltac:(lia)s1 t r eq_refl Run)].
Qed.
End Qbre.

Module QQO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QaWO Qbre Qj8 Q4i Qav QcE Qep.
Local Opaque Yi guestAst evaluate.
Lemma restore_shape:Yh guestFn_state_restore=Seq YEQ(panLang.Return(Const(n2w 0))).
Proof. vm_compute;reflexivity. Qed.
 
Lemma Y0i {F}(e z:state 64 F)ret:evaluate(Yh guestFn_state_restore,e)=(Some(panSem.Return ret),z) ->
exists w,witer journal_guard journal_body e w /\eval w journal_guard=Some(ValWord(n2w 0)) /\z=empty_locals w.
Proof.
rewrite restore_shape;intros Run.
destruct(Ydl _ _ _ _ _(fun x y v H=>YlLS journal_guard journal_body x y _(Yih journal_body eq_refl)H)Run)as(w & L & R).
destruct(while_exit journal_guard journal_body e w(fun x y H=>Yih journal_body eq_refl x y _ H)L)as(W & G).
exists w;split;[exact W|split;[exact G|]].
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;destruct(_<=?_)in R;[injection R as _ <-;reflexivity|discriminate R].
Qed.
 
Theorem Y7I {F}(mid ep:state 64 F):code mid=Yi ->evaluate(epilogue_call,mid)=(None,ep) ->
Yl ep=Yl mid \/
exists e w sw,Yl e=Yl mid /\Ya e(strlit "snap")sw /\
eval(set_locals(locals e)mid)YaRc=Some(ValWord sw) /\
witer journal_guard journal_body e w /\eval w journal_guard=Some(ValWord(n2w 0)) /\Yl ep=Yl w.
Proof.
intros C Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in *.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(Ydl _ _ _ _ _(fun x y v H=>Yih p eq_refl x y _ H)Body)as(m & Choose & End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- right;destruct(YbI _ _ _ _ _ Choose Logic.I)as(vs2 & b2 & ls2 & rt2 & rv2 & z2 & Args & L2 & Body2 & _ & ->).
cbn[extra.OPT_MMAP]in Args;match type of Args with context[eval en ?a]=>destruct(eval en a)as[v|]eqn:A end;[|discriminate Args];cbn in Args;injection Args as <-.
assert(Fr:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
assert(Cen:code en=Yi)by exact C.
unfold lookup_code in L2;rewrite Cen,Fr in L2;match type of L2 with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection L2 as <- <- _|discriminate L2].
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct v as[[w0]| |];cbn in Sh;try discriminate Sh.
destruct(Y0i _ _ _ Body2)as(w & W & G & ->).
exists(set_locals(FEMPTY |++ [(strlit "snap",ValWord w0)])(dec_clock en)),w,w0.
split;[reflexivity|split;[unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact A|split;[exact W|split;[exact G|reflexivity]]]]].
- left;rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity.
Qed.
End QQO.

Module QD2.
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

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Definition Ycs(s:state 64 F) :=
YaV s bs pl rows count bo arr tx log builder /\
(forall hp,Yo s hp -> forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
(forall hp old fresh,Yo s hp ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp regular(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat extra item).
Lemma YdJj(s t:state 64 F) (in_block:bool)row tab key value ret:
Ycs s ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ycs t /\ forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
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
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(YbxC pre item post a)as Same;rewrite <-ListEq in Same.
destruct(Ya9T old fresh _ Same)as(old' & fresh' & NewList & OldSame & TxSame).
assert(Rest:YdC t stop regular(old'++fresh')).
{ rewrite <-NewList;split;[|exact(proj2 Kept)];intros item' I;destruct(proj1 Kept item' I)as(R & A).
split;[exact R|intros b len c k Own Seg;exact(A b len c k(or_introl Own)Seg)]. }
assert(B1:List.Forall2(YaP t bs)(block_rows++[YaC])old').
{ refine(Y81 t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros spec J;apply in_app_or in J as[J|[<-|[]]];[exact(Yif _ _ block_rows_checked _ J)|reflexivity]. }
assert(T1:List.Forall2(YaP t tx)tx_rows fresh').
{ refine(Y81 t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros spec J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Final:YaV t bs pl rows count bo arr tx log builder).
{ exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B1|split;[exact T1|]].
split;[rewrite <-NewList,map_app;rewrite map_app in Unique;exact Unique|split;[exact Rest|]].
intros b len O;specialize(Bounds b len O);lia.
}
split;[|intros b len x E C;exact(W b len x(or_intror E)C)].
split;[exact Final|split].
- intros h Ht b len E;unfold Yo in Ht,P;rewrite P in Ht;injection Ht as <-.
specialize(Ext hp H b len E);lia.
- intros h os fs Ht B' T' G' r I.
destruct(Ypk t stop h bs tx _ _ old' fresh' os fs regular regular B1 T1 Rest B' T' G')as(<- & <-).
rewrite <-NewList in I;intros b len c k E S;exact(proj2(proj1 Kept r I)b len c k(or_intror E)S).
Qed.

Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.

Lemma ordinary_catalog_set(s t:state 64 F) (block:bool)row tab key value ret:
Ycs s ->scan s ->
List.In row(if block then block_rows++[YaC]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ycs t /\scan t /\forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros L Catalog In Slot M T K V Fit Query Body.
split;[exact(proj1(YdJj s t block row tab key value ret L In Slot M T K V Fit Query Body))|].
destruct L as(G & Bounds & Apart).
exact(withdrawal_catalog_owned_record_set s t bs pl rows count bo arr tx log buf cell directory floor
block row tab key value ret extra G Catalog CellFit BufFit KeyFit In Slot M T K V Fit
ltac:(intros h os fs Bl Tr Gr a Q;destruct(Query a Q)as(b & len & R & W);
exists b,len;exact(conj(or_intror(or_introl R))W))Bounds Apart Body).
Qed.

Lemma ordinary_record_mark(s t:state 64 F)addr ret :
mapped s ->Ycs s ->scan s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Ycs t /\ scan t /\ forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Ycs ent)by(change(Ycs(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin true YaC(Yv item)addr(n2w 1)v
L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)
In SlotE Me T K V Fit Query Body)as(Updated & New & Keep).
split;[change(Ycs(Yl t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yl t)a=memory(Yl s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Lemma ordinary_transaction_mark(s t:state 64 F)addr :
mapped s ->Ycs s ->scan s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->
Ycs t /\ scan t /\ forall b len a,extra b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Ycs ent)by(change(Ycs(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin false row(Yv item)addr(n2w 1)v
L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)
In SlotE Me T K V Fit Query Body)as(Updated & New & Keep).
split;[change(Ycs(Yl t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yl t)a=memory(Yl s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Local Abbreviation opt := (Yh guestFn_get_account_optional).
Local Abbreviation owns_words s t := (forall b len a,extra b len ->YA b len a ->memory t a=memory s a).

Theorem ordinary_optional_account(s t:state 64 F)addr rv :
mapped s ->Ycs s ->scan s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Ycs u ->scan u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Ycs v /\scan v /\owns_words u v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Ycs t /\scan t /\owns_words s t.
Proof.
intros M L C Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>Ycs u /\scan u /\owns_words s u)
_ _ _ s t addr rv M(conj L(conj C(fun _ _ _ _ _=>eq_refl)))Q Addr _ Run).
- intros u v Frame(Lu & Cu & W);split.
+ change(Ycs(Yl v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
intros b len a E A;change(memory(Yl v)a=memory s a);rewrite Frame;exact(W b len a E A).
- intros u v key Mu(Lu & Cu & W)Covered K Mark.
destruct(ordinary_transaction_mark u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v key r Mu(Lu & Cu & W)Covered K Mark.
destruct(ordinary_record_mark u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v r Here(Lu & Cu & W)Body Time.
destruct(Witness u v r Here Lu Cu Body Time)as(Lv & Cv & Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
Qed.
End OrdinaryMarks.
End QD2.

Module Q3L.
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
Import Qoz ProtectedGlobal QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaf Qa1 Qbj.
Import Qw7 Qai Qwa QbG.
Import QcL QdC QcB Qam.
Import Qad QbR Ql7 Qb0 Qas7 Qab QaZ Qbz QA4 QaF QaJ QU Qak Qa2 QY Qc2 QhD.
Import QJF.
Import Qn0 QlL.
Definition YbK2(p:prog 64):=match p with
|Seq(Assign Global k _)(DecCall _ _ name _ _)=>bool_decide(k=strlit "bal_index") && bool_decide(name=strlit "encode_transaction")
|_=>false end.
Example ordinary_after_fresh_observer:
forallb(YaE YbK2 YlE)(functions guestAst)=true /\
forallb(YaE YbK2 Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdJi {F}(start m:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start(YdF false)m ->
lower<=clock m ->Y7 m.
Proof.
intros M B U P At Cut;destruct ordinary_after_fresh_observer as(Closed & Init).
refine(YkX YbK2 start m(YdF false)lower Closed Init eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Q3L.

Module QEY.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD3 Ql7 Qb2 QQc QaM Qbu Qci Qag Qa3 Qd9 QdP Qao QJ.
Open Scope N_scope.
Import QaU.
Local Lemma selected_lexical_site {F} root(start s:state 64 F)q select:
lreach root start q s ->select q=true ->List.In q(collect_sites select root).
Proof.
intros At Mark.
assert(Found:forall p,List.In p(collect_sites select q) ->List.In p(collect_sites select root)).
{ clear Mark;induction At as[|a x b y Prefix IH Edge];[auto|].
intros p InSite;apply IH;destruct Edge;try exact InSite;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
apply Found;destruct q;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity.
Qed.
Fixpoint binding_before_sites(mark select:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else if select p then None else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q=>binding_before_sites mark select q
|Seq a b=>match collect_sites select a with[]=>binding_before_sites mark select b|_=>None end
|_=>None end.
Theorem Ybn1 {F} mark select p q(s u:state 64 F)site:
binding_before_sites mark select p=Some q ->lreach p s site u ->select site=true ->
exists mid,caller_path mark q mid p s /\lreach q mid site u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[binding_before_sites]in Check;
lazymatch type of Check with context[if mark ?cmd then _ else _]=>destruct(mark cmd)eqn:On in Check end;
try solve[injection Check as <-;exists entry;split;[apply at_mark;exact On|exact Path]];
lazymatch type of Check with context[if select ?cmd then _ else _]=>destruct(select cmd)eqn:Off in Check end;try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & t & Edge & Way)];[congruence|].
inversion Edge;subst;destruct(IHp _ Check Way Here)as(mid & Cut & Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(collect_sites select p1)eqn:NoneLeft in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> & _)|[Left|(v & Run & Rest)]];[congruence| |].
+ pose proof(selected_lexical_site _ _ _ _ _ Left Here)as Member;rewrite NoneLeft in Member;contradiction.
+ destruct(IHp2 _ Check Rest Here)as(mid & Cut & Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(lreach_first _ _ _ _ Path)as[(-> & _)|(q0 & t & Edge & Way)];[congruence|].
inversion Edge;subst;destruct(IHp _ Check Way Here)as(mid & Cut & Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
End QEY.

Module Q0e.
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
 
Import QeH QaUu.
Import QkP Qm6 Qbs QcL Qaw Qct QbR QZ.
Import QPr QbJj Qsf QmI.
Import SourceSemantics.
Import Qaj Qau Qdh.
Import QrZ.
Definition YalM(p:prog 64):=match p with
|panLang.Call _ f[_]=>bool_decide(f=strlit "process_withdrawals")
|_=>false end.
Example withdrawal_after_block_record:
forallb(cut_entry Yid YalM Yvo)(functions guestAst)=true /\
Ye0 Yid YalM Yvo QG.entry_call=true /\
Ye0 Yid YalM Yvo YiW=false /\
forallb(YaE YalM Qct.writer_family)(functions guestAst)=true /\
excludes_site YalM Qct.writer_family YtI=true /\
forallb(YaE YalM YMV)(functions guestAst)=true /\excludes_site YalM YMV YpV=true /\
YalM Yaq=false /\YalM(Seq YpV YrY)=false /\YalM YiW=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Q0e.

Module QW0.
Import QlC QhW Qc4 QdU Qd2 Qaz QaD QjG Qrg Qd4 Qad QaL.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT Qaf QJ QU QQ QG Qai QaW Qc0 Qav Qau QrZ QbR Qaa Qaj Qab Qac.
Import QRt.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QTb QeC QCp Qck QiW.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import Qsf Q0e.
Definition YbSC {F}(s:state 64 F)(cell:word 64):=
exists bo arr idx pl rows n bs,
YEB s bo arr idx /\withdrawal_inputs s pl rows n bs /\
YGz s bs pl rows n bo arr /\
exists hp directory parts records zones keybuf floor,
YcF s hp directory parts records zones /\
Y0K s hp bs parts records zones /\
Yvr directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(YE bs)+64<=w2n arr+128 /\
Ycr parts records zones bs 80 /\
Ycr parts records zones cell 8 /\
Ycr parts records zones keybuf 64 /\
Ycr parts records zones(YE bs)52.
End QW0.

Module Qwp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qb7 QW0 QeC QrZ QmI Qb0 Qam Qcw QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaN Qai QaW Qey Qck QdT QaS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Lemma Yfjg {F}(s:state 64 F)bo arr pl rows n bs cell:
Ya s(strlit "pl")pl ->YbO s bo arr pl rows n bs cell ->YbSC s cell.
Proof.
intros P(Inputs & (idx & Journal) & Block & Resources).
exists bo,arr,idx,pl,rows,n,bs;exact(conj Journal(conj(conj P Inputs)(conj Block Resources))).
Qed.

Lemma YhFV {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(YUc,s)=(None,t) ->
YbO s bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros M Run Catalog;pose proof Catalog as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H;unfold Yo in H;rewrite H in Alloc;injection Alloc as <-.
change YUc with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]))as[v|]in Run;[|discriminate Run].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
apply(Ycwp s(set_global(strlit "bal_index")v s)bo arr pl rows n bs cell hp hp M H
ltac:(unfold Yo;cbn[set_global set_globals globals];now rewrite FLOOKUP_UPDATE)
(conj(N.le_refl _)(proj2 Range))eq_refl eq_refl).
- intros a _ _;reflexivity.
- assert(No:~List.In(strlit "bal_index")Yhc)by(vm_compute;intuition discriminate).
intros k In;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst k;contradiction|reflexivity].
- exact Catalog.
Qed.
End Qwp.

Module QG6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import Qb7 Qrg QW0 QeC Qwp QrZ QmI Qb0 Qam Qcw QY Qad QZ QU Qab QQ QG QN QT Qaf QJ Qaa QaN Qai QaW Qey Qck QdT QaS QtO Qd2 Qc4 Qpv Qac QPr Qbs Qav Qc0 Qbi Qdh Qej Qdm Qc1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Theorem Yeyw {F}(s t:state 64 F)bo arr pl rows n bs cell:
mapped s ->evaluate(YvQ,s)=(None,t) ->
YbO s bo arr pl rows n bs cell ->
YbO t bo arr pl rows n bs cell.
Proof.
intros M Run C.
pose proof C as((Bs & _)&(idx & Journal)&_&hp & directory & parts & records & zones & keybuf & floor &
Dir & _ & _ & _ & _ & _ & Block & _).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b & len & R & Lo & Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_ & _ & Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
unfold Yo in H;rewrite H in Alloc;injection Alloc as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Body & _ & ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s /\memory last a=memory s a)
by(intros a Safe;exact(YW7 en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s).
{ apply(proj1(Effects(n2w 0)ltac:(left;change(w2n(n2w 0:word 64))with 0;lia))). }
apply(Yb65 s(set_locals(locals s)last)bo arr pl rows n bs cell hp hp M H
ltac:(unfold Yo;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));now rewrite G)
(conj(N.le_refl _)(proj2 Range))Dom Byte).
- intros a _ _ Safe;exact(proj2(Effects a Safe)).
- intros k _;change(FLOOKUP(globals last)k=FLOOKUP(globals s)k);now rewrite G.
- exact C.
Qed.
End QG6.

Module QWl.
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
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import QM2 QcL QGl Qmb Qaw Qrw ProtectedGlobal Qct Qey Qp5 Qab.
Import QnZ QdT Qaob QgG QZ QY.
Theorem YdqY {F}(start s t:state 64 F)lower v bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Ypd s ->
evaluate(Ypd,s)=(Some(panSem.Return v),t) ->YHV s bo arr idx ->YHV t bo arr idx.
Proof.
intros M B U P Cut At Run(hp & buf & bs & tab & H & Sk & Low & OutGap & Fields & Rows).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y7 s).
{ refine(YkX YaAD start s Ypd lower decoder_entry_external decoder_entry_after_entry eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(base & fp & sp & Ptr & Order).
destruct Ptr as(Heap & Fp & Sp);unfold Yo in H;rewrite H in Heap;injection Heap as <-.
assert(Ptr:YaL s hp fp sp)by(exact(conj H(conj Fp Sp))).
pose proof(proj1 Rows)as Bs.
destruct Rows as(_ & Slot & Floor & Gap & Fit & Sep & Shape).
destruct(Yau9 s t hp fp sp v bs Ms Ptr Order ltac:(lia)Run)as(fin & New & Ordered & Grow & _).
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Stable & _).
exists fin,buf,bs,tab;split;[exact(proj1 New)|split;[rewrite(Yao _ _ Stable(_,s)(proj1 Ms)(eq_refl:keeps_key sk_key Ydm Ypd=true)_ _ Run);exact Sk|split;[exact Low|split;[exact OutGap|split]]]].
- destruct Fields as(Bo & Ends & (base & Pr & Ext & Hi) & V);rewrite H in Pr;injection Pr as <-.
split;[rewrite(Yao _ _(proj1 output_tail_keeps_record) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bo")YbLq Ypd=true)_ _ Run);exact Bo|split;[exact Ends|split]].
+ exists fin;split;[exact(proj1 New)|split;[lia|exact(proj1(proj2 Ordered))]].
+ intros j w Member;destruct(V _ _ Member)as(Size & Dm & Cell);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dm|]].
assert(Room:w2n(bo+n2w j)%w+8<=w2n hp)by(rewrite Yq;[lia|pose proof(w2n_lt hp);lia]).
destruct(Yau9 s t hp fp sp v(bo+n2w j)%w Ms Ptr Order Room Run)as(_ & _ & _ & _ & Word);unfold Yj;rewrite Word;exact Cell.
- apply(YaNI t hp fin bs tab _);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Qp5.Ydj0 s t hp bs tab _(conj Bs(conj Slot(conj Floor(conj Gap(conj Fit(conj Sep Shape))))))).
+ exact(Yao _ _(proj1 Qrw.block_pointer_after_init) (_,s)(proj1 Ms)(eq_refl:keeps_key(strlit "bs")Ydm Ypd=true)_ _ Run).
+ exact Dom.
+ exact Byte.
+ intros a _ Inside;destruct(Yau9 s t hp fp sp v a Ms Ptr Order Inside Run)as(_ & _ & _ & _ & Word);exact Word.
Qed.
End QWl.

Module QiK.
Import Base Classical.
Import words.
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
Section Transactions.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Definition Yk8(s:state 64 F):=
YHV s bo arr(n2w 0) /\forall c,cells c ->catalog s bo arr pl rows n bs c.




End Transactions.
End QiK.

Module QLu.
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
Import Qn0 QiK QSi QbX Qas Qem QaM QeK Qa8 QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Local Abbreviation builder:=BuilderKeyBuffer.



Section Run.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).
Local Abbreviation fresh:=Qc1.fresh_tx_call.
Definition Ybvk(mid:state 64 F):=forall c,cells c ->exists tx log keybuf directory floor,
w2n arr+128<=floor /\w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
YaV mid bs pl rows n bo arr tx log(builder keybuf) /\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf c directory floor.


End Run.
End QLu.

Module Qwk.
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
Section Stages.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs:word 64) (cells:word 64->Prop).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs cells).
Local Abbreviation tables:=(Ybvk bo arr pl rows n bs cells).
Lemma Yakr(s t:state 64 F):mapped s ->Yl t=Yl s ->inv s ->inv t.
Proof.
intros M E(Out & C);split.
- exact(YaDE s t bo arr(n2w 0)(f_equal(@memory _ _)E)(f_equal(@globals _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Out).
- intros c H;exact(YyQ s t bo arr pl rows n bs c M E(C c H)).
Qed.












End Stages.
End Qwk.

Module QA9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qbr QCx.
Import Qhj QaP.
Import Qbv QaM Qag QaV Qac.
Open Scope N_scope.
Local Opaque evaluate.

 
Section Spine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis frame:forall s t,Yl t=Yl s ->P s ->P t.
Variables(mark:prog 64->bool)(target:prog 64).
Fixpoint spine_ok(p:prog 64):Prop:=
if mark p then True else match p with
|Seq a b=>YdX root start P a /\spine_ok b
|Dec _ _ _ b=>spine_ok b
|DecCall k sh f args q=>YcC root start P(DecCall k sh f args q)f args /\spine_ok q
|_=>True end.
Theorem YeQr u p s:caller_path mark target u p s ->reached root start p s ->spine_ok p ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[spine_ok]in Ok;rewrite Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[spine_ok]in Ok;rewrite Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[spine_ok]in Ok;rewrite Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End Spine.
End QA9.

Module QchA.
Import QEH QM5 QaA.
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
Import QDX Qrx Qip.
Import QUR QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN QKy.
Import Qa2R QaJ9.
Import QiN QEH QaE Qa2S QaZN QaU8 QLe QPB Qbc.
Import QaYF.
Theorem Yipd input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
(YVk j /\ j<>64 /\ j<>184) ->Yf0 en(child+n2w j)%w ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136 /\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
destruct J as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRT start en u ended lower child msg rv a M(Yad _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykd en msg x /\Ykd en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YaNR en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG6 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=Yag base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKy gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(YamS copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YbFp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YaNs en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykd en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YGr owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YQu en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End QchA.

Module Qapp.
Import QEH QM5 QaA.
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
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qa0V Qa0W.
Import Qa9n.
Import QchA Qet QaYF.
Theorem Yhfl input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
Ymm j ->Yf0 en(child+n2w j)%w ->evaluate(YaF,en)=(Ydq false rv,ended) ->
Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Safe:YVk j /\ j<>64 /\ j<>184)by(unfold Ymm in J;unfold YVk;cbn;intuition lia).
destruct(Yipd input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Safe OrdLink Handle R)as(_ & Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(unfold Ymm in J;intuition lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qapp.

Module QapE.
Import QEH QM5 QaA.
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
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 QKg Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QcP QbC QaEx QU9 Qarl QAg Qgr Qawj.
Import QfU QFs QZ Qbq Qkj Qayj Q4B QawZ QaEW QaA3 QaoK Qb1 Qap Qjn QYN.
Import QaMg QVo QPB Q57 QMt QCy QKy Q9N Qce Qy7 QaFe Qm7 QiN.
Import Qa0V Qa0W.
Import Qa9n.
Import QchA Qet QaYF.
Import QmT Qapp QbQ Qdd.
Theorem YlsZ input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
Yf0 en(child+n2w 8)%w ->evaluate(YaF,en)=(Ydq false rv,ended) ->
Yab en child ->Yab ended child.
Proof.
intros D start Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord Early Run Buf.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Yio en ended child);[| |exact Buf].
- apply(Yaze YaF en ended(Ydq false rv));[exact(YN _ _(YN _ _ Cs _ _ Sys)_ _ Entry)|vm_compute;reflexivity|exact Run].
- intros j J;apply(Yhfl input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry U P Time Cells Fr Link Handle Inputs G Order Floor Ord J);[|exact Run].
intros p z Site Seen;destruct(Early p z Site Seen)as((fp & sp & Fp & Sp & Bound) & Arenas);split;[|exact Arenas].
exists fp,sp;split;[exact Fp|split;[exact Sp|]];unfold Ymm in J;rewrite Yq in Bound |- * by(pose proof(proj1 Cells);intuition lia);intuition lia.
Qed.
End QapE.

Module QaqO.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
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
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs Qjn QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import Qadv.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg /\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaeK.
End QaqO.

Module Qapq.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.




Import Qaiz.

Import Qiy QiN QaA1.
Import QaFe QTv Qi9.


Import Qun QBa QbV QfD QvX.
Import Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF.
Import Qs9 Qq1.
Import Qaj Qam.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QhG QKw QcW Qab.
Import QLG.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import Qmn QacA.
Import QfU QXc QRT.
Import QnH.
Import Qy7 Qqv QsF.
Import QHM QHN.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QWv QaMH QacV QatU Qaop.
Import QN5 QabH Qmc QVl QaOZ Qaw.
Import Qajz Qj6 QtS Qpp.
Import Qai QbG Qag6 Qdd Qdw Qcv.
Import QbfI Qb1 QaL Qyc QOk.
Import QaN Qcl QaB Qe7 QaM QVs QA5 QQ8 Qaz0 QatK QhJ Qci Qaa.
Import Qad Qbl Qae QzA QaA Qbg QAf QbB QaE.
Import Qft QaJ QY3 Qap QDD Qfc QZ QgB QhL.
Import QoL Qcf QcK QiX Qj4.
Import QM3 QoH QafM QbQ.
Theorem Yjdw input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\Yik s child rec.
Proof.
intros D start U P Site Time.
destruct(YbsX input ctxt s0 k lower s D U P Site Time)as(child & rec & Fr & Low & Gap & S).
exists child,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact S|]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(Yasz start s(proj1 M)Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(YX9 op z ret Run)as Tick;pose proof(Y3X start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeD input ctxt s0 k QG.entry_call YfI op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI op(strlit "ev")D Open ltac:(cbn;auto))as(parent & Ev).
destruct(YbZs op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch & Ret & Active & _ & Buf).
destruct S as(Es & _);change(YD(Yl s)child)in Es;rewrite End in Es;change(YD z child)in Es.
unfold YD in Es;rewrite Active in Es;injection Es as <-.
change(Yab(Yl s)ch);now rewrite End.
Qed.
End Qapq.

Module QapF.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.




Import Qaiz.

Import Qiy QiN QaA1.
Import QaFe QTv Qi9.


Import Qun QBa QbV QfD QvX.
Import Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF.
Import Qs9 Qq1.
Import Qaj Qam.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QhG QKw QcW Qab.
Import QLG.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import Qmn QacA.
Import QfU QXc QRT.
Import QnH.
Import Qy7 Qqv QsF.
Import QHM QHN.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QWv QaMH QacV QatU Qaop.
Import QN5 QabH Qmc QVl QaOZ Qaw.
Import Qajz Qj6 QtS Qpp.
Import Qai QbG Qag6 Qdd Qdw Qcv.
Import QbfI Qb1 QaL Qyc QOk.
Import QaN Qcl QaB Qe7 QaM QVs QA5 QQ8 Qaz0 QatK QhJ Qci Qaa.
Import Qad Qbl Qae QzA QaA Qbg QAf QbB QaE.
Import Qft QaJ QY3 Qap QDD Qfc QZ QgB QhL.
Import QoL Qcf QcK QiX Qj4.
Import QM3 QoH QafM QbQ.
Import Qga.
Theorem YeAQ input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
exists child rec,YG child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\Yik s child rec /\ Yj s child 32=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
destruct(YbsX input ctxt s0 k lower s D U P Site Time)as(child & rec & Fr & Low & Gap & S).

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(Yasz start s(proj1 M)Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(YX9 op z ret Run)as Tick;pose proof(Y3X start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeD input ctxt s0 k QG.entry_call YfI op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI op(strlit "ev")D Open ltac:(cbn;auto))as(parent & Ev).
destruct(YcRb op z parent(n2w 0)msg ret(path_mapped _ _ _ _ M Open)Arena Ev Cur K Arg Run)as(ch & Ret & Active & _ & Zero & Buf).
pose proof S as(Es & _);change(YD(Yl s)child)in Es;rewrite End in Es;change(YD z child)in Es.
unfold YD in Es;rewrite Active in Es;injection Es as <-.
exists ch,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[split;[exact S|]|]]]].
- change(Yab(Yl s)ch);now rewrite End.
- change(Yj(Yl s)ch 32=panSem.Word(n2w 0));now rewrite End.
Qed.
End QapF.

Module Qapd.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qap QaF.
Local Opaque guestAst Yi evaluate.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.

Import QdX QhH QzF QaE.
Import Qcf QhL Qcl Qci Qbu QaQ QaM QaB.
Lemma YdYd {F}(s u:state 64 F)ev rec:
code s=Yi ->YG ev ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
caller_path(Ylj "frame_start")Ycq u prepared s ->Ya0 u ev rec.
Proof.
intros C Fr Gap Live Path;pose proof Live as(V & R & B & base & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
destruct(YfW _ _ _ _ _ Path)as(last & Snap & Same).
destruct(YSD s last rec C R Snap)as(G & Keep).
apply(YhF last u ev rec(eq_sym Same)).
assert(W:forall i,i<=232 ->Yj last ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YD in *;now rewrite G|split;[now rewrite G|split;[unfold Ybd in *;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !W by lia;rewrite G;auto 8.
Qed.
End Qapd.

Module Qaqs.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qap QaF.
Local Opaque guestAst Yi evaluate.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.

Import QdX QhH QzF QaE.
Import Qcf QhL Qcl Qci Qbu QaQ QaM QaB.
Import Qapd Qet QoH QbQ Qtz.
Lemma Yg8G {F}(s u:state 64 F)ev rec:
code s=Yi ->YG ev ->w2n rec+104<=w2n ev ->Yik s ev rec ->
caller_path(Ylj "frame_start")Ycq u prepared s ->Yik u ev rec.
Proof.
intros C Fr Gap(Stack & Buf)Path;split;[exact(YdYd s u ev rec C Fr Gap Stack Path)|].
destruct Stack as(Ev & R & _);destruct(YfW _ _ _ _ _ Path)as(last & Snap & Same).
destruct(YSD s last rec C R Snap)as(G & Keep).
apply(Yej last u ev(eq_sym Same));apply(Yio s last ev);[now rewrite G| |exact Buf].
intros i I;unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
unfold Ymm in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
Lemma YgJ2 {F}(s t:state 64 F)ev rec rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yik s ev rec ->YjC s ev ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return rv),t) ->Yik t ev rec.
Proof.
intros M Fr Gap(Stack & Buf)Quiet Run;split;[exact(Yb7v s t ev rec rv M Fr Gap Stack Quiet Run)|].
destruct Stack as(Ev & Cur & Em & _);exact(YgJ1 s t ev rec rv M Em Ev Cur Fr Gap Quiet Run Buf).
Qed.
End Qaqs.

Module Qaqt.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qap QaF.
Local Opaque guestAst Yi evaluate.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.

Import QdX QhH QzF QaE.
Import Qcf QhL Qcl Qci Qbu QaQ QaM QaB.
Import Qapd Qet QoH QbQ Qtz.
Import Qga.
Lemma Yg8L {F}(s u:state 64 F)ev rec:
code s=Yi ->YG ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
caller_path(Ylj "frame_start")Ycq u prepared s ->Yj u ev 32=Yj s ev 32.
Proof.
intros C Fr Gap Cur Path;destruct(YfW _ _ _ _ _ Path)as(last & Snap & Same).
destruct(YSD s last rec C Cur Snap)as(G & Keep).
unfold Yj;rewrite <-(f_equal fst Same:memory last=memory u);apply Keep.
intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgJ6 {F}(s t:state 64 F)child rec ret:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG child ->w2n rec+104<=w2n child ->YjC s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yj t child 32=Yj s child 32.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run;destruct(Yag8 s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_ & Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
apply Fields;auto.
Qed.
End Qaqt.

Module Qakd.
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
Import Classical.
Open Scope N_scope.
Import Qag Qac QT QN Qa4 QcX Qar QaI Qaq QZ Qah Qax Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qb1 QbF QeG Qwg QQ Qab Qav QKj Qaj Qcl QaQ Qap QY Qad QG QJ Qaa.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
 


Example frame_start_ws:forallb(Qah.entry_ok(strlit "ws")Ynx)(functions guestAst) &&
Qah.keeps_key(strlit "ws")Ynx(Yh guestFn_frame_start)=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma YiQp {F}(s t:state 64 F)r:code s=Yi ->evaluate(Yh guestFn_frame_start,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof. intros C Run;pose proof frame_start_ws as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yao _ _ Closed(_,s)C Checked _ _ Run). Qed.
Fixpoint fcone(k:nat)(acc:list funname):list funname:=match k with Datatypes.O=>acc|Datatypes.S k=>
fcone k(List.fold_left(fun a f=>List.fold_left(fun b g=>if existsb(fun h=>bool_decide(h=g))b then b else g::b)(Qcr.callees(Ym9 f))a)acc acc)end.
Definition YiEz:=Eval vm_compute in fcone 12[strlit "frame_exception"].
Definition Ybet f:=existsb(fun h=>bool_decide(h=f))YiEz.
Example exc_cur_cont:forallb(Qah.entry_ok(strlit "cur_cont")Ybet)(functions guestAst) &&
Qah.keeps_key(strlit "cur_cont")Ybet Ymd=true.
Proof. vm_compute;reflexivity. Qed.
Example exc_heap:forallb(Qah.entry_ok(strlit "heap_ptr")Ybet)(functions guestAst) &&
Qah.keeps_key(strlit "heap_ptr")Ybet Ymd=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yknb {F}(s t:state 64 F)child rec ret:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YdJ child ->YjC s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Run.
destruct(Ybe0 _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Before:(forall a,w2n a+8<=scratchStart ->memory before a=memory s a) /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(YadW s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
split;[intros a _;exact(f_equal(fun x=>fst x a)D)|rewrite(f_equal snd D:globals before=globals s);split;[exact Cur|reflexivity]].
- destruct(Yg9 handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ Body Men)).
pose proof(YadW s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
assert(Mmst:memory st=memory s)by exact(f_equal fst Data).
assert(Em:Ybd st)by(unfold Ybd;rewrite Gst;exact Empty).
pose proof(f_equal(@Yx F)Res)as R.
assert(KG:forall key,Qah.keeps_key key Ybet Ymd=true ->forallb(Qah.entry_ok key Ybet)(functions guestAst)=true ->
FLOOKUP(globals before)key=FLOOKUP(globals s)key).
{ intros key Ck Cl;pose proof(Yao _ _ Cl(_,st)(proj1 Mst)Ck _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)key=FLOOKUP(globals s)key);rewrite Gst;reflexivity. }
split;[|split].
+ intros a La.
assert(Act:Y9F st child rec a(memory st a))by(split;[rewrite Gst;exact Ev|split;[rewrite Gst;exact Cur|reflexivity]]).
assert(Out:Yen child rec a).
{ split.
- intros i I Eq0;apply(f_equal w2n)in Eq0;cbn[List.In]in I;
repeat destruct I as[<-|I];try contradiction;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia.
- intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia. }
pose proof(YaPj st u child rec err rv a _ Mst Em Act Ord Cells Out Loc Hand)as(_ & _ & Ma).
rewrite(f_equal fst R:memory before=memory u),Ma,Mmst;reflexivity.
+ pose proof exc_cur_cont as Ck;apply andb_true_iff in Ck as[Cl Ck];rewrite(KG _ Ck Cl);exact Cur.
+ pose proof exc_heap as Ck;apply andb_true_iff in Ck as[Cl Ck];exact(KG _ Ck Cl). }
destruct Before as(Mb & Cb & Hb).
destruct(YIT before last rec ret Cb Tail)as(Gl & Keep).
split.
- intros a La;rewrite(f_equal fst End:memory t=memory last).
destruct Keep as[Same|(_ & Safe)];[rewrite Same;exact(Mb a La)|rewrite Safe;[exact(Mb a La)|]].
intro Eq0;apply(f_equal w2n)in Eq0;rewrite Yq in Eq0 by(pose proof(proj1 Cells);lia);lia.
- rewrite(f_equal snd End:globals t=globals last),Gl;exact Hb.
Qed.
 
Definition YjAf {F}(x y:state 64 F):=(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) /\
FLOOKUP(globals y)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr") /\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\
memaddrs y=memaddrs x /\be y=be x.
End Qakd.

Module QaAP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Lemma YhW8 {F}(en:state 64 F)hp tab key segments records zones cell:
YcF en hp tab segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->
Ya en(strlit "addr")key ->w2n key+20<=dimword 64 ->
(forall x,Yct key 20 x ->exists b len,segments b len /\YA b len x) ->
Ycr segments records zones cell 8 ->
Yaan en(Yij cell(memory en cell)).
Proof.
intros Cat Al(Lo & Hi)K Fit Q Cell.
destruct(YbVA en hp tab segments records zones Cat)as(H & Name & Base & Ix & Bounds & Resident).
destruct(YaMP _ _ _ _ _ cell Cell ltac:(unfold YA;lia))as(Covered & Away).
exists hp,tab,key,segments,(YJH records zones);split;[exact H|split;[exact Al|split;[exact Hi|split;[exact Lo|split;[exact Name|split;[exact K|split;[exact Ix|split;[exact Bounds|split;[exact Q|split;[exact Fit|]]]]]]]]]].
split;[|split;intros x ->;assumption].
intros x ->;destruct Covered as(p & n & Known & Range);specialize(Bounds p n Known);unfold YA in Range;lia.
Qed.
Theorem YfAT {F}(start en b u z:state 64 F)cell
hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YcF u hp directory segments records zones ->aligned 3 hp ->96<=w2n hp<=w2n Yy ->
(forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64 /\forall x,Yct key 20 x ->exists b len,segments b len /\YA b len x) ->
Ycr segments records zones cell 8 ->memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Bsite At Run Dir A Bound Operand Region.
set(frame:=Yij cell(memory u cell)).
pose proof(Yn _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f YaME)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in *;tauto).
assert(Full:List.In f QC4.YOM)by(cbn[QC4.YOM map List.In]in *;tauto).
pose proof(Ybm8 f vs cmd ls rt Full Vec Look)as Vbody.
assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(Ya1e en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(Ya1g en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & _ & K & _ & _);eauto.
- destruct(Ya1f en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _ & _);eauto.
- destruct(Ya1h en u(YN _ _(proj1 M)_ _ Root) (Yn _ _ _ _ _ _ Bsite At))as(key & _ & K & _);eauto. }
destruct Key as(key & K);destruct(Operand key K)as(Fit & Words).
pose proof(YhW8 u hp directory key segments records zones cell Dir A Bound K Fit Words Region)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Yaan x frame)by(intros x Here;exact(YamH cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(Yahq false)x ->YaDI x frame)by(intros x Here;apply Ybe3;exact(YamH cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(Ybqy start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At(proj1 Dir) (proj2 Bound)Setup _ Run cell eq_refl).
intros x Here;exact(Ybqx cmd start en u x frame Vbody(proj1 M)Root(Yn _ _ _ _ _ _ Bsite At)Removal Here).
Qed.
End QaAP.

Module QaA4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Theorem YiXJ {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->
lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Ybk en YbG b ->
reached YbG b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
YZ u bs tx msg fence first owns ->YxM u bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\
Ybb u h r /\Yj u tx 16=Word(Yv r)) ->
memory z cell=memory u cell.
Proof.
intros M Base Root Names Look Build At Run Tables Cat Index.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tx & Fence & Msg & Top & _).
destruct Cat as(h & seg & rec & zones & old & fresh & ix & Ptr & Dir & Block & Rows & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Regions as(_ & _ & Protected & _).
refine(YfAT start en b u z cell hp dir seg rec zones f vs cmd ls rt rv M Base Root Names Look Build At Run Dir Al ltac:(lia)_ Protected).
intros key K;destruct(Index key K)as(r & h & (Fit & Words) & R & Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & (_ & Field) & _).
change(Yj u tx 16=Word(Yv q))in Field.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Ya6 u h hp r q R(proj1(proj1 Group q Iq)));congruence).
subst q;rename Iq into In.
split;[exact Fit|intros a W;destruct(Words a W)as(p & l & Piece & C)].
destruct(proj1(Sep r In p l Piece))as(q & cap & Known & Lower & Upper);exists q,cap;split;[exact Known|unfold YA in *;lia].
Qed.
End QaA4.

Module QTK.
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
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import QzI QkA Qx1 QaO QrJ.
Import Qagt Qc4 QeU QjO Qd2 QdU QmA Qpv Qar.
Definition Y8C(segments:word 64->N->Prop)(b:word 64)(n:N) (q:word 64)(len:N):=segments q len \/(q=b /\len=n).

Lemma Yi86 {F}(s:state 64 F)hp tab size stride segments(records:word 64->Prop)b len:
w2n b+len<=w2n tab ->Ym3 s hp tab size stride segments(fun _ p=>records p) ->
Ym3 s hp tab size stride(Y8C segments b len)(fun _ p=>records p).
Proof.
intros Low Old.
assert(Sep:forall ks ns ord pos cap,YdP s tab ks ns ord pos size stride cap ->
Yvl segments tab stride ks ns ord cap ->Yvl(Y8C segments b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
destruct Layout as((T & NN & O) & K & KN & _);unfold Ynz;repeat split;left;lia. }
destruct Old as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
exact(conj Ak(conj An(conj Ao(conj End(Sep _ _ _ _ _ Layout Apart))))).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Rest).
split;[exists ks,ns,ord,half,pos,next;exact(conj(Sep _ _ _ _ _(proj1(proj1 Ready))Apart)(conj Ready Rest))|].
destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros q n x Q Cell;apply(Same q n x(or_introl Q)Cell).
Qed.

Theorem YeTR {F}(s:state 64 F)hp directory segments records zones floor b len:
YcF s hp directory segments records zones ->Yvr directory records zones floor ->
88<=w2n b ->24<=len ->w2n b+len<=floor ->floor<=w2n hp ->
let more:=Y8C segments b len in
YcF s hp directory more records zones /\Ycr more records zones b len.
Proof.
intros(H & Name & Base & Bounds & Index & Lists)(Tab & Rs & Zs)Lo Wide End Fit more;split.
- split;[exact H|split;[exact Name|split;[exact Base|split]]].
+ intros q n[Q|(-> & ->)];[exact(Bounds q n Q)|lia].
+ split;[exact(Yi86 s hp directory 20 24 segments records b len ltac:(lia)Index)|].
refine(YaF2 s s hp hp segments more records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
* intros q n Q;exact(proj2(proj2(Bounds q n Q))).
* intros q n x Q Cell;reflexivity.
- split;[exists b,len;split;[right;auto|lia]|split].
+ intros ad R;right;specialize(Rs ad R);lia.
+ intros ad k q n R Z;right;specialize(Zs ad k q n R Z);lia.
Qed.
End QTK.

Module QMw.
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
Import Qdm Qb2.
Import QaN Qej Qdh Qac Qcv Qci Qbs Qav.
Local Definition Yf7R(p:prog 64):=match p with
|panLang.Call _ f(Var Global k::_)=>bool_decide(f=strlit "process_unchecked_system_transaction") && bool_decide(k=strlit "history_storage_address")
|_=>false end.
Local Definition Yi5t:=[seq_second;declaration_tail;seq_second;seq_first].
Local Example history_invocation_parent:unique_route Yi5t Yf7R YaW Yhl.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Y7G {F}(start s:state 64 F):
mapped start ->reached QG.entry_call start Yhl s ->
exists b ret,reached QG.entry_call start YaW b /\evaluate(Yk3,b)=(None,ret) /\
reached YaW b Yhl s /\Yl s=Yl ret /\clock s<=clock ret /\
FLOOKUP(locals b)(strlit "pl")=FLOOKUP(locals s)(strlit "pl").
Proof.
intros M At.
destruct(Ye9 _ _ _ _ _ _ history_invocation_parent(proj1 M)At)as(b & B & Path).
pose proof(Yd3 _ _ _ _ _ Path)as Whole.
destruct Path as(q & a & [= <-] & E1 & q2 & b0 & [= <-] & E2 & q3 & c & [= <-] & E3 & q4 & t & [= <-] & E4 & _ & <-).
assert(First:evaluate(Yk3,b)=(None,a))by(inversion E1;subst;assumption).
assert(Test:evaluate(YEv,b0)=(None,c))by(inversion E3;subst;assumption).
assert(AtC:reached QG.entry_call start(Seq YEv Yke)b0)by(eapply reached_child;[eapply reached_child;[exact B|exact E1]|exact E2]).
assert(Last:t=c).
{ change(child_run(Seq Yhl Yib)c Yhl t)in E4;destruct(seq_child_cases _ _ _ _ _ E4)as[(_ & Eq)|(Bad & _)];[exact Eq|discriminate Bad]. }
subst t.
assert(U:unique_route[seq_second;declaration_tail;seq_second](path_mark[seq_first]Yf7R)YaW Yke)by(vm_compute;repeat split;reflexivity).
assert(Pre:follows_route[seq_second;declaration_tail;seq_second]YaW b Yke c)by(exists YqL,a;split;[reflexivity|split;[exact E1|]];exists(Seq YEv Yke),b0;split;[reflexivity|split;[exact E2|]];exists Yke,c;split;[reflexivity|split;[exact E3|split;reflexivity]]).
pose proof(Yre _ _ _ _(strlit "pl")_ _ U eq_refl(proj1(path_mapped _ _ _ _ M B))Pre)as Pl.
pose proof(YBX(fun x:state 64 F=>x)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))b0 _ _(proj1(path_mapped _ _ _ _ M AtC))Test)as Same.
exists b,a;split;[exact B|split;[exact First|split;[exact Whole|split]]].
- inversion E2;subst;exact Same.
- pose proof(YA8 _ _ _ _ E2);pose proof(evaluate_clock _ _ _ _ Test);split;[lia|now symmetry].
Qed.
End QMw.

Module QUj.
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
Import QTK Qd2 QlC QjO Qc4 QmA Qpv QaL Qaq QeU QdU.
Lemma YaKj parts records zones prefix len b bytes:
Ycr parts records zones b bytes ->
Ycr(Y8C parts prefix len)records zones b bytes.
Proof.
intros((q & n & Known & Lo & Hi) & Apart);split;[exists q,n;exact(conj(or_introl Known)(conj Lo Hi))|exact Apart].
Qed.
Lemma YfAr {F}(s:state 64 F)hp tab parts records zones floor cell:
YcF s hp tab parts records zones ->Yvr tab records zones floor ->
104<=w2n cell ->w2n cell+8<=floor ->floor<=w2n hp ->
let more:=Y8C parts(n2w 88) (w2n cell+8-88)in
YcF s hp tab more records zones /\Ycr more records zones cell 8.
Proof.
intros Dir Floor Low High Limit.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
assert(P:w2n prefix=88)by reflexivity.
destruct(YeTR s hp tab parts records zones floor prefix len Dir Floor ltac:(lia)ltac:(unfold len;lia)ltac:(unfold len;lia)Limit)as(D & Cover).
set(more:=Y8C parts prefix len)in *.
assert(Cell:Ycr more records zones cell 8).
{ split;[exists prefix,len;split;[right;auto|unfold len;lia]|].
destruct Floor as(_ & R & Z);split.
- intros ad I;right;specialize(R ad I);lia.
- intros ad k p cap I Zone;right;specialize(Z ad k p cap I Zone);lia. }
exact(conj D Cell).
Qed.
Theorem YeTg {F}(s:state 64 F)bo arr pl rows n bs pivot cell:
YbO s bo arr pl rows n bs pivot ->
104<=w2n cell ->w2n cell+8<=w2n arr+128 ->
YbO s bo arr pl rows n bs cell.
Proof.
intros(Pay & Journal & Index & hp & tab & parts & records & zones & buf & floor & Dir & Views & Floor & Bound & Key & End & Block & _ & Buf & Sk)Low High.
pose(prefix:=n2w 88:word 64);pose(len:=w2n cell+8-88).
set(more:=Y8C parts prefix len).
destruct(YfAr s hp tab parts records zones floor cell Dir Floor Low ltac:(lia) (proj2 Bound))as(D & Cell).
assert(V: Y0K s hp bs more records zones).
{ destruct Views as(B & Ix);split.
- intros items Slots Ready r Member q bytes Seg;apply YaKj;exact(B items Slots Ready r Member q bytes Seg).
- intros r Name Ready q bytes Seg;apply YaKj;exact(Ix r Name Ready q bytes Seg). }
split;[exact Pay|split;[exact Journal|split;[exact Index|]]].
exists hp,tab,more,records,zones,buf,floor;split;[exact D|split;[exact V|split;[exact Floor|split;[exact Bound|split;[exact Key|split;[exact End|]]]]]].
exact(conj(YaKj _ _ _ prefix len _ _ Block)(conj Cell(conj(YaKj _ _ _ prefix len _ _ Buf)(YaKj _ _ _ prefix len _ _ Sk)))).
Qed.

Import QMw QbR Qdh.
End QUj.

Module Qayn.
Import Base Classical.
Import words.
Import panSem.
Import QUj QTK Qd2 QlH Qjj Qem Qv9 QAh QeU.
Open Scope N_scope.
Lemma YiyS parts records zones bs tx buf pivot cell:
let p:=n2w 88:word 64 in let n:=w2n cell+8-88 in let more:=Y8C parts p n in
YPY parts records zones bs tx buf pivot ->Ycr more records zones cell 8 ->
YPY more records zones bs tx buf cell.
Proof.
intros p n more(B & T & _ & Buf & Key)Cell;unfold YPY.
exact(conj(YaKj _ _ _ p n _ _ B)(conj(YaKj _ _ _ p n _ _ T)(conj Cell(conj(YaKj _ _ _ p n _ _ Buf)(YaKj _ _ _ p n _ _ Key))))).
Qed.
Theorem YgyB {F}(s:state 64 F)bs pl rows count bo arr tx log buf pivot dir floor packet bytes cell:
YxM s bs pl rows count bo arr tx log buf pivot dir floor packet bytes ->
104<=w2n cell ->w2n cell+8<=floor ->
YxM s bs pl rows count bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & Group & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SI & Floor & Bound & Regions & Reads & IX)Low End.
pose(p:=n2w 88:word 64);pose(n:=w2n cell+8-88);pose(more:=Y8C parts p n).
destruct(YfAr s hp dir parts records zones floor cell Dir Floor Low End Bound)as(D & Cell).
exists hp,more,records,zones,old,fresh,ix.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r Member q k Seg;apply YaKj;exact(Sep r Member q k Seg).
- intros q k Seg;apply YaKj;exact(SI q k Seg).
- exact(YiyS _ _ _ _ _ _ pivot cell Regions Cell).
- intros q k Piece;apply Reads;eapply YvN;[exact Dir|intros;reflexivity|exact Piece].
Qed.
End Qayn.

Module QayO.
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
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QaD7 QIu Qlw Qdp Qazi.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q3o QRt.
Import Qac Qcb.
Import Qchs QNs QhO.
Import Qajq QaG QawL.
Theorem Y64 {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder msg fence first:
code initial=Yi ->reached QG.entry_call initial Ydw x ->
List.In(f,body)Ysj ->reached Ydw x body u ->Ya u(strlit "addr")addr ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log builder msg fence first ->
exists hp r,Yo x hp /\Ybb x hp r /\Yj x tx 16=Word(Yv r) /\
Yas r=20 /\Yb5 20(YV r)addr.
Proof.
intros C Start Target At K Captured G.
destruct(Yfmq initial x u f body addr C Start Target At K)
as(item & finish & aw & i & value & Aw & T & I & Call & Frame).
destruct G as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & _ & Group & _).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybg x tx _ _ spec Rows Member)as(xs & r & ys & Eq & (_ & Field) & Width & _).
change(Yj x tx 16=Word(Yv r))in Field;change(Yas r=20)in Width.
assert(In:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group r In))as Ready.
exists hp,r;split;[exact H|split;[exact Ready|split;[exact Field|split;[exact Width|]]]].
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yl item)=memaddrs(Yl x));now rewrite Frame).
pose proof(YczF x hp r Ready item Dom ltac:(intros b len a Seg Cell;change(memory(Yl item)a=memory(Yl x)a);now rewrite Frame))as Classified.
assert(Name:aw=Yv r)by(pose proof(Captured aw Aw);congruence).
destruct(Ycib item finish(Yv r)i _ _ ltac:(now rewrite <-Name)I Classified Call)as[Bad|(key & val & E & Fit & Q)];[discriminate Bad|].
injection E as -> ->;rewrite Width in Fit,Q;exact(conj Fit Q).
Qed.
End QayO.
