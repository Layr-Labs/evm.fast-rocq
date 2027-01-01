From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0010 ProofBatch0011 ProofBatch0038 ProofBatch0041 ProofBatch0039 ProofBatch0024 ProofBatch0034 ProofBatch0040 ProofBatch0042 ProofBatch0009 ProofBatch0017 ProofBatch0015 ProofBatch0008 ProofBatch0027 ProofBatch0019 ProofBatch0030 ProofBatch0020 ProofBatch0033 ProofBatch0031.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
Module QaIB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP QaZ QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA.
Lemma Yc60 {F} root(start:state 64 F)a ch out slots:mapped start ->slots<=2^58 ->w2n ch+slots*32<=dimword 64 ->w2n a+8<=w2n ch ->w2n out+32<=dimword 64 ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) -> (forall call s,reached root start call s ->Yc5t call=true ->YaK(w2n a+8)(globals s)) ->forall ops,forallb(field_fits(slots*32))ops=true ->forall s t ret,Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->reached root start(emit_fields slots ops)s ->evaluate(emit_fields slots ops,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Cap Room Old Fit Outside Floors ops;induction ops as[|op ops IH];intros Good s t ret Ch O Site E.
- destruct(YaE(Yc5u slots)_ _ _ _ eq_refl E)as(u&Merge&End).
destruct(YaE Yc5P _ _ _ _ eq_refl End)as(z&Rel&R).
assert(Here:reached root start(Yc5u slots)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ s Here eq_refl)as(hp&H&Low&Hi);pose proof(YJ _ _(proj1 M)_ _ Here)as C.
pose proof(Yc5F s u(loc "ch")(panLang.Const(n2w slots))(panLang.Const(n2w slots))(loc "out")hp out slots C H Hi O eq_refl Cap Fit Merge)as W.
rewrite(Yp5 _ _ _ R);change(memory z a=memory s a);rewrite(Yc5R u z(eq_trans(evaluate_code_invariant _ _ _ _ Merge)C)Rel);exact(W a Low Outside).
- apply Bool.andb_true_iff in Good as(Test&Next).
assert(Fall:QcG.falls_through(Yc5s op)=true)by(destruct op;reflexivity).
destruct(YaE(Yc5s op)_ _ _ _ Fall E)as(u&Field&Tail).
assert(Here:reached root start(Yc5s op)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ _ Here(field_observed op))as(hp&H&Low&Hi).
pose proof(field_frame s u hp ch a(slots*32)op(path_mapped _ _ _ _ M Here)H Hi Low Ch Room Old Test Field)as W.
assert(L:locals u=locals s)by(destruct op;exact(proj1(YyI _ _ _ _ Field))).
assert(At:reached root start(emit_fields slots ops)u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Field]).
rewrite(IH Next u t ret ltac:(unfold Ya;rewrite L;exact Ch)ltac:(unfold Ya;rewrite L;exact O)At Tail);exact W.
Qed.
Definition Yc61(p:prog 64):=forall F(s t:state 64 F)hp out ret,mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Yc4z s t hp out.
Theorem Yc62 slots p:slots<=2^58 ->Yc5x slots p ->Yc61 p.
Proof.
intros Cap(Shape&Fields&Marks&Pure&NoInit)F s t hp out ret M H Fit O Room E;set(ops:=Yc5w p)in*.
assert(Size:forall b:state 64 F,eval b(Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)])=Some(ValWord(n2w(slots*32)))).
{ intro b;change(Some(ValWord((n2w slots:word 64)*n2w 32)%w)=Some(ValWord(n2w(slots*32))));rewrite word_mul_n2w;reflexivity. }
rewrite Shape in E;destruct(Yc5z s t(strlit "ch")_(emit_fields slots ops)hp out(slots*32)ret ltac:(discriminate)M H Fit O ltac:(change(2^58)with 288230376151711744 in Cap;change(dimword 64)with 18446744073709551616;lia)Size E)as(b&fin&Site&Ch&Ob&CellsFit&Mem&Tail&End).
change(reached(Yc5v slots ops)s(emit_fields slots ops)b)in Site;rewrite<-Shape in Site.
intros a Old Outside;assert(Floor:YaK(w2n a+8)(globals s))by(exists hp;split;[exact H|lia]).
assert(All:forall call st,reached p s call st ->Yc5t call=true ->YaK(w2n a+8)(globals st)).
{ intros call st Path Mark;refine(YnQ p s _(proj1 M)_ Yc5t field_writers_excluded Marks Pure Floor call st Path Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)p s q y(proj1 M)NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
rewrite End,(Yc60 p s a hp out slots M Cap CellsFit Old Room Outside All ops Fields b fin ret Ch Ob Site Tail),Mem;reflexivity.
Qed.
End QaIB.
Module QaIC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB.
Theorem Yc63:Yc61(Yh guestFn_htr_withdrawal).
Proof. apply(Yc62 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc64:Yc61(Yh guestFn_htr_deposit).
Proof. apply(Yc62 5);[change(5<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc65:Yc61(Yh guestFn_htr_wdreq).
Proof. apply(Yc62 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc66:Yc61(Yh guestFn_htr_cons).
Proof. apply(Yc62 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc67:Yc61(Yh guestFn_htr_bdep).
Proof. apply(Yc62 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem Yc68:Yc61(Yh guestFn_htr_bexit).
Proof. apply(Yc62 2);[change(2<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
End QaIC.
Module QaID.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC.
Lemma Yc69 {F}(s t:state 64 F)f key body src dst hp out:FLOOKUP Yi(strlit f)=Some([(key,One);(strlit "out",One)],(body,One)) ->Yc61 body ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard f[src;dst],s)=(None,t) ->Yc4z s t hp out.
Proof.
intros Fn Frame M H Fit D Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src);[injection Args as<-|discriminate Args].
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Frame F en z hp out rv M H Fit _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc6A {F}(s t:state 64 F)f src dst hp out:List.In f["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"] ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard f[src;dst],s)=(None,t) ->Yc4z s t hp out.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- apply(Yc69 s t _(strlit "w") (Yh guestFn_htr_withdrawal)src dst hp out);[vm_compute;reflexivity|exact Yc63].
- apply(Yc69 s t _(strlit "e") (Yh guestFn_htr_deposit)src dst hp out);[vm_compute;reflexivity|exact Yc64].
- apply(Yc69 s t _(strlit "e") (Yh guestFn_htr_wdreq)src dst hp out);[vm_compute;reflexivity|exact Yc65].
- apply(Yc69 s t _(strlit "e") (Yh guestFn_htr_cons)src dst hp out);[vm_compute;reflexivity|exact Yc66].
- apply(Yc69 s t _(strlit "e") (Yh guestFn_htr_bdep)src dst hp out);[vm_compute;reflexivity|exact Yc67].
- apply(Yc69 s t _(strlit "e") (Yh guestFn_htr_bexit)src dst hp out);[vm_compute;reflexivity|exact Yc68].
Qed.
End QaID.
Module QaIE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QhC Qac QaP QaY QaZ QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import QhC Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC Qje.
Definition Yc6B:exp 64:=Op Add[loc "p";Panop Mul[loc "i";loc "sz"]].
Definition Yc6C:=indexed_address(strlit "roots")(strlit "i")32.
Definition Yc6D(c:N*string):prog 64:=If(Cmp Equal(loc "kind")(panLang.Const(n2w(fst c)))) (discard(snd c)[Yc6B;Yc6C])panLang.Skip.
Definition Yc6E:list(N*string):=[(0,"htr_deposit");(1,"htr_wdreq");(2,"htr_cons");(3,"htr_bdep");(4,"htr_bexit")].
Definition Yc6F:prog 64:=Assign Local(strlit "i")(Op Add[loc "i";panLang.Const(n2w 1)]).
Fixpoint request_dispatch cs:=match cs with[]=>Yc6F|c::rest=>Seq(Yc6D c)(request_dispatch rest)end.
Definition Yc6G:exp 64:=Cmp Less(loc "i")(loc "n").
Definition request_hash_loop:=While Yc6G(request_dispatch Yc6E).
Definition Yc6H(p:prog 64):=existsb(fun c=>bool_decide(p=Yc6D c))Yc6E.
Lemma Yc6I c:In c Yc6E ->Yc6H(Yc6D c)=true.
Proof. intro H;apply existsb_exists;exists c;split;[exact H|apply bool_decide_spec;reflexivity]. Qed.
Lemma Yc6J {F}(s t:state 64 F)c roots i n hp a:In c Yc6E ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->Ya s(strlit "roots")roots ->Ya s(strlit "i")i ->w2n i<n ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->evaluate(Yc6D c,s)=(None,t) ->locals t=locals s/\memory t a=memory s a.
Proof.
intros Member M H Hi Old R I Less Room Below E;destruct(Yb55 _ _ _ _ _ E)as[Call|Skip].
- assert(Name:List.In(snd c)["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto. }
assert(Addr:w2n(YgU roots i 32)=w2n roots+32*w2n i).
{ unfold YgU,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;rewrite(N.mod_small(w2n i*32))by lia;rewrite N.mod_small by lia;lia. }
split;[exact(proj1(YyI _ _ _ _ Call))|].
apply(Yc6A s t(snd c)Yc6B Yc6C hp(YgU roots i 32)Name M H Hi(YuZ _ _ _ _ _ _ R I)ltac:(rewrite Addr;lia)Call a Old);left;rewrite Addr;lia.
- rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;auto.
Qed.
Lemma Yc6K {F} root(start:state 64 F)a roots i n:mapped start ->w2n i<n ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots -> (forall p s,reached root start p s ->Yc6H p=true ->YaK(w2n a+8)(globals s)) ->forall cs,incl cs Yc6E ->forall s t,reached root start(request_dispatch cs)s ->Ya s(strlit "roots")roots ->Ya s(strlit "i")i ->evaluate(request_dispatch cs,s)=(None,t) ->exists u,reached root start Yc6F u/\locals u=locals s/\memory u a=memory s a/\evaluate(Yc6F,u)=(None,t).
Proof.
intros M Less Room Below Floors cs;induction cs as[|c rest IH];intros Sub s t Site R I E.
- exists s;auto.
- destruct(Ya2 _ _ _ _ E)as(u&Choice&Tail).
assert(At:reached root start(Yc6D c)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Member:In c Yc6E)by(apply Sub;left;reflexivity).
destruct(Floors _ _ At(Yc6I _ Member))as(hp&H&Old&Hi).
destruct(Yc6J s u c roots i n hp a Member(path_mapped _ _ _ _ M At)H Hi Old R I Less Room Below Choice)as(L&W).
destruct(IH ltac:(intros x X;apply Sub;right;exact X)u t ltac:(eapply reached_child;[exact Site|apply seq_right_run;exact Choice])ltac:(unfold Ya;rewrite L;exact R)ltac:(unfold Ya;rewrite L;exact I)Tail)as(v&Last&Ls&Cell&Run).
exists v;split;[exact Last|rewrite Ls,L,Cell,W;auto].
Qed.
End QaIE.
Module QaIF.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7.
Import alignment.
Import QcW.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaS QaP QaZ QU QbB.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qdx Q1Z Q09 QdO Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm Qdx.
Lemma Yc6L {F}(s:state 64 F)j n w:j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->eval s Yc6G=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn[Yc6G loc eval];rewrite I,N;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros[= <-]NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold YeQ in*;change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in*by lia;lia.
Qed.
Theorem Yc6M {F} root(start s t:state 64 F)roots n a:mapped start ->reached root start request_hash_loop s ->n<=2^32 ->Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots -> (forall p st,reached root start p st ->Yc6H p=true ->YaK(w2n a+8)(globals st)) ->evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map Site Bound R I Nw Room Old Floor Run.
assert(A:forall fuel st j,clock st=fuel ->j<=n ->reached root start request_hash_loop st ->Ya st(strlit "roots")roots ->Ya st(strlit "i")(n2w j) ->Ya st(strlit "n")(n2w n) ->evaluate(request_hash_loop,st)=(None,t) ->memory t a=memory st a).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st j<- Le At Rs Is Ns E.
unfold request_hash_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st Yc6G)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as<-;reflexivity].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
set(body:=request_dispatch Yc6E)in*;destruct(evaluate(body,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfF body eq_refl _ _ _ Step)as Q;destruct r;try discriminate;contradiction.
- pose proof(Yc6L st j n w Le Bound Is Ns G Nz)as Less.
assert(Here:reached root start body(dec_clock st))by(eapply reached_child;[exact At|apply(while_body_run Yc6G body st w G Nz Time)]).
assert(Bits:w2n(n2w j:word 64)=j)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia]).
destruct(Yc6K root start a roots(n2w j)n Map ltac:(rewrite Bits;exact Less)Room Old Floor Yc6E(fun _ P=>P) (dec_clock st)z Here Rs Is Step)as(u&_&_&Cell&Bump).
destruct(YcZ _ _ _ _ Bump)as(x&V&Z);assert(W:memory z a=memory st a)by(rewrite Z;exact Cell).
assert(Back:reached root start request_hash_loop z)by(eapply reached_child;[exact At|apply(while_next_run Yc6G body st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
pose proof(Yhx(strlit "roots")body 0 eq_refl(dec_clock st)roots Rs)as R2;pose proof(Yhx(strlit "n")body 0 eq_refl(dec_clock st) (n2w n)Ns)as N2;pose proof(Yhx(strlit "i")body 1 eq_refl(dec_clock st) (n2w j)Is)as I2;rewrite Step,(proj1 WORD_ADD_0)in R2,N2;rewrite Step,word_add_n2w in I2.
exact(eq_trans(IH(clock z)ltac:(lia)z(j+1)eq_refl ltac:(lia)Back R2 I2 N2 E)W). }
exact(A(clock s)s 0 eq_refl ltac:(lia)Site R I Nw Run).
Qed.
End QaIF.
Module QaIG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QaZ QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIF.
Definition Yc6N(p:prog 64):=match p with|If _(panLang.Call _ f _)_=>existsb(fun c=>bool_decide(f=strlit(snd c)))Yc6E|_=>false end.
Lemma Yc6O p:Yc6H p=true ->Yc6N p=true.
Proof. intros Check;apply existsb_exists in Check as(c&Member&Eq);apply bool_decide_spec in Eq;subst p;destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. Qed.
Example request_choice_writers:forallb(YaF Yc6N Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc6P {F}(s t:state 64 F)roots n a:mapped s ->YaK(w2n a+8)(globals s) ->n<=2^32 ->Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Floor Cap R I Nw Room Old E;refine(Yc6M request_hash_loop s s t roots n a M(reached_root _ _)Cap R I Nw Room Old _ E).
intros p st Path Mark;refine(YnQ request_hash_loop s _(proj1 M)_ Yc6N request_choice_writers ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Floor p st Path(Yc6O p Mark)).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)request_hash_loop s q y(proj1 M)ltac:(vm_compute;reflexivity)Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaIG.
Module QaIH.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS Qdc QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qbc Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIB QaIC QaID QaIE QaHm QaIA.
Definition Yc6Q:exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Lemma Yc6R {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->eval s Yc6Q=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn[Yc6Q eval loc extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma Yc6S {F}(s t:state 64 F)tail hp out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->evaluate(Yc5y(strlit "roots")Yc6Q tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached(Yc5y(strlit "roots")Yc6Q tail)s tail b/\ Ya b(strlit "roots")hp/\Ya b(strlit "out")out/\Ya b(strlit "n")(n2w n) /\ w2n hp+(n*32+32)<=dimword 64/\memory b=memory s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap E;set(p:=Yc5y(strlit "roots")Yc6Q tail).
assert(Small:n*32+32<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
destruct(YrJ _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs&pc&ls&sh&val&z&f1&Args&Look&_&Mark&_&At&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YdD _(Yb3 2)(Yh guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(C:code c=Yi)by(exact(YJ p s(proj1 M)_ _ At)).
destruct(YrJ _ _ _ _ _ p s c f1 ret At Body)as(args&pc2&ls2&sh2&r&y&fin&A&L&_&Call&_&Here&Tail& ->).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
cbn[extra.OPT_MMAP]in A;rewrite(Yc6R c n Nc)in A;injection A as<-.
unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en y(n2w(n*32+32))r C eq_refl Call)as(base&Ptr&Room&Limit& -> &Mem&_)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yab hp(n2w(n*32+32))))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaT|];split.
- unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nc|];split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaIH.
Module QaII.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QaZ QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHw QaHx QaHy QaI4 QaHs QaHl QaHg.
Lemma Yc6T {F}(s t:state 64 F)data count dest hp out n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize_progressive"[data;count;dest],s)=(None,t) ->Yc4z s t hp out.
Proof.
intros M H Fit O Nw Bound Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_merkleize_progressive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc5e en z hp out n rv M H Fit _ _ Bound Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc6U:=discard "merkleize_progressive"[loc "roots";loc "n";loc "out"].
Definition Yc6V:=discard "mix_in_length"[loc "out";loc "len";loc "out"].
Definition Yc6W {F}(s t:state 64 F) (hp scratch out:word 64):=forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Theorem Yc6X {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_htr_plist_chunks,s)=(Some(panSem.Return ret),t) ->Yc6W s t hp scratch out.
Proof.
intros M H Fit Sc ScratchFit O Nw Bound Room E.
destruct(YaE Yc6U _ _ _ _ eq_refl E)as(u&Build&Tail).
destruct(YaE Yc6V _ _ _ _ eq_refl Tail)as(v&Mix&R).
pose proof(Yc6T s u(loc "roots")(loc "n")(loc "out")hp out n M H Fit O Nw Bound Room Build)as W.
pose proof(proj1(YyI _ _ _ _ Build))as Lu.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact O).
assert(Su:FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_&Entries&_);rewrite(Yap _ _ Entries(Yc6U,s)(proj1 M)eq_refl _ _ Build);exact Sc. }
destruct(YbM _ _ _ _ _ Mix Logic.I)as(args&pc&ls&sh&rv&last&Args&L&Run&_& ->).
change(extra.OPT_MMAP(eval u)[loc "out";loc "len";loc "out"]=Some args)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval u(loc "out")=Some(ValWord out))in Ou;rewrite Ou in Args;destruct(eval u(loc "len"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)))by(vm_compute;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Build)(proj1 M))as Cu;unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(Yc4A en last scratch out rv Cu Su ltac:(unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ScratchFit Room Run)as Wm end.
intros a Old S D;rewrite(Yp5 _ _ _ R);change(memory last a=memory s a);exact(eq_trans(Wm a S D)(W a Old D)).
Qed.
End QaII.
Module QaIJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHw QaHx QaHy QaI4 QaHs QaHl QaII QaI6 QaI5 QaI1 QaI7.
Lemma Yc6Y {F}(s t:state 64 F)data count len dest hp scratch out n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_plist_chunks"[data;count;len;dest],s)=(None,t) ->Yc6W s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s len);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc6X en z hp scratch out n rv M H Fit Sc Safe _ _ Cap Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc6Z:=discard "htr_plist_chunks"[Yc5i 0;Yc5i 1;loc "n";loc "out"].
Theorem Yc6a {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_htr_pbytes,s)=(Some(panSem.Return ret),t) ->Yc6W s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(Yc5j s t(Seq Yc6Z release_return)hp out n ret M H Fit Nw O Cap E)as(b&fin&next&Mb&Range&Hn&Count&Ob&_&Sb&Tmp&Body&End).
destruct(YaE Yc6Z _ _ _ _ eq_refl Body)as(u&ListRun&Rest).
destruct(YaE Yc5P _ _ _ _ eq_refl Rest)as(z&Rel&R).
pose proof(Yc6Y b u(Yc5i 0)(Yc5i 1)(loc "n")(loc "out")next scratch out((n+31)/32)Mb Hn(proj2 Range) (eq_trans Sb Sc)Ob Count ltac:(change(2^32)with 4294967296 in Cap|-*;lia)Safe Room ListRun)as W.
intros a Old S D;rewrite End,(Yp5 _ _ _ R);change(memory z a=memory s a);rewrite(Yc5R u z(eq_trans(evaluate_code_invariant _ _ _ _ ListRun)(proj1 Mb))Rel).
rewrite(W a ltac:(lia)S D);apply Tmp;left;exact Old.
Qed.
End QaIJ.
Module QaIK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS Qdc QaM QdV QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa Qbe QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaS Qac QaP QaY QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qdx Q1Z Q09 QdO Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QdV QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm Qdx QaIG QaIH QaIJ QaII.
Definition Yc6b:=Yh guestFn_htr_request_list.
Definition Yc6c:=discard "htr_plist_chunks"[loc "roots";loc "n";loc "n";loc "out"].
Definition Yc6d:=Seq request_hash_loop(Seq Yc6c release_return).
Definition Yc6e(p:prog 64):=match p with While _(Seq h _)=>Yc6N h|_=>invokes_name(strlit "htr_plist_chunks")p end.
Example request_list_writers:forallb(YaF Yc6e Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc6f {F}(s t:state 64 F)hp scratch out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc6b,s)=(Some(panSem.Return ret),t) ->Yc6W s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(Yc6S s t(Dec(strlit "i")One(panLang.Const(n2w 0))Yc6d)hp out n ret M H Fit O Nw Cap E)as(b&fin&Site&Roots&Ob&Nb&Space&Before&Decl&End).
change(reached Yc6b s(Dec(strlit "i")One(panLang.Const(n2w 0))Yc6d)b)in Site.
destruct(Yc0X _ _ _ _ Yc6b s b fin ret Site Decl)as(v&f&Zero&Inside&Body&End2).
injection Zero as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(c:=st)in*end.
destruct(QaA.YdA request_hash_loop _ _ _ _(fun x z v X=>YfF request_hash_loop eq_refl x z _ X)Body)as(u&Loop&Tail).
destruct(YaE Yc6c _ _ _ _ eq_refl Tail)as(y&Hash&Close).
destruct(YaE Yc5P _ _ _ _ eq_refl Close)as(z&Release&Done).
assert(At:reached Yc6b s request_hash_loop c)by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Final:reached Yc6b s Yc6c u)by(eapply reached_child;[eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(Rc:Ya c(strlit "roots")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Roots).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Oc:Ya c(strlit "out")out)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ob).
pose proof(Yhx(strlit "out")request_hash_loop 0 eq_refl c out Oc)as Ou;pose proof(Yhx(strlit "n")request_hash_loop 0 eq_refl c(n2w n)Nc)as Nu;rewrite Loop,(proj1 WORD_ADD_0)in Ou,Nu.
destruct length_path_checks as(_&K&_);pose proof(proj2(Yai _ _ K Yc6b s _ _(proj1 M)eq_refl Final))as Key.
intros a Old Sep D;assert(Floor:YaK(w2n a+8)(globals s))by(exists hp;split;[exact H|lia]).
assert(Floors:forall p st,reached Yc6b s p st ->Yc6e p=true ->YaK(w2n a+8)(globals st)).
{ intros p st Path Mark;refine(YnQ Yc6b s _(proj1 M)_ Yc6e request_list_writers eq_refl eq_refl Floor p st Path Mark).
intros q y0 args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Yc6b s q y0(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
pose proof(Yc6P c u hp n a(path_mapped _ _ _ _ M At)(Floors _ _ At eq_refl)Cap Rc(YaT _ _ _)Nc ltac:(lia)Old Loop)as W.
destruct(Floors _ _ Final eq_refl)as(next&Hn&Low&Hi).
pose proof(Yc6Y u y(loc "roots")(loc "n")(loc "n")(loc "out")next scratch out n(path_mapped _ _ _ _ M Final)Hn Hi(eq_trans Key Sc)Ou Nu Cap Safe Room Hash a Low Sep D)as V.
rewrite End,End2,(Yp5 _ _ _ Done);change(memory z a=memory s a);rewrite(Yc5R y z(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YJ _ _(proj1 M)_ _ Final))Release),V,W;change(memory b a=memory s a);rewrite Before;reflexivity.
Qed.
End QaIK.
Module QaIL.
Import Base.
Import words.
Import lemmas.
Import Qa0h.
Open Scope N_scope.
Import Qa6j.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r:=exists hi,q=hi*2^i/\ a/2^i=d*hi+r/\ r<d.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->let v:=Yb5D a j r in if v<? d then prefix_division a j q v else prefix_division a j(N.lor q(2^j)) (v-d).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb5E a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v)by(unfold v,Yb5D;nia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite<-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,Yb5D in*;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d/\r=a mod d.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End QaIL.
Module QaIM.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qje Qa6j QT QU QbB QFt.
Open Scope N_scope.
Import Qa6k QaZ.
Local Opaque evaluate.
Import QaIL.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w d) /\ Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\ w2n iw=i/\ prefix_division d(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb5J,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya2 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcZ _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya2 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcZ _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<d)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb5H=Some rv)in V.
rewrite(Yb5M u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)ltac:(lia)),J in V.
injection V as<-;set(v:=Yb5D(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb5D;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w d))by(unfold z,u;slots).
pose proof(division_bit d(proj1 width)_ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb5I,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb5I evaluate_body eval QFt.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?d)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya2 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcZ _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QFt.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w d)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcZ _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4m=Some val)in V.
rewrite(Yb5N y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:d<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4q;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End FixedWidth.
End QaIM.
Module QaIN.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qje Qa6j QT QU QBL QFt.
Open Scope N_scope.
Import Qa6k Qa6l QhR Qa1.
Local Opaque evaluate.
Import Qa6m QaIL QaIM.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state d s a i ->evaluate(Yb5K,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb5K evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2O eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb5J,dec_clock s))as[res u]eqn:Body.
destruct(Yb4u Yb5J eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration d width(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yb5P,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb5K Yb5O,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb5K,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YOe(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb5K eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer d _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb5O evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Theorem guest_divide_fixed_width {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w d) ->evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0)by(intro Eq;rewrite Eq in Dw;change(0=d)in Dw;lia).
assert(Guard:evaluate(Yb5Q,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5Q Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[ValWord word_cmp];destruct(bool_decide((n2w d:word 64)=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite(evaluate_eqn Yb5R s)in E.
change Yb5R with(If(Cmp Lower(local_arg "a")(local_arg "b")) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)d)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb5P,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb5P,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End FixedWidth.
End QaIN.
Module QaIO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qax Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import QaD Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QaZ QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m Qn8.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID Qje QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ.
Definition Yc6g(p:prog 64):=match p with Seq g _=>g|_=>panLang.Skip end.
Definition Yc6h(p:prog 64):=match p with Seq _ q=>q|_=>panLang.Skip end.
Lemma Yc6i {F}(s t:state 64 F)g arg:evaluate(If g(discard "ssz_fail"[arg])panLang.Skip,s)=(None,t) ->locals t=locals s.
Proof. intro E;destruct(Yb55 _ _ _ _ _ E)as[Call|Skip];[exact(proj1(YyI _ _ _ _ Call))|rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;injection Skip as<-;reflexivity]. Qed.
Theorem Yc6j {F}(s t:state 64 F)bytes stride ret:code s=Yi ->Ya s(strlit "len")bytes ->Ya s(strlit "sz")(n2w stride) ->0<stride<=192 ->evaluate(Yh guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w(w2n bytes/stride)).
Proof.
intros C Len Size Width E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size,Len in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(guest_divide_fixed_width stride Width en z bytes val eq_refl eq_refl Body)as ->end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE(Yc6g Ybyj)_ _ _ _ eq_refl Tail)as(u&G1&Suffix).
destruct(YaE(Yc6g(Yc6h Ybyj))_ _ _ _ eq_refl Suffix)as(y&G2&End).
assert(L:locals y=locals b)by(exact(eq_trans(Yc6i u y _ _ G2)(Yc6i b u _ _ G1))).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End.
unfold b in End;cbn[set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End.
change((if size_of_sh_with_ctxt(structs y)One<=?32 then(Some(panSem.Return(ValWord(n2w(w2n bytes/stride):word 64))),empty_locals y)else(Some Error,y))=(Some(panSem.Return ret),last))in End;destruct(_<=?_)in End;[injection End as<- _;reflexivity|discriminate].
Qed.
End QaIO.
Module QaIP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QZ Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QhC QaP QaY QaZ QU.
Import asm.
Import QaB QwZ Qdb.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import QhC Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ Qa00 QaGS QaGT QaGU.
Definition Yc6k:exp 64:=Op Sub[indexed_address(strlit "offs")(strlit "i")8;panLang.Const(n2w 8)].
Lemma Yc6l {F}(s t:state 64 F)offs j:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "i")(n2w(j+1)) ->j<1073741824 ->evaluate(Y8x,s)=(None,t) ->exists prev cur,memory s(YgU offs(n2w j)8)=panSem.Word prev/\memory s(YgU offs(n2w(j+1))8)=panSem.Word cur/\w2n prev<=w2n cur.
Proof.
intros C O I Small E;change(evaluate(Dec(strlit "o")One(panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If Ybz2(discard "ssz_fail"[panLang.Const(n2w 10)])panLang.Skip)Ybz4),s)=(None,t))in E.
destruct(YdW _ _ _ _ _ _ E)as(v&last&Read&Run&_);destruct(Yg4 _ _ _ Read)as(cur& ->).
destruct(Ya2 _ _ _ _ Run)as(u&Gate&Rest);set(en:=set_var(strlit "o")(ValWord cur)s)in*.
pose proof(Ybyy en u Ybz2(n2w 10)C Gate)as Pass.
rewrite evaluate_eqn in Gate;cbn[evaluate_body]in Gate;rewrite Pass in Gate;change(evaluate(panLang.Skip,en)=(None,u))in Gate;rewrite evaluate_eqn in Gate;cbn[evaluate_body]in Gate;injection Gate as<-.
destruct(Ya2 _ _ _ _ Rest)as(y&Guard&Bump).
assert(Id:Ya en(strlit "i")(n2w(j+1)))by(apply Yat;[discriminate|exact I]).
assert(Base:Ya en(strlit "offs")offs)by(apply Yat;[discriminate|exact O]).
assert(Positive:eval en(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1))).
{ cbn[loc eval];rewrite Id;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64))with 0%Z;unfold Zs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808(j+1));[lia|];destruct(Z.ltb_spec 0(Z.of_N(j+1)));[reflexivity|lia]. }
change(evaluate(If(Cmp Less(panLang.Const(n2w 0))(loc "i"))(If(Cmp Lower(loc "o")(panLang.Load One Yc6k)) (discard "ssz_fail"[panLang.Const(n2w 11)])panLang.Skip)panLang.Skip,en)=(None,y))in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;rewrite Positive in Guard.
pose proof(Ybyy en y _(n2w 11)C Guard)as Good.
assert(Cur:Ya en(strlit "o")cur)by apply YaT.
change(match eval en(loc "o"),eval en(panLang.Load One Yc6k)with|Some(Val(Word x)),Some(Val(Word z))=>Some(ValWord(if(x<+z)%w then(n2w 1:word 64)else n2w 0))|_,_=>None end=Some(ValWord(n2w 0)))in Good.
change(eval en(loc "o")=Some(ValWord cur))in Cur;rewrite Cur in Good.
destruct(eval en(panLang.Load One Yc6k))as[[[prev]| | ]|]eqn:P;try discriminate Good.
cbn[ValWord]in Good.
rewrite word_lo_w2n in Good;destruct(N.ltb_spec(w2n cur)(w2n prev));[discriminate Good|].
assert(Addr:eval en Yc6k=Some(ValWord(YgU offs(n2w j)8))).
{ unfold Yc6k;cbn[eval extra.OPT_MMAP];fold(eval en(indexed_address(strlit "offs")(strlit "i")8)).
rewrite(YuZ _ _ _ _ _ _ Base Id);change(Some(ValWord(YgU offs(n2w(j+1))8-n2w 8)%w)=Some(ValWord(YgU offs(n2w j)8)));unfold YgU;rewrite<-word_add_n2w;do 2 f_equal;stack_removeProof.wring. }
exists prev,cur;split;[exact(YmF en _ _ _ Addr P)|split;[exact(YmF s _ _ _(YuZ _ _ _ _ _ _ O I)Read)|lia]].
Qed.
End QaIP.
Module QaIQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QaO Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qa1 Qhz QtJ Qoa Qbe QaA Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QhC QaP QhR QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qbc Qa6m.
Import QhC Qdx Q1Z Q09 Q4e Qa1 QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC QaIE QaHm Qdx QaIG QaIH QaIJ QaII QaIK QaIN QZJ Qa00 QaGS QaGT QaGU.
Import QaIP Qi4 QaA.
Definition Yc6m {F}(s:state 64 F)offs k:=exists prev cur,memory s(YgU offs(n2w k)8)=panSem.Word prev/\memory s(YgU offs(n2w(k+1))8)=panSem.Word cur/\w2n prev<=w2n cur.
Theorem Yc6n {F} offs fixed len n k:forall j(s t:state 64 F),code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=k+1<n ->n<1073741824 ->evaluate(Ybz0,s)=(None,t) ->Yc6m s offs k.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t C O Fix L N I Bounds Small Run.
unfold Ybz0 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybz6 s j n I N ltac:(lia)Small),(proj2(N.ltb_lt j n)ltac:(lia))in Run.
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y8x,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(Ytb Y8x eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j(k+1))as[->|Later];[exact(Yc6l(dec_clock s)u offs k C O I ltac:(lia)Row)|].
assert(Stay:forall key,QaO.framed key Y8x=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Q;exact(QaO.Ybf _ _ Q _ _ _ Row Logic.I)).
assert(Id:Ya u(strlit "i")(n2w(j+1)))by(pose proof(Yhx(strlit "i")Y8x 1 eq_refl(dec_clock s)_ I)as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)).
assert(Transfer:forall key w,QaO.framed key Y8x=true ->Ya s key w ->Ya u key w)by(intros key w Frame;unfold Ya;rewrite(Stay key Frame);auto).
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Cu(Transfer(strlit "offs")_ eq_refl O) (Transfer(strlit "fixed")_ eq_refl Fix) (Transfer(strlit "len")_ eq_refl L) (Transfer(strlit "n")_ eq_refl N)Id ltac:(lia)Small Run)as(prev&cur&Prev&Cur&Order).
pose proof(YdD _(Yb3 3)Y8x eq_refl(dec_clock s)u _ C Row)as D;exists prev,cur;rewrite<-(f_equal fst D:memory u=memory s);auto.
Qed.
Theorem Yc6o {F}(s t:state 64 F)offs fixed len n k ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->k+1<n ->n<1073741824 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->Yc6m s offs k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
change(evaluate(Seq Ya2b(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Ybz0 Ya2c)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(Ya2b,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Init&Run&_).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@YaMh F(fun _=>False)Ybz0)by(apply YaMi;intros a b w R;exact(Ytb Y8x eq_refl _ _ _ R)).
destruct(YdA _ _ _ _ _ No Run)as(u&Loop&Tail).
injection Init as<-.
assert(Pass:forall key w,key<>strlit "i" ->Ya s key w ->Ya(set_var(strlit "i")(ValWord(n2w 0))s)key w)by(intros key w Ne H;apply Yat;congruence).
exact(Yc6n offs fixed len n k 0 en u C(Pass(strlit "offs")offs ltac:(discriminate)O) (Pass(strlit "fixed")fixed ltac:(discriminate)Fix) (Pass(strlit "len")len ltac:(discriminate)L) (Pass(strlit "n") (n2w n)ltac:(discriminate)N)ltac:(apply YaT)ltac:(lia)Small Loop).
Qed.
End QaIQ.
Module QaIR.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM Qde QaX Qa3 Qa6 Qam Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QaN QaI Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO Qmc QaI.
Definition request_keys:list(string*string):=[("o0","n0");("o1","n1");("o2","n2");("o3","n3");("o4","n4")].
Fixpoint emit_request_rows off(keys:list(string*string)):prog 64:=match keys with|[]=>panLang.Return(loc "rq") |(o,n)::xs=>Seq(panLang.Store(increment(strlit "rq")(n2w off))(Y7c "p" o)) (Seq(panLang.Store(increment(strlit "rq")(n2w(off+8)))(loc n))(emit_request_rows(off+16)xs))end.
Definition Yc6p:=match find_binding(strlit "n4")(Yh guestFn_decode_requests)with|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example installed_request_rows:Yc6p=emit_request_rows 0 request_keys.
Proof. reflexivity. Qed.
Fixpoint request_rows_layout(mem:word 64->word_lab 64)rq base off(keys:list(string*string)) (v:string->word 64):Prop:=match keys with[]=>True|(o,n)::xs=>mem(rq+n2w off)%w=panSem.Word(base+v o)%w/\ mem(rq+n2w(off+8))%w=panSem.Word(v n) /\request_rows_layout mem rq base(off+16)xs v end.
Lemma Yc6q {F} keys:forall off(s t:state 64 F)rq base v ret,Ya s(strlit "rq")rq ->Ya s(strlit "p")base -> (forall o n,In(o,n)keys ->Ya s(strlit o)(v o) /\Ya s(strlit n)(v n)) ->w2n rq+off+16*N.of_nat(List.length keys)<dimword 64 ->evaluate(emit_request_rows off keys,s)=(Some(panSem.Return ret),t) ->ret=ValWord rq/\request_rows_layout(memory t)rq base off keys v/\ forall a,w2n a<w2n rq+off ->memory t a=memory s a.
Proof.
induction keys as[|[o n]rest IH];intros off s t rq base v ret R P Values Fit Run.
- rewrite evaluate_eqn in Run;cbn[emit_request_rows loc evaluate_body eval]in Run;rewrite R in Run;destruct(_<=?_)in Run;[injection Run as<- <-;repeat split;auto|discriminate].
- destruct(YcV _ _ _ _ _ _ Run)as(u&Ptr&Tail);destruct(YcV _ _ _ _ _ _ Tail)as(z&Count&Rest).
destruct(Values o n(or_introl eq_refl))as(O&Nw).
pose proof(proj1(Ybm _ _ _ _ Ptr))as L1;pose proof(proj1(Ybm _ _ _ _ Count))as L2.
assert(Ru:Ya u(strlit "rq")rq)by(unfold Ya;rewrite L1;exact R).
assert(Nu:Ya u(strlit n)(v n))by(unfold Ya;rewrite L1;exact Nw).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _ _ R) (Y29 s "p" o base(v o)P O)Ptr)as(_&A&Other1).
destruct(YbQ u z _(loc n)_(v n) (Ybg _ _ _ _ Ru)Nu Count)as(_&B&Other2).
cbn[List.length]in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+16)z t rq base v ret ltac:(unfold Ya;rewrite L2,L1;exact R)ltac:(unfold Ya;rewrite L2,L1;exact P)ltac:(intros x y InTail;unfold Ya;rewrite L2,L1;apply Values;right;exact InTail)ltac:(lia)Rest)as(Ret&Layout&Prior).
assert(X:w2n(rq+n2w off)%w=w2n rq+off)by(apply Yo;lia).
assert(Y:w2n(rq+n2w(off+8))%w=w2n rq+(off+8))by(apply Yo;lia).
assert(D:(rq+n2w off)%w<>(rq+n2w(off+8))%w)by(intro Eq;apply(f_equal w2n)in Eq;lia).
split;[exact Ret|];split.
+cbn[request_rows_layout];rewrite !Prior by lia;rewrite Other2 by exact D;auto.
+intros a Lt;rewrite Prior by lia;rewrite Other2,Other1 by(intro Eq;apply(f_equal w2n)in Eq;lia);reflexivity.
Qed.
End QaIR.
Module QaIS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM Qde QaX Qa3 Qax Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR.
Record count_binding:={lower_key:string;upper_key:string;count_key:string;record_width:N}.
Definition Yc6r:=[Build_count_binding "o0" "o1" "n0" 192;Build_count_binding "o1" "o2" "n1" 76;Build_count_binding "o2" "o3" "n2" 116;Build_count_binding "o3" "o4" "n3" 184;Build_count_binding "o4" "len" "n4" 68].
Definition Yc6s op:exp 64:=Op Sub[loc(upper_key op);loc(lower_key op)].
Definition Yc6t op tail:=DecCall(strlit(count_key op))One(strlit "ssz_fixed_list_count") [Yc6s op;panLang.Const(n2w(record_width op));panLang.Const(n2w 9223372036854775807)]tail.
Fixpoint bind_counts ops tail:=match ops with[]=>tail|op::xs=>Yc6t op(bind_counts xs tail)end.
Definition Yc6u:=match find_binding(strlit "n0")(Yh guestFn_decode_requests)with Some p=>p|None=>panLang.Skip end.
Example installed_request_counts:Yc6u=bind_counts Yc6r Yc6p.
Proof. reflexivity. Qed.
Definition Yc6v {F}(s:state 64 F)ready(v:string->word 64):=forall key,In key ready ->Ya s(strlit key)(v key).
Definition count_value(v:string->word 64)op:word 64:=n2w(w2n(v(upper_key op)-v(lower_key op))%w/record_width op).
Fixpoint count_checks ready(v:string->word 64)ops:Prop:=match ops with[]=>True|op::xs=>In(lower_key op)ready/\In(upper_key op)ready/\0<record_width op<=192/\v(count_key op)=count_value v op/\ count_checks(count_key op::ready)v xs end.
Fixpoint bound_keys ready ops:=match ops with[]=>ready|op::xs=>bound_keys(count_key op::ready)xs end.
Theorem Yc6w {F} ops:forall ready v tail(s t:state 64 F)ret,code s=Yi ->Yc6v s ready v ->count_checks ready v ops ->evaluate(bind_counts ops tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),code b=Yi/\Yc6v b(bound_keys ready ops)v/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction ops as[|op xs IH];intros ready v tail s t ret C Locals Tests E.
- exists s,t;auto.
- destruct Tests as(Lo&Hi&Width&Ans&Next).
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(V:eval s(Yc6s op)=Some(ValWord(v(upper_key op)-v(lower_key op))%w)).
{ cbn[Yc6s loc eval extra.OPT_MMAP];rewrite(Locals _ Hi),(Locals _ Lo);reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yc6j en z _(record_width op)val C eq_refl eq_refl Width Call)as A end.
change(val=ValWord(count_value v op))in A;rewrite<-Ans in A;subst val.
lazymatch type of Run with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(L:Yc6v b(count_key op::ready)v).
{ intros key[<-|K];[apply YaT|];destruct(decide(key=count_key op))as[->|Ne];[apply YaT|].
apply Yat;[intro Eq;injection Eq;congruence|exact(Locals _ K)]. }
exact(IH _ _ _ b last ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)L Next Run).
Qed.
End QaIS.
Module QaIT.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS.
Definition Yc6x:list string:=["rq";"p";"len";"o0";"o1";"o2";"o3";"o4"].
Definition Yc6y(v:string->word 64)k:=match List.find(fun op=>bool_decide(k=count_key op))Yc6r with|Some op=>count_value v op|None=>v k end.
Lemma Yc6z v:count_checks Yc6x(Yc6y v)Yc6r.
Proof. cbn[count_checks Yc6r];repeat split;try reflexivity;try(cbn[Yc6x lower_key upper_key count_key List.In];tauto);try(cbn[record_width];lia). Qed.
Lemma Yc70 v k:In k Yc6x ->Yc6y v k=v k.
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];reflexivity. Qed.
Theorem Yc71 {F}(s t:state 64 F)v ret:code s=Yi ->Yc6v s Yc6x v ->w2n(v "rq")+80<dimword 64 ->evaluate(Yc6u,s)=(Some(panSem.Return ret),t) ->ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(Yc6y v).
Proof.
intros C L Room E;rewrite installed_request_counts in E.
destruct(Yc6w Yc6r Yc6x(Yc6y v)Yc6p s t ret C ltac:(intros key K;rewrite(Yc70 v key K);exact(L key K)) (Yc6z v)E)as(b&fin&_&Loc&Stores&Mem);rewrite installed_request_rows in Stores.
assert(R:Ya b(strlit "rq")(v "rq"))by(apply(Loc "rq");cbn;tauto).
assert(P:Ya b(strlit "p")(v "p"))by(apply(Loc "p");cbn;tauto).
assert(Fields:forall o n,In(o,n)request_keys ->Ya b(strlit o)(Yc6y v o) /\Ya b(strlit n)(Yc6y v n)).
{ intros o n Member;destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-;split;apply Loc;cbn;tauto. }
destruct(Yc6q request_keys 0 b fin(v "rq") (v "p") (Yc6y v)ret R P Fields ltac:(change(w2n(v "rq")+0+80<dimword 64);lia)Stores)as(Answer&Table&_);rewrite<-Mem;exact(conj Answer Table).
Qed.
Lemma Yc72 mem rq base off keys v:request_rows_layout mem rq base off keys v ->forall k o n,List.nth_error keys k=Some(o,n) ->mem(rq+n2w(off+16*N.of_nat k+8))%w=panSem.Word(v n).
Proof.
revert off;induction keys as[|[o0 n0]tail IH];intros off Table[|k]o n At;try discriminate At.
- injection At as<- <-;replace(off+16*N.of_nat O+8)with(off+8)by(change(N.of_nat O)with 0;lia);exact(proj1(proj2 Table)).
- rewrite Nat2N.inj_succ;replace(off+16*N.succ(N.of_nat k)+8)with(off+16+16*N.of_nat k+8)by lia;exact(IH _(proj2(proj2 Table))_ _ _ At).
Qed.
End QaIT.
Module QaIU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX QZ Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qa1 Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ.
Import asm.
Import QwZ Qdb.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e Qa1 QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaGf QaIO QaIR QaIS QaIT.
Definition Yc73:list(string*N):=[("o0",0);("o1",8);("o2",16);("o3",24);("o4",32)].
Definition scratch_field off:exp 64:=if off=?0 then Var Global(strlit "ssz_offs")else Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Fixpoint bind_request_offsets rows tail:prog 64:=match rows with[]=>tail|(k,off)::xs=>Dec(strlit k)One(panLang.Load One(scratch_field off))(bind_request_offsets xs tail)end.
Example installed_offset_bindings:Ybzb=bind_request_offsets Yc73 Yc6u.
Proof. reflexivity. Qed.
Lemma Yc74 {F}(s:state 64 F)scratch off:FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->eval s(scratch_field off)=Some(ValWord(scratch+n2w off)%w).
Proof. intro G;unfold scratch_field;destruct(N.eqb_spec off 0)as[->|Ne].
- rewrite(proj1 WORD_ADD_0);exact G.
- cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Fixpoint offset_keys ready(rows:list(string*N)):=match rows with[]=>ready|(k,_)::xs=>offset_keys(k::ready)xs end.
Lemma Yc75 {F} rows:forall ready v tail(s t:state 64 F)scratch ret,code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yc6v s ready v -> (forall k off,In(k,off)rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->evaluate(bind_request_offsets rows tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),code b=Yi/\Yc6v b(offset_keys ready rows)v/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction rows as[|[k off]xs IH];intros ready v tail s t scratch ret C G L Cells E.
- exists s,t;auto.
- destruct(returned_decl _ _ _ _ _ _ _ E)as(val&z&Read&Tail& ->).
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(YmF _ _ _ _(Yc74 s scratch off G)Read)as Cell.
rewrite(Cells k off(or_introl eq_refl))in Cell;injection Cell as<-.
set(b:=set_var(strlit k)(ValWord(v k))s).
assert(Lb:Yc6v b(k::ready)v).
{ intros key[<-|K];[apply YaT|];destruct(decide(key=k))as[->|Ne];[apply YaT|apply Yat;[intro Eq;injection Eq;congruence|exact(L _ K)]]. }
exact(IH(k::ready)v tail b z scratch ret C G Lb(fun name d InTail=>Cells name d(or_intror InTail))Tail).
Qed.
Theorem Yc76 {F}(s t:state 64 F)scratch v ret:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yc6v s["rq";"p";"len"]v -> (forall k off,In(k,off)Yc73 ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->w2n(v "rq")+80<dimword 64 ->evaluate(Ybzb,s)=(Some(panSem.Return ret),t) ->ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(Yc6y v).
Proof.
intros C G L Cells Room E;rewrite installed_offset_bindings in E.
destruct(Yc75 Yc73["rq";"p";"len"]v Yc6u s t scratch ret C G L Cells E)as(b&fin&Cb&Vars&Body&End).
rewrite<-End;refine(Yc71 b fin v ret Cb _ Room Body).
intros k M;apply Vars;cbn[offset_keys Yc73 Yc6x List.In]in*;tauto.
Qed.
End QaIU.
Module QaIV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QhC QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import QhC Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ Qa00 QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO.
Definition Yc77:list N:=[192;76;116;184;68].
Definition Yc78 {F}(s:state 64 F)offs(len:word 64)k lo hi:=memory s(YgU offs(n2w k)8)=panSem.Word lo/\ (if k=?4 then hi=len else memory s(YgU offs(n2w(k+1))8)=panSem.Word hi).
Theorem Yc79 {F}(s t:state 64 F)offs len ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")(n2w 20) ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->forall k,k<5 ->exists lo hi,Yc78 s offs len k lo hi/\w2n lo<=w2n hi<=w2n len/\ w2n(hi-lo)%w=w2n hi-w2n lo.
Proof.
intros C O X L N E k K.
destruct(Ybz9 s t offs(n2w 20)len 5 k ret C O X L N K ltac:(lia)E)as(lo&Read&Lo).
destruct(N.eqb_spec k 4)as[->|NE].
- exists lo,len;split;[exact(conj Read eq_refl)|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
- destruct(Yc6o s t offs(n2w 20)len 5 k ret C O X L N ltac:(lia)ltac:(lia)E)as(prev&hi&P&H&Ordered).
rewrite Read in P;injection P as<-.
destruct(Ybz9 s t offs(n2w 20)len 5(k+1)ret C O X L N ltac:(lia)ltac:(lia)E)as(last&R&Range);rewrite H in R;injection R as<-.
exists lo,hi;split;[unfold Yc78;rewrite(proj2(N.eqb_neq k 4)NE);auto|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
Qed.
End QaIV.
Module QaIW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QhC QaP QaZ QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import QhC Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ Qa00 QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk.
Definition Yc7A(mem:word 64->word_lab 64)(scratch:word 64)k:=match mem(YgU scratch(n2w k)8)with panSem.Word w=>w end.
Definition Yc7B mem scratch(rq base len:word 64)(key:string):word 64:=if bool_decide(key="rq")then rq else if bool_decide(key="p")then base else if bool_decide(key="len")then len else if bool_decide(key="o0")then Yc7A mem scratch 0 else if bool_decide(key="o1")then Yc7A mem scratch 1 else if bool_decide(key="o2")then Yc7A mem scratch 2 else if bool_decide(key="o3")then Yc7A mem scratch 3 else Yc7A mem scratch 4.
Definition Yc7C(mem:word 64->word_lab 64)scratch(len:word 64):=forall k,k<5 ->let lo:=Yc7A mem scratch k in let hi:=if k=?4 then len else Yc7A mem scratch(k+1)in mem(YgU scratch(n2w k)8)=panSem.Word lo/\w2n lo<=w2n hi<=w2n len.
Lemma Yc7D {F}(s t:state 64 F)scratch len ret:code s=Yi ->Ya s(strlit "offs")scratch ->Ya s(strlit "fixed")(n2w 20) ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->Yc7C(memory s)scratch len.
Proof.
intros C O X L N E k K;destruct(Yc79 s t scratch len ret C O X L N E k K)as(lo&hi& (Read&Last) &Range&_).
unfold Yc7A;rewrite Read;destruct(k=?4);[rewrite Last in Range|rewrite Last];auto.
Qed.
Lemma Yc7E mem scratch rq base len:Yc7C mem scratch len ->forall k off,In(k,off)Yc73 ->mem(scratch+n2w off)%w=panSem.Word(Yc7B mem scratch rq base len k).
Proof. intros Valid key off H;destruct H as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as<- <-.
- exact(proj1(Valid 0 ltac:(lia))).
- exact(proj1(Valid 1 ltac:(lia))).
- exact(proj1(Valid 2 ltac:(lia))).
- exact(proj1(Valid 3 ltac:(lia))).
- exact(proj1(Valid 4 ltac:(lia))).
Qed.
Definition Yc7F(mem:word 64->word_lab 64)(rq:word 64):=forall k width,List.nth_error Yc77 k=Some width ->exists n,mem(rq+n2w(16*N.of_nat k+8))%w=panSem.Word(n2w n) /\n<=2^32/width.
Lemma Yc7G(lo hi len:word 64)width:w2n lo<=w2n hi<=w2n len ->w2n len<=2^32 ->w2n(hi-lo)%w/width<=2^32/width.
Proof. intros B C;rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.Div0.div_le_mono;lia. Qed.
Lemma Yc7H mem scratch rq base len final:Yc7C mem scratch len ->w2n len<=2^32 ->request_rows_layout final rq base 0 request_keys(Yc6y(Yc7B mem scratch rq base len)) ->Yc7F final rq.
Proof.
intros Valid Cap Table[|[|[|[|[|k]]]]]width W;try(destruct k;discriminate W);injection W as<-.
- pose proof(Yc72 final rq base 0 request_keys _ Table 0%nat "o0" "n0" eq_refl)as Cell.
exists(w2n(Yc7A mem scratch 1-Yc7A mem scratch 0)%w/192);split;[exact Cell|exact(Yc7G _ _ len 192(proj2(Valid 0 ltac:(lia)))Cap)].
- pose proof(Yc72 final rq base 0 request_keys _ Table 1%nat "o1" "n1" eq_refl)as Cell.
exists(w2n(Yc7A mem scratch 2-Yc7A mem scratch 1)%w/76);split;[exact Cell|exact(Yc7G _ _ len 76(proj2(Valid 1 ltac:(lia)))Cap)].
- pose proof(Yc72 final rq base 0 request_keys _ Table 2%nat "o2" "n2" eq_refl)as Cell.
exists(w2n(Yc7A mem scratch 3-Yc7A mem scratch 2)%w/116);split;[exact Cell|exact(Yc7G _ _ len 116(proj2(Valid 2 ltac:(lia)))Cap)].
- pose proof(Yc72 final rq base 0 request_keys _ Table 3%nat "o3" "n3" eq_refl)as Cell.
exists(w2n(Yc7A mem scratch 4-Yc7A mem scratch 3)%w/184);split;[exact Cell|exact(Yc7G _ _ len 184(proj2(Valid 3 ltac:(lia)))Cap)].
- pose proof(Yc72 final rq base 0 request_keys _ Table 4%nat "o4" "n4" eq_refl)as Cell.
exists(w2n(len-Yc7A mem scratch 4)%w/68);split;[exact Cell|exact(Yc7G _ _ len 68(proj2(Valid 4 ltac:(lia)))Cap)].
Qed.
End QaIW.
Module QaIX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ Qa00 QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg.
Lemma Yc7I {F}(s t:state 64 F)scratch len:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "len")len ->evaluate(Ybzu,s)=(None,t) ->Yc7C(memory s)scratch len.
Proof.
intros C G Len E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Len,G in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>exact(Yc7D en z scratch len rv C eq_refl eq_refl eq_refl eq_refl Body)end.
Qed.
Lemma Yc7J {F}(s t:state 64 F)scratch hp base len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->Yc7C(memory s)scratch len ->evaluate(Ybzv,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp/\Yc7F(memory t)hp.
Proof.
intros M Hp Fit Sc P Len Cap Valid E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Alloc&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdX en z(n2w 80)val(proj1 M)eq_refl Alloc)as(ptr&Ptr&Room&Limit& -> &Mem&G)end.
change(Yn s ptr)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-;specialize(Room Fit);change(w2n hp+80<=w2n(Yab hp(n2w 80)))in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in*end.
set(v:=Yc7B(memory s)scratch hp base len).
assert(B:memory b=memory s)by exact Mem.
assert(Sb:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch))by(unfold b;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;exact Sc).
assert(Vars:Yc6v b["rq";"p";"len"]v).
{ intros k[<-|[<-|[<-|[]]]];unfold b;[apply YaT|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact Len]]. }
destruct(Yc76 b last scratch v ret(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))Sb Vars ltac:(rewrite B;apply Yc7E;exact Valid)ltac:(change(w2n hp+80<dimword 64);pose proof(w2n_lt(Yab hp(n2w 80)));lia)Tail)as(Answer&Layout).
split;[exact Answer|exact(Yc7H(memory s)scratch hp base len(memory last)Valid Cap Layout)].
Qed.
End QaIX.
Module QaIY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK.
Lemma Yc7K {F}(s t:state 64 F)kind src count stride dest hp scratch out n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_request_list"[kind;src;count;stride;dest],s)=(None,t) ->Yc6W s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s kind),(eval s src),(eval s stride);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_request_list")=Some([(strlit "kind",One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(Yc6b,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc6f en z hp scratch out n rv M H Fit _ _ Cap Sc Safe Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaIY.
Module QaIZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd.
Import alignment.
Import QaHh QaHi QaHj QaFB QaHm.
Definition Yc7L:=Cmp Less(loc "i")(loc "n").
Definition Yc7M:=panLang.Shift ast.Lsr(loc "i")(panLang.Const(n2w 3)).
Definition Yc7N:=Op Add[loc "act";Yc7M].
Definition Yc7O:=Op Or[LoadByte Yc7N;panLang.Shift ast.Lsl(panLang.Const(n2w 1))(Op And[loc "i";panLang.Const(n2w 7)])].
Definition set_active:=StoreByte Yc7N Yc7O.
Definition Yc7P:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition Yc7Q:=While Yc7L(Seq set_active Yc7P).
Lemma Yc7R {F}(s:state 64 F)base i:Ya s(strlit "act")base ->Ya s(strlit "i")(n2w i) ->i<dimword 64 ->eval s Yc7N=Some(ValWord(base+n2w(i/8))%w).
Proof.
intros A I Fit;assert(V:eval s Yc7M=Some(ValWord(n2w(i/8)))).
{ cbn[Yc7M eval loc];rewrite I;change(Some(ValWord(word_lsr(n2w i:word 64)3))=Some(ValWord(n2w(i/8)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
cbn[Yc7N eval extra.OPT_MMAP loc];rewrite A,V;change(Some(ValWord(base+(n2w(i/8)+n2w 0))%w)=Some(ValWord(base+n2w(i/8))%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem Yc7S {F}(s t:state 64 F)base n:Ya s(strlit "act")base ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w n) ->n<=256 ->w2n base+32<=dimword 64 ->evaluate(Yc7Q,s)=(None,t) ->YdV s t(w2n base)32.
Proof.
intros A I Nw Cap Fit E a Sep;set(P:=fun x:state 64 F=>Ya x(strlit "act")base/\Ya x(strlit "n")(n2w n) /\ memory x a=memory s a/\exists i,i<=n/\Ya x(strlit "i")(n2w i)).
assert(S:P s)by(unfold P;split;[exact A|];split;[exact Nw|];split;[reflexivity|exists 0;split;[lia|exact I]]).
assert(T:P t).
{ refine(Yc4B P Yc7L(Seq set_active Yc7P)eq_refl _ s t S E).
intros x u w(Ax&Nx&Old&i&Small&Ix)G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Bn:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
pose proof(YbsA x _ _ _ _ _ Ix Nx ltac:(rewrite Bi;change(INT_MIN 64)with 9223372036854775808;lia)ltac:(rewrite Bn;change(INT_MIN 64)with 9223372036854775808;lia)G Nz)as Less;rewrite Bi,Bn in Less.
destruct(Ya2 _ _ _ _ Step)as(z&Store&Inc).
destruct(YF5 Yc7N Yc7O(dec_clock x)z(base+n2w(i/8))%w(w2n base)32(Yc7R(dec_clock x)base i Ax Ix ltac:(change(dimword 64)with 18446744073709551616;lia))ltac:(rewrite Yo by lia;lia)Store)as(L&_&W).
assert(Iz:Ya z(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact Ix).
rewrite evaluate_eqn in Inc;cbn[Yc7P evaluate_body]in Inc;rewrite(Ybg z _ _(n2w 1)Iz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Ax|].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Nx|].
split;[exact(eq_trans(W a Sep)Old)|exists(i+1);split;[lia|unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2 T))).
Qed.
End QaIZ.
Module QaIa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad QpZ Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD Qa1 Qhz QtJ QH4 Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaP QaY QaZ Qaa QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 QdO Q4e Qa1 QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd.
Import alignment.
Import QaHh QaHi.
Import QaHq QaHr QaHp.
Import QaHj QaHm QaI1 QaIZ QaI4 QaII QaI3 QaHs QaI7.
Definition Yc7T:=discard "sha256_pair"[loc "tmp";loc "act";loc "out"].
Definition Yc7U:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yc7Q(Seq Yc7T release_return)).
Definition Yc7V:=Dec(strlit "act")One(increment(strlit "tmp")(n2w 32)) (Seq(YGF(loc "act")(panLang.Const(n2w 32)))Yc7U).
Lemma Yc7W {F}(s t:state 64 F)tmp out n ret:code s=Yi ->Ya s(strlit "tmp")tmp ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=256 ->w2n tmp+64<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc7V,s)=(Some(panSem.Return ret),t) ->Yc4z s t tmp out.
Proof.
intros C Tmp O Nw Cap Fit Room E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Val&Body& ->);rewrite(Ybg s _ _(n2w 32)Tmp)in Val;injection Val as<-.
set(act:=(tmp+n2w 32)%w)in*;assert(Off:w2n act=w2n tmp+32)by(unfold act;apply Yo;lia).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Ab:Ya b(strlit "act")act)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(YGF(loc "act")(panLang.Const(n2w 32)))_ _ _ _ eq_refl Body)as(u&Clear&Next).
destruct(YQv b u(loc "act")(panLang.Const(n2w 32))act 32 C Ab eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(Lu&_&W0).
destruct(returned_decl _ _ _ _ _ _ _ Next)as(i&last& [= <-] &Runs& ->).
destruct(YdA Yc7Q _ _ _ _(fun x z v X=>YfF Yc7Q eq_refl x z _ X)Runs)as(z&Loop&Rest).
lazymatch type of Loop with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Ae:Ya entry(strlit "act")act)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Ab).
assert(Ne:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Oe:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Ie:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc7S entry z act n Ae Ie Ne Cap ltac:(lia)Loop)as W1.
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite(Yag2(strlit "out")Yc7Q eq_refl _ _ _ Loop Logic.I);exact Oe).
destruct(YaE Yc7T _ _ _ _ eq_refl Rest)as(y&Hash&End).
destruct(YaE Yc5P _ _ _ _ eq_refl End)as(v&Rel&R).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C))as Cz.
pose proof(Yc40 z y(loc "tmp")(loc "act")(loc "out")out Cz Oz Room Hash)as W2.
intros a Old D;assert(S:w2n a+8<=w2n act)by lia.
change(memory last a=memory s a);rewrite(Yp5 _ _ _ R);change(memory v a=memory s a).
rewrite(Yc5R y v(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)Rel),(W2 a D),(W1 a(or_introl S));exact(W0 a(or_introl S)).
Qed.
Definition Yc7X:=discard "merkleize_progressive"[loc "ch";loc "n";loc "tmp"].
Definition Yc7Y:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 64)](Seq Yc7X Yc7V).
Theorem Yc7Z {F}(s t:state 64 F)hp out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=256 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_htr_pcontainer,s)=(Some(panSem.Return ret),t) ->Yc4z s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(Yc5Y s t Yc7Y hp ret M H E)as(b&fin&Mb&Lb&Db&B&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yc5X b fin(strlit "tmp")(panLang.Const(n2w 64))_ 64 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl B)as(c&last&Mc&Lc&Mem&Hc&TempRoom&Limit&Body&End2).
assert(Tc:Ya c(strlit "tmp")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
destruct(YaE Yc7X _ _ _ _ eq_refl Body)as(u&Chunks&Tail).
pose proof(w2n_lt(Yab hp(n2w 64)))as Size.
pose proof(Yc6T c u(loc "ch")(loc "n")(loc "tmp")_ hp n Mc Hc Limit Tc Nc ltac:(change(2^32)with 4294967296;lia)ltac:(lia)Chunks)as W.
pose proof(proj1(YyI _ _ _ _ Chunks))as L.
assert(Tu:Ya u(strlit "tmp")hp)by(unfold Ya;rewrite L;exact Tc).
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite L;exact Oc).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite L;exact Nc).
pose proof(Yc7W u last hp out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Chunks)(proj1 Mc))Tu Ou Nu Cap ltac:(lia)Room Tail)as Fm.
intros a Old D;rewrite End,End2,(Fm a Old D),(W a ltac:(lia) (or_introl Old)),Mem,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End QaIa.
Module QaIb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QaZ Qaa QU.
Import asm.
Import QwZ Qdb.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa.
Definition Yc7a off:=panLang.Load One(increment(strlit "rq")(n2w off)).
Definition Yc7b k:exp 64:=if k=?0 then loc "ch" else increment(strlit "ch")(n2w(32*k)).
Definition Yc7c k width:=discard "htr_request_list"[panLang.Const(n2w k);Yc7a(16*k);Yc7a(16*k+8);panLang.Const(n2w width);Yc7b k].
Fixpoint request_hash_rows k widths tail:=match widths with[]=>tail|w::ws=>Seq(Yc7c k w)(request_hash_rows(k+1)ws tail)end.
Definition Yc7d:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 5);loc "out"].
Definition Yc7e:=Yh guestFn_htr_requests.
Example request_hash_shape:Yc7e=Yc5y(strlit "ch")(Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)]) (request_hash_rows 0 Yc77(Seq Yc7d release_return)).
Proof. reflexivity. Qed.
Lemma Yc7f k w:List.nth_error Yc77 k=Some w ->N.of_nat k<5/\0<w.
Proof. intros S;destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate S);injection S as<-;vm_compute;auto. Qed.
Lemma Yc7g {F}(s:state 64 F)k ch:Ya s(strlit "ch")ch ->eval s(Yc7b k)=Some(ValWord(ch+n2w(32*k))%w).
Proof. intro H;unfold Yc7b;destruct(N.eqb_spec k 0)as[->|NZ];[change(32*0)with 0;rewrite(proj1 WORD_ADD_0);exact H|apply Ybg;exact H]. Qed.
Lemma Yc7h {F}(s t:state 64 F)k width hp rq ch scratch:List.nth_error Yc77 k=Some width ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->Ya s(strlit "ch")ch ->Ya s(strlit "rq")rq ->w2n rq+80<=w2n ch ->w2n rq+80<=w2n hp ->w2n ch+160<=dimword 64 ->Yc7F(memory s)rq ->evaluate(Yc7c(N.of_nat k)width,s)=(None,t) ->Yc7F(memory t)rq/\Yc6W s t hp scratch(ch+n2w(32*N.of_nat k))%w.
Proof.
intros Width M H Hi Sc Low Ch R Slots Heap Fit Table Run.
destruct(Yc7f k width Width)as(K&Pos);destruct(Table k width Width)as(n&Cell&Bound).
set(j:=N.of_nat k)in*;set(addr:=increment(strlit "rq")(n2w(16*j+8))).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&_).
cbn[extra.OPT_MMAP]in Args;change(Yc7a(16*j+8))with(panLang.Load One addr)in Args.
destruct(eval s(panLang.Const(n2w j))), (eval s(Yc7a(16*j))), (eval s(panLang.Load One addr))as[val|]eqn:Read;try discriminate Args.
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _(n2w(16*j+8))R)Read)as Actual.
rewrite Cell in Actual;injection Actual as<-.
assert(Dest:w2n(ch+n2w(32*j))%w=w2n ch+32*j)by(apply Yo;lia).
assert(Cap:n<=2^32)by(pose proof(N.div_le_upper_bound(2^32)width(2^32)ltac:(lia)ltac:(nia));lia).
pose proof(Yc7K s t _ _ _ _ _ hp scratch(ch+n2w(32*j))%w n M H Hi Sc(Yc7g s j ch Ch)Read Cap ltac:(pose proof(w2n_lt rq);lia)ltac:(lia)Run)as Frame;split;[|exact Frame].
intros idx stride Sel;destruct(Table idx stride Sel)as(m&V&Small);destruct(Yc7f idx stride Sel)as(Ix&_).
assert(A:w2n(rq+n2w(16*N.of_nat idx+8))%w=w2n rq+(16*N.of_nat idx+8))by(apply Yo;lia).
exists m;rewrite(Frame(rq+n2w(16*N.of_nat idx+8))%w ltac:(lia)ltac:(right;lia)ltac:(left;lia));auto.
Qed.
End QaIb.
Module QaIc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS Qdc QaM QdV QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP QaZ Qaa QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QdV QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb.
Definition Yc7i p:=invokes_name(strlit "htr_request_list")p||invokes_name(strlit "htr_pcontainer")p.
Example request_digest_writers:forallb(YaF Yc7i Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc7j {F}(s t:state 64 F)hp out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yc7d,s)=(None,t) ->Yc4z s t hp out.
Proof.
intros M H Fit O Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pcontainer,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc7Z en z hp out 5 rv M H Fit _ _ ltac:(lia)Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc7k {F} root(start:state 64 F)rq ch out scratch a:mapped start ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n ch ->w2n ch+160<=dimword 64 ->w2n out+32<=dimword 64 ->w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) -> (forall p st,reached root start p st ->Yc7i p=true ->YaK(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)) ->forall ws k,(forall i width,List.nth_error ws i=Some width ->List.nth_error Yc77(k+i)%nat=Some width) ->forall s t ret,Ya s(strlit "rq")rq ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->Yc7F(memory s)rq ->reached root start(request_hash_rows(N.of_nat k)ws(Seq Yc7d release_return))s ->evaluate(request_hash_rows(N.of_nat k)ws(Seq Yc7d release_return),s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Scratch Layout Fit Room Old Sep Outside Observe ws;induction ws as[|width ws IH];intros k Sel s t ret R Ch O Table At E.
- destruct(YaE Yc7d _ _ _ _ eq_refl E)as(u&Hash&End);destruct(YaE Yc5P _ _ _ _ eq_refl End)as(z&Release&Done).
assert(Here:reached root start Yc7d s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl)as((hp&H&Low&Hi) &Sc).
pose proof(Yc7j s u hp out(path_mapped _ _ _ _ M Here)H Hi O Room Hash a ltac:(lia)Outside)as W.
rewrite(Yp5 _ _ _ Done);change(memory z a=memory s a);rewrite(Yc5R u z(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YJ _ _(proj1 M)_ _ Here))Release);exact W.
- set(row:=Yc7c(N.of_nat k)width).
destruct(YaE row _ _ _ _ eq_refl E)as(u&Call&Tail).
assert(Here:reached root start row s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl)as((hp&H&Low&Hi) &Sc).
assert(Wid:List.nth_error Yc77 k=Some width)by(pose proof(Sel 0%nat width eq_refl)as W;rewrite Nat.add_0_r in W;exact W).
destruct(Yc7h s u k width hp rq ch scratch Wid(path_mapped _ _ _ _ M Here)H Hi Sc Scratch Ch R Layout ltac:(lia)Fit Table Call)as(Tu&Frame).
pose proof(proj1(YyI _ _ _ _ Call))as L.
replace(N.of_nat k+1)with(N.of_nat(S k))in Tail by lia.
assert(Next:reached root start(request_hash_rows(N.of_nat(S k))ws(Seq Yc7d release_return))u).
{ replace(N.of_nat(S k))with(N.of_nat k+1)by lia;eapply reached_child;[exact At|apply seq_right_run;exact Call]. }
rewrite(IH(S k)ltac:(intros i w W;replace(S k+i)%nat with(k+S i)%nat by lia;apply Sel;exact W)u t ret ltac:(unfold Ya;rewrite L;exact R)ltac:(unfold Ya;rewrite L;exact Ch)ltac:(unfold Ya;rewrite L;exact O)Tu Next Tail).
apply(Frame a ltac:(lia)Sep);left;rewrite Yo;destruct(Yc7f k width Wid);lia.
Qed.
End QaIc.
Module QaId.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qbc Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd.
Import alignment.
Import QaHh QaHi QaHj QaHm QaHq QaHr QaHp QaHs QaIA.
Lemma Yc7l {F}(s t:state 64 F)key size tail hp bytes ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->bytes<dimword 64 -> (forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->evaluate(Yc5y key size tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached(Yc5y key size tail)s tail b/\Ya b key hp/\(forall x w,key<>x ->strlit "mark"<>x ->Ya s x w ->Ya b x w) /\ w2n hp+bytes<=dimword 64/\memory b=memory s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small Size E;set(p:=Yc5y key size tail).
destruct(YrJ _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs&pc&ls&sh&val&z&f1&Args&Look&_&Mark&_&At&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YdD _(Yb3 2)(Yh guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(C:code c=Yi)by(exact(YJ p s(proj1 M)_ _ At)).
destruct(YrJ _ _ _ _ _ p s c f1 ret At Body)as(args&pc2&ls2&sh2&r&y&fin&A&L&_&Call&_&Here&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite(Size c)in A;injection A as<-.
unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en y(n2w bytes)r C eq_refl Call)as(base&Ptr&Room&Limit& -> &Mem&_)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yab hp(n2w bytes)))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaT|];split.
- intros x w Ne1 Ne2 X;unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact X.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaId.
Module QaIe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId.
Theorem Yc7m {F}(s t:state 64 F)hp rq out scratch ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "rq")rq ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->Yc7F(memory s)rq ->evaluate(Yc7e,s)=(Some(panSem.Return ret),t) ->Yc6W s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;rewrite request_hash_shape in E.
destruct(Yc7l s t(strlit "ch") (Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)]) (request_hash_rows 0 Yc77(Seq Yc7d release_return))hp 160 ret M H Hi ltac:(vm_compute;reflexivity)ltac:(intro;reflexivity)E)as(b&fin&At&Ch&Vars&Fit&Mem&Tail&End).
rewrite<-request_hash_shape in At;intros a Old Sep Outside.
assert(Floor:YaK(N.max(w2n a+8)(w2n rq+80))(globals s))by(exists hp;split;[exact H|lia]).
assert(Obs:forall p st,reached Yc7e s p st ->Yc7i p=true ->YaK(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros p st Path Mark;split.
- refine(YnQ Yc7e s _(proj1 M)_ Yc7i request_digest_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Yc7e s q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
- destruct length_path_checks as(_&Keys&_);rewrite(proj2(Yai _ _ Keys Yc7e s p st(proj1 M)eq_refl Path));exact Sc. }
rewrite End,(Yc7k Yc7e s rq hp out scratch a M Scratch Layout Fit Room Old Sep Outside Obs Yc77 0%nat ltac:(intros;assumption)b fin ret(Vars(strlit "rq")rq ltac:(discriminate)ltac:(discriminate)R)Ch(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate)O)ltac:(rewrite Mem;exact Table)At Tail),Mem;reflexivity.
Qed.
End QaIe.
Module QaIf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QaZ Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe.
Lemma Yc7n {F}(s t:state 64 F)src dest hp rq out scratch:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s src=Some(ValWord rq) ->eval s dest=Some(ValWord out) ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->Yc7F(memory s)rq ->evaluate(discard "htr_requests"[src;dest],s)=(None,t) ->Yc6W s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite R,O in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_requests")=Some([(strlit "rq",One);(strlit "out",One)],(Yc7e,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc7m en z hp rq out scratch rv M H Hi _ _ Sc Scratch Layout Room Table Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc7o(m m':word 64->word_lab 64)rq:Yc7F m rq ->(forall off,In off[8;24;40;56;72] ->m'(rq+n2w off)%w=m(rq+n2w off)%w) ->Yc7F m' rq.
Proof.
intros T Cells k width W;destruct(T k width W)as(n&V&Bound);exists n;split;[|exact Bound];rewrite Cells;[exact V|].
destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate W);cbn;tauto.
Qed.
Lemma Yc7p {F}(s t:state 64 F)hp scratch out rq:Yc7F(memory s)rq ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp -> (w2n rq+80<=w2n out \/w2n out+32<=w2n rq) ->Yc6W s t hp scratch out ->Yc7F(memory t)rq.
Proof.
intros Table Low Hi Outside Frame;apply(Yc7o _ _ _ Table);intros off Row.
assert(Span:off+8<=80)by(destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
assert(A:w2n(rq+n2w off)%w=w2n rq+off)by(apply Yo;pose proof(w2n_lt hp);lia).
apply Frame;[lia|right;lia|destruct Outside;[left|right];lia].
Qed.
End QaIf.
Module QaIg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QaZ Qaa QU.
Import asm.
Import QwZ Qdb.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ.
Definition Yc7q off:=panLang.Load One(increment(strlit "si")(n2w off)).
Definition Yc7r off:=increment(strlit "ch")(n2w off).
Definition Yc7s:=discard "htr_plist_chunks"[Yc7q 8;Yc7q 16;Yc7q 16;Yc7r 32].
Definition Yc7t:=discard "memcpy"[Yc7r 64;Yc7q 24;panLang.Const(n2w 32)].
Definition Yc7u:=discard "htr_requests"[Yc7q 32;Yc7r 96].
Definition Yc7v:=Seq Yc7s(Seq Yc7t(Seq Yc7u Yc5Q)).
Definition Yc7w:=discard "htr_payload"[Yc7q 0;loc "ch"].
Definition YUd:=Yh guestFn_htr_new_payload_request.
Example full_request_hash_shape:YUd=Yc5y(strlit "ch")(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]) (Seq Yc7w Yc7v).
Proof. reflexivity. Qed.
Lemma Yc7x {F}(s:state 64 F)si off v w:Ya s(strlit "si")si ->memory s(si+n2w off)%w=panSem.Word w ->eval s(Yc7q off)=Some v ->v=ValWord w.
Proof.
intros Si Mem Read;destruct(Yg4 _ _ _ Read)as(x& ->);pose proof(YmF _ _ _ _(Ybg _ _ _(n2w off)Si)Read)as Cell;rewrite Mem in Cell;injection Cell as<-;reflexivity.
Qed.
Lemma Yc7y {F}(s t:state 64 F)si ch hp scratch n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->w2n ch+128<=dimword 64 ->evaluate(Yc7s,s)=(None,t) ->Yc6W s t hp scratch(ch+n2w 32)%w.
Proof.
intros M H Hi Sc Si Ch Mem Cap Safe Fit Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&A&_).
cbn[extra.OPT_MMAP]in A;destruct(eval s(Yc7q 8)),(eval s(Yc7q 16))as[val|]eqn:Read;try discriminate A.
rewrite(Yc7x s si 16 val _ Si Mem Read)in Read.
exact(Yc6Y s t _ _ _ _ hp scratch _ n M H Hi Sc(Ybg _ _ _(n2w 32)Ch)Read Cap Safe ltac:(rewrite Yo;lia)Run).
Qed.
Lemma Yc7z {F}(s t:state 64 F)si ch hp rq scratch:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 32)%w=panSem.Word rq ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->w2n ch+128<=dimword 64 ->Yc7F(memory s)rq ->evaluate(Yc7u,s)=(None,t) ->Yc6W s t hp scratch(ch+n2w 96)%w.
Proof.
intros M H Hi Sc Si Ch Mem Safe Layout Fit Table Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&A&_).
cbn[extra.OPT_MMAP]in A;destruct(eval s(Yc7q 32))as[val|]eqn:Read;[|discriminate A].
rewrite(Yc7x s si 32 val _ Si Mem Read)in Read.
exact(Yc7n s t _ _ hp rq _ scratch M H Hi Read(Ybg _ _ _(n2w 96)Ch)Sc Safe Layout ltac:(rewrite Yo;lia)Table Run).
Qed.
End QaIg.
Module QaIh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP QaZ QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9.
Definition payload_hash_body:=Yh guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k(p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops(tail:prog 64):prog 64:=match ops with[]=>tail|op::rest=>Seq(Yc5s op)(emit_field_prefix rest tail)end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage/\ forallb(field_fits 608)payload_static_fields=true/\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc80 {F} root(start:state 64 F)ch width:mapped start ->w2n ch+width<=dimword 64 -> (forall p st,reached root start p st ->Yc5t p=true ->YaK(w2n ch)(globals st)) ->forall ops,forallb(field_fits width)ops=true ->forall tail(s t:state 64 F)ret,Ya s(strlit "ch")ch ->reached root start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->exists u,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\ forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s t ret Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G&Next);destruct(YaE(Yc5s op)_ _ _ _ ltac:(destruct op;reflexivity)E)as(b&Call&Tail).
assert(Site:reached root start(Yc5s op)s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site(field_observed op))as(hp&H&Floor&High).
assert(L:locals b=locals s)by(destruct op;exact(proj1(YyI _ _ _ _ Call))).
destruct(IH Next tail b t ret ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])Tail)as(u&Here&End&Lu&W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op(path_mapped _ _ _ _ M Site)H High ltac:(lia)Ch Fit Old G Call).
Qed.
Theorem Yc81 {F}(start s t:state 64 F)ch ret:mapped start ->YaK(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->evaluate(payload_chunks_body,s)=(Some(panSem.Return ret),t) ->exists u,reached payload_hash_body start payload_extra_stage u/\evaluate(payload_extra_stage,u)=(Some(panSem.Return ret),t) /\ locals u=locals s/\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape&Fits&_);rewrite Shape in At,E.
refine(Yc80 payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s t ret Ch At E).
intros p st Path Mark;refine(YnQ payload_hash_body start _(proj1 M)_ Yc5t field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaIh.
Module QaIi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaY QaZ QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHw QaHx QaHy QaI4 QaHs QaHl QaHg QaI7 QaI6 QaI5 QaI1 QaII.
Definition Yc82:=discard "mix_in_length"[loc "out";loc "n";loc "out"].
Lemma Yc83 {F}(s t:state 64 F)src len dst scratch out:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->eval s dst=Some(ValWord out) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "mix_in_length"[src;len;dst],s)=(None,t) ->forall a, (w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s src),(eval s len);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc4A en z scratch out rv C Sc _ Fit Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc84:=Seq Yc5P(Seq Yc82(panLang.Return(panLang.Const(n2w 0)))).
Theorem Yc85 {F}(s t:state 64 F)hp out scratch n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_htr_bytes_list,s)=(Some(panSem.Return ret),t) ->Yc6W s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E;destruct(Yc5l s t(loc "limit_chunks")Yc84 hp out n ret M H Fit O Nw Cap Room E)as(u&fin&Mu&Ou&Nu&Su&W&Tail&End).
destruct(YaE Yc5P _ _ _ _ eq_refl Tail)as(z&Rel&R2).
destruct(YaE Yc82 _ _ _ _ eq_refl R2)as(v&Mix&R).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite(proj1(YyI _ _ _ _ Rel));exact Ou).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_&Entries&_);exact(eq_trans(Yap _ _ Entries(Yc5P,u)(proj1 Mu)eq_refl _ _ Rel)(eq_trans Su Sc)). }
pose proof(Yc83 z v(loc "out")(loc "n")(loc "out")scratch out(eq_trans(evaluate_code_invariant _ _ _ _ Rel)(proj1 Mu))Sz Oz Safe Room Mix)as MixFrame.
intros a Old S D;rewrite End,(Yp5 _ _ _ R);change(memory v a=memory s a);rewrite(MixFrame a S D),(Yc5R u z(proj1 Mu)Rel);exact(W a Old D).
Qed.
End QaIi.
Module QaIj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QdV QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP QaY QaZ Qaa QU.
Import asm.
Import QwZ QaD Qdb.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QdV QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi.
Definition Yc86 off:=panLang.Load One(increment(strlit "pl")(n2w off)).
Definition Yc87:=discard "htr_bytes_list"[Yc86 16;Yc86 24;panLang.Const(n2w 1);Yc7r 320].
Definition Y4i:=skip_fields 3 payload_extra_stage.
Definition Yc88:=quote_fields(skip_fields 1 payload_extra_stage).
Example payload_extra_checked:payload_extra_stage=Seq Yc87(emit_field_prefix Yc88 Y4i) /\ forallb(field_fits 608)Yc88=true/\List.length Yc88=2%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yc89 p:=Yc5t p||invokes_name(strlit "htr_bytes_list")p||invokes_name(strlit "htr_pbytes")p||invokes_name(strlit "htr_withdrawal")p||invokes_name(strlit "htr_plist_chunks")p||invokes_name(strlit "htr_pcontainer")p.
Example payload_dynamic_writers:forallb(YaF Yc89 Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc8A {F}(start:state 64 F)low:mapped start ->YaK low(globals start) ->forall p st,reached payload_hash_body start p st ->Yc89 p=true ->YaK low(globals st).
Proof.
intros M Floor p st Path Mark;refine(YnQ payload_hash_body start _(proj1 M)_ Yc89 payload_dynamic_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Lemma Yc8B {F}(s t:state 64 F)hp ch pl n scratch:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "ch")ch ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->evaluate(Yc87,s)=(None,t) ->Yc6W s t hp scratch(ch+n2w 320)%w.
Proof.
intros M H Hi P Ch Len Cap Sc Safe Fit E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP]in Args;change(Yc7r 320)with(increment(strlit "ch")(n2w 320))in Args;rewrite(Ybg _ _ _(n2w 320)Ch)in Args;destruct(eval s(Yc86 16)),(eval s(Yc86 24))as[val|]eqn:Read;try discriminate Args.
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(YmF _ _ _ _(Ybg _ _ _(n2w 24)P)Read)as C;rewrite Len in C;injection C as<-;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_bytes_list")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit_chunks",One);(strlit "out",One)],(Yh guestFn_htr_bytes_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>refine(Yc85 en z hp(ch+n2w 320)%w scratch n rv M H Hi _ _ Cap Sc Safe ltac:(rewrite Yo;lia)Body)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yc8C {F}(start s t:state 64 F)ch pl scratch n ret:mapped start ->YaK(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->evaluate(payload_extra_stage,s)=(Some(panSem.Return ret),t) ->exists u,reached payload_hash_body start Y4i u/\evaluate(Y4i,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\ forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape&Good&_);rewrite Shape in At,E.
destruct(YaE Yc87 _ _ _ _ eq_refl E)as(z&Call&End).
assert(Here:reached payload_hash_body start Yc87 s)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(Yc8A start _ M Floor)as Obs;destruct(Obs _ _ Here eq_refl)as(hp&H&Low&Hi).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yai _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(Yc8B s z hp ch pl n scratch(path_mapped _ _ _ _ M Here)H Hi P Ch Len Bound(eq_trans Key Sc)Safe Fit Call)as W.
pose proof(proj1(YyI _ _ _ _ Call))as L.
destruct(Yc80 payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold Yc89;rewrite Mark;reflexivity)Yc88 Good Y4i z t ret ltac:(unfold Ya;rewrite L;exact Ch)ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call])End)as(u&Next&Body&Lu&Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia)Sep);left;rewrite Yo;lia.
Qed.
End QaIj.
Module QaIk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Import QcW.
Local Opaque Yi guestAst evaluate.
Import QfR QhC QaP QaY QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import QhC Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE.
Inductive payload_list:=Transactions|Withdrawals.
Definition Yc8D which:=match which with Transactions=>"ntx"|Withdrawals=>"nwd" end.
Definition Yc8E key:exp 64:=Cmp Less(loc "i")(loc key).
Definition Yc8F:exp 64:=indexed_address(strlit "txs")(strlit "i")16.
Definition Yc8G:exp 64:=Op Add[loc "txs";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Definition Yc8H which:=match which with|Transactions=>discard "htr_pbytes"[panLang.Load One Yc8F;panLang.Load One Yc8G;Yc6C] |Withdrawals=>discard "htr_withdrawal"[indexed_address(strlit "wd")(strlit "i")44;Yc6C]end.
Definition Yc8I which:=Seq(Yc8H which)Yc6F.
Definition Yc8J which:=While(Yc8E(Yc8D which))(Yc8I which).
Fixpoint find_count_loop key(p:prog 64):option(prog 64):=match p with|While(Cmp Less _(Var Local n))_=>if bool_decide(n=strlit key)then Some p else None|Dec _ _ _ q|DecCall _ _ _ _ q=>find_count_loop key q|Seq l r=>match find_count_loop key l with Some q=>Some q|None=>find_count_loop key r end|_=>None end.
Lemma Yc8K {F}(s:state 64 F)key j n w:j<=n ->n<=2^32 ->Ya s(strlit "i")(n2w j) ->Ya s(strlit key)(n2w n) ->eval s(Yc8E key)=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn[Yc8E loc eval];rewrite I,N;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec(Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros[= <-]NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold YeQ in*;change(INT_MIN 64)with 9223372036854775808 in*;change(2^32)with 4294967296 in Cap;rewrite !w2n_n2w in*;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in*by lia;lia.
Qed.
End QaIk.
Module QgX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QhC QaP QaY QaZ Qaa QU.
Import asm.
Import QwZ Qdb.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import QhC Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID.
Definition Yc8L {F}(s t:state 64 F)(roots scratch:word 64):=forall a,w2n a+8<=w2n roots -> (w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory t a=memory s a.
Definition YmO(txs:word 64)j:=(txs+n2w(16*j+8))%w.
Definition Yc8M(mem:word 64->word_lab 64)txs n:=forall j,j<n ->exists bytes,bytes<=2^32/\mem(YmO txs j)=panSem.Word(n2w bytes).
Lemma Yc8N {F}(s:state 64 F)txs j:Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w j) ->eval s Yc8G=Some(ValWord(YmO txs j)).
Proof.
intros T I;cbn[Yc8G loc eval extra.OPT_MMAP];rewrite T,I;change(Some(ValWord(txs+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(YmO txs j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold YmO;rewrite N.mul_comm;reflexivity.
Qed.
Lemma Yc8O {F}(s t:state 64 F)src len dest hp out n scratch:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_pbytes"[src;len;dest],s)=(None,t) ->Yc6W s t hp scratch out.
Proof.
intros M H Hi O Nw Cap Sc Safe Fit E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc6a en z hp scratch out n rv M H Hi _ _ Cap Sc Safe Fit Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc8P {F} which(s t:state 64 F)roots hp scratch j n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n roots<=w2n hp ->Ya s(strlit "roots")roots ->Ya s(strlit "i")(n2w j) ->j<n ->w2n roots+32*n<=dimword 64 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 -> (which=Transactions ->exists txs,Ya s(strlit "txs")txs/\Yc8M(memory s)txs n) ->evaluate(Yc8H which,s)=(None,t) ->Yc8L s t roots scratch.
Proof.
intros M H Hi Base R I Less Room Sc Safe Tx Run;set(dest:=YgU roots(n2w j)32).
assert(D:w2n dest=w2n roots+32*j).
{ unfold dest,YgU;rewrite word_mul_n2w,Yo by lia;lia. }
assert(De:eval s Yc6C=Some(ValWord dest))by(exact(YuZ _ _ _ _ _ _ R I)).
intros a Old Sep;destruct which.
- destruct(Tx eq_refl)as(txs&T&Lengths);destruct(Lengths j Less)as(bytes&Bound&Cell).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One Yc8F)),(eval s(panLang.Load One Yc8G))as[val|]eqn:Read;try discriminate Args.
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(YmF _ _ _ _(Yc8N s txs j T I)Read)as A;rewrite Cell in A;injection A as<-.
apply(Yc8O s t _ _ _ hp dest bytes scratch M H Hi De Read Bound Sc Safe ltac:(lia)Run a ltac:(lia)Sep);left;lia.
- apply(Yc6A s t "htr_withdrawal" _ _ hp dest ltac:(left;reflexivity)M H Hi De ltac:(lia)Run a ltac:(lia));left;lia.
Qed.
End QgX.
Module QaIl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaS Qac QaP QaZ Qaa QU QbB.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Qdx Q1Z Q09 QdO Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm Qdx QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX.
Definition Yc8Q {F} which(s:state 64 F) (roots scratch:word 64)n:=which=Transactions ->exists txs,Ya s(strlit "txs")txs/\w2n scratch+32<=w2n txs/\w2n txs+16*n<=w2n roots/\Yc8M(memory s)txs n.
Lemma Yc8R {F}(s t:state 64 F)roots scratch n txs:w2n scratch+32<=w2n txs ->w2n txs+16*n<=w2n roots ->Yc8M(memory s)txs n ->Yc8L s t roots scratch ->Yc8M(memory t)txs n.
Proof.
intros Low High Sizes Frame j Less;destruct(Sizes j Less)as(bytes&Cap&Cell).
assert(A:w2n(YmO txs j)=w2n txs+(16*j+8))by(unfold YmO;apply Yo;pose proof(w2n_lt roots);lia).
exists bytes;split;[exact Cap|rewrite(Frame(YmO txs j)ltac:(lia)ltac:(right;lia));exact Cell].
Qed.
Theorem Yc8S {F} which(s t:state 64 F)roots scratch n:mapped s ->YaK(w2n roots)(globals s) ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->n<=2^32 ->w2n roots+32*n<=dimword 64 ->Ya s(strlit "roots")roots ->Ya s(strlit(Yc8D which))(n2w n) ->Ya s(strlit "i")(n2w 0) ->Yc8Q which s roots scratch n ->evaluate(Yc8J which,s)=(None,t) ->Yc8L s t roots scratch.
Proof.
intros M Floor Sc Safe Cap Room R Nw I Tx Run;set(loop:=Yc8J which).
assert(Obs:forall st,reached loop s(Yc8H which)st ->YaK(w2n roots)(globals st) /\ FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros st Path;split.
- refine(YnQ loop s _(proj1 M)_ Yc89 payload_dynamic_writers ltac:(destruct which;reflexivity)ltac:(destruct which;reflexivity)Floor _ st Path ltac:(destruct which;reflexivity)).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)loop s q y(proj1 M)ltac:(destruct which;reflexivity)Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
- destruct length_path_checks as(_&Entries&_);rewrite(proj2(Yai _ _ Entries loop s _ _(proj1 M)ltac:(destruct which;reflexivity)Path));exact Sc. }
assert(A:forall fuel st j,clock st=fuel ->reached loop s loop st ->j<=n ->Ya st(strlit "roots")roots ->Ya st(strlit(Yc8D which))(n2w n) ->Ya st(strlit "i")(n2w j) ->Yc8Q which st roots scratch n ->evaluate(loop,st)=(None,t) ->Yc8L st t roots scratch).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st j<- Site Le Rs Ns Is Ts E.
set(g:=Yc8E(Yc8D which));set(body:=Yc8I which);change(evaluate(While g body,st)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st g)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as<-;intros a Old Sep;reflexivity].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfF body ltac:(destruct which;reflexivity)_ _ _ Step)as Q;destruct r;try discriminate;contradiction.
- pose proof(Yc8K st _ j n w Le Cap Is Ns G Nz)as Less.
destruct(Ya2 _ _ _ _ Step)as(u&Call&Increment).
assert(Here:reached loop s(Yc8H which)(dec_clock st))by(eapply reached_child;[eapply reached_child;[exact Site|apply(while_body_run g body st w G Nz Time)]|apply seq_left_run]).
destruct(Obs _ Here)as((hp&H&Low&High) &Scratch).
pose proof(Yc8P which(dec_clock st)u roots hp scratch j n(path_mapped _ _ _ _ M Here)H High Low Rs Is Less Room Scratch Safe ltac:(intro T;destruct(Ts T)as(ts&K&_&_&Sizes);exists ts;exact(conj K Sizes))Call)as Frame.
destruct(YcZ _ _ _ _ Increment)as(x&V&Z);assert(Fz:Yc8L st z roots scratch)by(rewrite Z;exact Frame).
pose proof(Yhx(strlit "i")body 1 ltac:(destruct which;reflexivity) (dec_clock st)(n2w j)Is)as Inc.
pose proof(Yhx(strlit(Yc8D which))body 0 ltac:(destruct which;reflexivity) (dec_clock st)(n2w n)Ns)as Count.
pose proof(Yhx(strlit "roots")body 0 ltac:(destruct which;reflexivity) (dec_clock st)roots Rs)as Roots.
rewrite Step,word_add_n2w in Inc;rewrite Step,(proj1 WORD_ADD_0)in Count,Roots.
assert(Tz:Yc8Q which z roots scratch n).
{ intro T;destruct(Ts T)as(ts&K&Lo&Hi&Sizes);exists ts;split.
- pose proof(Yhx(strlit "txs")body 0 ltac:(destruct which;reflexivity) (dec_clock st)ts K)as B;rewrite Step,(proj1 WORD_ADD_0)in B;exact B.
- split;[exact Lo|split;[exact Hi|exact(Yc8R st z roots scratch n ts Lo Hi Sizes Fz)]]. }
assert(Back:reached loop s loop z)by(eapply reached_child;[exact Site|apply(while_next_run g body st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
pose proof(IH(clock z)ltac:(lia)z(j+1)eq_refl Back ltac:(lia)Roots Count Inc Tz E)as Tail.
intros a Old Sep;exact(eq_trans(Tail a Old Sep)(Fz a Old Sep)). }
exact(A(clock s)s 0 eq_refl(reached_root _ _)ltac:(lia)R Nw I Tx Run).
Qed.
End QaIl.
Module QaIm.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX Qa3 Qax Qa6 Qad Qaj Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd.
Import alignment.
Import QaHh QaHi QaHj QaHm QaHq QaHr QaHp QaHs.
Lemma Yc8T {F}root(start s t:state 64 F)key e tail n hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->reached root start(DecCall key One(strlit "alloc")[e]tail)s ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yy/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V At E;destruct(YrJ _ _ _ _ _ root start s t ret At E)as(vs&pc&ls&sh&val&z&fin&Args&Look&_&Call&_&Here&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdX en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end;split;[exact Here|].
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma Yc8U {F}root(start s t:state 64 F)key tail hp ret:mapped s ->Yn s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->evaluate(DecCall(key)One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached root start tail b/\mapped b/\locals b=locals s|+(key,ValWord hp) /\Yx b=Yx s/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H At E;destruct(YrJ _ _ _ _ _ root start s t ret At E)as(vs&pc&ls&sh&val&z&fin&Args&Look&_&Call&_&Here&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QwZ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YI _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End QaIm.
Module QaIn.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QZ Qa3 Qa6 Qaj Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP QaZ QU.
Import asm.
Import QwZ Qdb.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm.
Definition Yc8V key:exp 64:=Op Add[Panop Mul[loc key;panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Definition Yc8W:=match Y4i with Dec _ _ _(Dec _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Seq _ q)))))=>q|_=>panLang.Skip end.
Definition Yc8X:=Seq(Yc8J Transactions)Yc8W.
Definition Yc8Y:=Dec(strlit "i")One(panLang.Const(n2w 0))Yc8X.
Definition Yc8Z:=DecCall(strlit "roots")One(strlit "alloc")[Yc8V "ntx"]Yc8Y.
Definition Yc8a:=DecCall(strlit "m2")One(strlit "heap_mark")[]Yc8Z.
Example installed_tx_stage:Y4i=Dec(strlit "txs")One(Yc86 32)(Dec(strlit "ntx")One(Yc86 40)Yc8a).
Proof. reflexivity. Qed.
Lemma Yc8b {F}(s:state 64 F)key n:Ya s(strlit key)(n2w n) ->eval s(Yc8V key)=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn[Yc8V loc eval extra.OPT_MMAP];rewrite N;change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma Yc8c {F}(s:state 64 F)pl off w v:Ya s(strlit "pl")pl ->memory s(pl+n2w off)%w=panSem.Word w ->eval s(Yc86 off)=Some v ->v=ValWord w.
Proof. intros P M Read;destruct(Yg4 _ _ _ Read)as(x& ->);pose proof(YmF _ _ _ _(Ybg _ _ _(n2w off)P)Read)as Cell;rewrite M in Cell;injection Cell as<-;reflexivity. Qed.
Lemma Yc8d {F} root(start s t:state 64 F)pl txs n ret:reached root start Y4i s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->evaluate(Y4i,s)=(Some(panSem.Return ret),t) ->exists b fin,reached root start Yc8a b/\evaluate(Yc8a,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ Yx b=Yx s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\ (forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;destruct(Yc0X _ _ _ _ root start s t ret Site E)as(v&z&Read&Here&Tail&End).
rewrite(Yc8c s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(Yc0X _ _ _ _ root start c z ret Here Tail)as(v2&fin&Read2&Inside&Body&End2);rewrite(Yc8c c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;exists fin;split;[exact Inside|];split;[exact Body|];split;[exact(eq_trans End End2)|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaT]|];split;[apply YaT|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End QaIn.
Module QaIo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qbe QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaS Qac QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qdx Q1Z Q09 QdO Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm Qdx QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn.
Theorem Yc8e {F}(start s t:state 64 F)hp scratch txs n ret:mapped start ->reached payload_hash_body start Yc8a s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n hp ->Ya s(strlit "txs")txs ->Ya s(strlit "ntx")(n2w n) ->Yc8M(memory s)txs n ->n<=2^32 ->evaluate(Yc8a,s)=(Some(panSem.Return ret),t) ->exists u fin,reached payload_hash_body start Yc8W u/\evaluate(Yc8W,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ Ya u(strlit "roots")hp/\Ya u(strlit "ntx")(n2w n) /\Ya u(strlit "m2")hp/\w2n hp+32*n+32<=dimword 64/\ (forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya u k w) /\Yc8L s u hp scratch.
Proof.
intros M Site H Hi Sc Safe Low Gap Tx Nw Sizes Cap E.
destruct(Yc8U payload_hash_body start s t(strlit "m2")Yc8Z hp ret(path_mapped _ _ _ _ M Site)H Site E)as(b&z&At&Mb&Lb&Db&Alloc&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(Yc8T payload_hash_body start b z(strlit "roots")(Yc8V "ntx")Yc8Y(n*32+32)hp ret Mb Hb Hi ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc8b b "ntx" n Nb)At Alloc)as(c&z2&AtC&Mc&Lc&Mem&Next&Room&Limit&Index&End2).
destruct(Yc0X _ _ _ _ payload_hash_body start c z2 ret AtC Index)as(v&fin&Zero&Inside&Body&End3);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
destruct(QaA.YdA(Yc8J Transactions)Yc8W en fin ret(fun x y v X=>YfF(Yc8J Transactions)eq_refl x y _ X)Body)as(u&Loop&Tail).
assert(Here:reached payload_hash_body start(Yc8J Transactions)en)by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Back:reached payload_hash_body start Yc8W u)by(eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]).
assert(R:Ya en(strlit "roots")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Mark:Ya en(strlit "m2")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;reflexivity).
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
assert(Me:memory en=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Floor:YaK(w2n hp)(globals en))by(exists(Yab hp(n2w(n*32+32)));split;[exact Next|lia]).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yai _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(w2n_lt(Yab hp(n2w(n*32+32))))as Dim.
assert(Frame:Yc8L en u hp scratch).
{ destruct(N.eq_dec n 0)as[Empty|Pos].
- rewrite Empty in Ne;pose proof Loop as ZeroLoop;unfold Yc8J in ZeroLoop;rewrite evaluate_eqn in ZeroLoop;cbn[evaluate_body]in ZeroLoop.
assert(I0:Ya en(strlit "i")(n2w 0))by apply YaT.
cbn[Yc8E Yc8D loc eval]in ZeroLoop;rewrite I0,Ne in ZeroLoop;injection ZeroLoop as<-;intros a Old Sep;reflexivity.
- specialize(Low ltac:(lia));exact(Yc8S Transactions en u hp scratch n Mc Floor(eq_trans Key Sc)ltac:(lia)Cap ltac:(lia)R Ne(YaT _ _ _)ltac:(intros _;exists txs;split;[apply Kept;congruence||discriminate|rewrite Me;auto])Loop). }
assert(Save:forall k w,k<>strlit "i" ->Ya en k w ->Ya u k w).
{ intros k w Diff V;assert(Check:nested_stride k(Yc8J Transactions)=Some 0).
{ cbn[Yc8J Yc8I Yc8H Yc6F nested_stride break_free counter_effect];destruct(decide _);congruence||reflexivity. }
pose proof(Yhx k _ 0 Check en w V)as B;rewrite Loop,(proj1 WORD_ADD_0)in B;exact B. }
exists u,fin;split;[exact Back|];split;[exact Tail|];split;[exact(eq_trans End(eq_trans End2 End3))|].
split;[apply Save;[discriminate|exact R]|];split;[apply Save;[discriminate|exact Ne]|];split;[apply Save;[discriminate|exact Mark]|];split;[lia|].
split;[intros k w Kr Km Ki V;apply Save;[exact Ki|exact(Kept k w Kr Km Ki V)]|intros a Old Sep;rewrite(Frame a Old Sep),Me;reflexivity].
Qed.
End QaIo.
Module QaIp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS Qdc QaM QaX Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP QaY QaZ Qaa QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo.
Definition Yc8f which:=discard "htr_plist_chunks"[loc "roots";loc(Yc8D which);loc(Yc8D which);Yc7r(match which with Transactions=>416|Withdrawals=>448 end)].
Definition Yc8g:=discard "heap_release"[loc "m2"].
Definition Yc8h:=skip_fields 2 Yc8W.
Example installed_tx_finish:Yc8W=Seq(Yc8f Transactions)(Seq Yc8g Yc8h).
Proof. reflexivity. Qed.
Lemma Yc8i {F}(s t:state 64 F)mark:code s=Yi ->Ya s(strlit "m2")mark ->evaluate(Yc8g,s)=(None,t) ->memory t=memory s/\Yn t mark.
Proof.
intros C Mark E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "m2")=Some(ValWord mark))in Mark;rewrite Mark in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YaE(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(u&Store&Ret).
rewrite(Yp5 _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body eval loc set_locals locals ZIP MAP List.map]in Store;rewrite FLOOKUP_FUPDATE_LIST in Store.
change(ALOOKUP(REVERSE[(strlit "m",ValWord mark)]) (strlit "m"))with(Some(ValWord mark))in Store;cbn iota in Store.
destruct(is_valid_value _ _ _ _)in Store;[injection Store as<-|discriminate];split;[reflexivity|change(FLOOKUP(globals s|+(strlit "heap_ptr",ValWord mark))(strlit "heap_ptr")=Some(ValWord mark));rewrite FLOOKUP_UPDATE;reflexivity].
Qed.
Lemma Yc8j {F} which(start s t:state 64 F)ch scratch n mark ret tail:mapped start ->YaK(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->reached payload_hash_body start(Seq(Yc8f which)(Seq Yc8g tail))s ->Ya s(strlit "ch")ch ->Ya s(strlit "m2")mark ->Ya s(strlit(Yc8D which))(n2w n) ->n<=2^32 ->w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->evaluate(Seq(Yc8f which)(Seq Yc8g tail),s)=(Some(panSem.Return ret),t) ->exists u,reached payload_hash_body start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),t) /\ Yn u mark/\locals u=locals s/\Yc8L s u ch scratch.
Proof.
intros M Floor Sc At Ch Mark Nw Cap Fit Safe E;destruct(YaE(Yc8f which)_ _ _ _ eq_refl E)as(b&Call&End).
destruct(YaE Yc8g _ _ _ _ eq_refl End)as(u&Rel&Body).
assert(Here:reached payload_hash_body start(Yc8f which)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Next:reached payload_hash_body start tail u)by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Call]|apply seq_right_run;exact Rel]).
destruct(Yc8A start _ M Floor _ _ Here ltac:(destruct which;reflexivity))as(hp&H&Low&Hi);destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yai _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
set(off:=match which with Transactions=>416|Withdrawals=>448 end).
assert(O:off+32<=608)by(destruct which;vm_compute;discriminate||congruence).
assert(D:w2n(ch+n2w off)%w=w2n ch+off)by(apply Yo;lia).
pose proof(Yc6Y s b(loc "roots")(loc(Yc8D which))(loc(Yc8D which))(Yc7r off)hp scratch(ch+n2w off)%w n(path_mapped _ _ _ _ M Here)H Hi(eq_trans Key Sc) (Ybg _ _ _(n2w off)Ch)Nw Cap Safe ltac:(lia)Call)as W.
pose proof(proj1(YyI _ _ _ _ Call))as L;destruct(Yc8i b u mark(eq_trans(evaluate_code_invariant _ _ _ _ Call)(YJ _ _(proj1 M)_ _ Here))ltac:(unfold Ya;rewrite L;exact Mark)Rel)as(Mem&Hp).
exists u;split;[exact Next|];split;[exact Body|];split;[exact Hp|];split;[exact(eq_trans(proj1(YyI _ _ _ _ Rel))L)|].
intros a Old Sep;rewrite Mem;apply(W a ltac:(lia)Sep);left;lia.
Qed.
End QaIp.
Module QaIq.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp.
Definition Yc8k(p:prog 64):=match p with Dec k _ _(Dec k2 _ _ _)=>bool_decide(k=strlit "txs") &&bool_decide(k2=strlit "ntx")|_=>false end.
Example tx_binding_writers:forallb(YaF Yc8k Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc8l {F}(start s t:state 64 F)ch pl out txs n scratch ret:mapped start ->YaK(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->reached payload_hash_body start Y4i s ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n ch ->Yc8M(memory s)txs n ->n<=2^32 ->w2n ch+608<=dimword 64 ->evaluate(Y4i,s)=(Some(panSem.Return ret),t) ->exists u fin hp,reached payload_hash_body start Yc8h u/\evaluate(Yc8h,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ Yn u hp/\w2n ch<=w2n hp<=w2n Yy/\Ya u(strlit "ch")ch/\Ya u(strlit "out")out/\Ya u(strlit "pl")pl/\ Ya u(strlit "m2")hp/\Yc8L s u ch scratch.
Proof.
intros M Floor Sc At Ch O P Tx Count Safe Low Fit Sizes Cap ChFit E.
assert(Heap:YaK(w2n ch)(globals s)).
{ refine(YnQ payload_hash_body start _(proj1 M)_ Yc8k tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(Yc8d payload_hash_body start s t pl txs n ret At P Tx Count E)as(b&z&Inside&Run&End&Data&Btx&Bn&Kb).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
destruct(Yc8e start b z hp scratch txs n ret M Inside Hb Hi Sc Safe Low ltac:(lia)Btx Bn ltac:(rewrite(f_equal fst Data:memory b=memory s);exact Sizes)Cap Run)as(v&fin&Here&Body&End2&_&Nv&Mark&_&Kv&W).
rewrite installed_tx_finish in Here,Body.
assert(Kept:forall k w,k<>strlit "m2" ->k<>strlit "roots" ->k<>strlit "i" ->k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya v k w)by(intros;apply Kv;auto;apply Kb;auto).
assert(Cv:Ya v(strlit "ch")ch)by(apply Kept;congruence||discriminate).
destruct(Yc8j Transactions start v fin ch scratch n hp ret Yc8h M Floor Sc Here Cv Mark Nv Cap ChFit Safe Body)as(u&Next&Tail&Hp&L&W2).
exists u,fin,hp;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|];split;[exact Hp|];split;[lia|].
split;[unfold Ya;rewrite L;exact Cv|];split;[unfold Ya;rewrite L;apply Kept;congruence||discriminate|];split;[unfold Ya;rewrite L;apply Kept;congruence||discriminate|];split;[unfold Ya;rewrite L;exact Mark|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia)Sep),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QaIq.
Module QaIr.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq.
Definition Yc8m:prog 64:=panLang.Call(Some(Some(Local,strlit "roots"),None))(strlit "alloc")[Yc8V "nwd"].
Definition Yc8n:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition Yc8o:=match Yc8h with Dec _ _ _(Dec _ _ _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Definition Yc8p:=skip_fields 2 Yc8o.
Definition Yc8q:=Seq Yc8m(Seq Yc8n(Seq(Yc8J Withdrawals)Yc8o)).
Example installed_wd_stages:Yc8h=Dec(strlit "wd")One(Yc86 48)(Dec(strlit "nwd")One(Yc86 56)Yc8q) /\ Yc8o=Seq(Yc8f Withdrawals)(Seq Yc8g Yc8p).
Proof. split;reflexivity. Qed.
Lemma Yc8r {F}(s t:state 64 F):evaluate(Yc8m,s)=(None,t) ->exists vs pc ls sh v z,extra.OPT_MMAP(eval s)[Yc8V "nwd"]=Some vs/\lookup_code(code s)(strlit "alloc")vs=Some(pc,(ls,sh)) /\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_var(strlit "roots")v(set_locals(locals s)z).
Proof. intro E;rewrite evaluate_eqn in E;cbn[Yc8m evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
eexists _,_,_,_,_,_;repeat split;eassumption.
Qed.
Lemma Yc8s {F}(s t:state 64 F)hp n:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nwd")(n2w n) ->n<=2^32 ->evaluate(Yc8m,s)=(None,t) ->locals t=locals s|+(strlit "roots",ValWord hp) /\memory t=memory s/\YaK(w2n hp)(globals t) /\w2n hp+32*n+32<=dimword 64.
Proof.
intros C H Fit Count Cap E;destruct(Yc8r _ _ E)as(vs&pc&ls&sh&v&z&Args&L&Run& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc8b s "nwd" n Count)in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?b)=_=>destruct(YdX b z(n2w(n*32+32))v C eq_refl Run)as(ptr&Ptr&Room&Hi& -> &Mem&G)end.
change(Yn s ptr)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
rewrite w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
split;[reflexivity|split;[exact Mem|]];split.
- exists(Yab hp(n2w(n*32+32)));split;[change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w(n*32+32)))));rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
- pose proof(w2n_lt(Yab hp(n2w(n*32+32))));lia.
Qed.
End QaIr.
Module QaIs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa Qbe QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaS Qac QaP QU QbB.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qdx Q1Z Q09 QdO Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm Qdx QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr.
Theorem Yc8t {F}(start s t:state 64 F)hp ch pl out scratch n ret:mapped start ->YaK(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->reached payload_hash_body start Yc8h s ->Yn s hp ->w2n ch<=w2n hp<=w2n Yy ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->Ya s(strlit "m2")hp ->memory s(pl+n2w 56)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->evaluate(Yc8h,s)=(Some(panSem.Return ret),t) ->exists u fin,reached payload_hash_body start Yc8p u/\evaluate(Yc8p,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ Ya u(strlit "ch")ch/\Ya u(strlit "pl")pl/\Ya u(strlit "out")out/\Yc8L s u ch scratch.
Proof.
intros M Floor Sc Site H Range Ch P O Mark Len Cap Safe Fit E;destruct installed_wd_stages as(Shape&Last);rewrite Shape in Site,E.
destruct(Yc0X _ _ _ _ payload_hash_body start s t ret Site E)as(v&z&_&At&Tail&End).
set(b:=set_var(strlit "wd")v s)in*;assert(Pb:Ya b(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(Yc0X _ _ _ _ payload_hash_body start b z ret At Tail)as(x&fin&Read&Here&Body&End2).
rewrite(Yc8c b pl 56(n2w n)x Pb Len Read)in*.
set(c:=set_var(strlit "nwd")(ValWord(n2w n))b)in*.
destruct(YaE Yc8m _ _ _ _ eq_refl Body)as(d&Alloc&Part).
destruct(YaE Yc8n _ _ _ _ eq_refl Part)as(e&Zero&Part2).
destruct(QaA.YdA(Yc8J Withdrawals)_ _ _ _(fun x y v X=>YfF(Yc8J Withdrawals)eq_refl x y _ X)Part2)as(f&Loop&After).
destruct(Yc8s c d hp n(YJ _ _(proj1 M)_ _ Here)H(proj2 Range) (YaT _ _ _)Cap Alloc)as(L&Mem&ArenaFloor&Size).
destruct(YcZ _ _ _ _ Zero)as(i0&Ev& ->);injection Ev as<-;set(en:=set_var(strlit "i")(ValWord(n2w 0))d)in*.
assert(Al:reached payload_hash_body start(Seq(Yc8J Withdrawals)Yc8o)en)by(eapply reached_child;[eapply reached_child;[exact Here|apply seq_right_run;exact Alloc]|apply seq_right_run;exact Zero]).
assert(Alp:reached payload_hash_body start(Yc8J Withdrawals)en)by(eapply reached_child;[exact Al|apply seq_left_run]).
assert(Back:reached payload_hash_body start Yc8o f)by(eapply reached_child;[exact Al|apply seq_right_run;exact Loop]).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yai _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Alp))as Key.
assert(Nen:Ya en(strlit "nwd")(n2w n))by(unfold en,c,b,Ya;cbn[set_var set_locals locals];rewrite L;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ren:Ya en(strlit "roots")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite L,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yc8S Withdrawals en f hp scratch n(path_mapped _ _ _ _ M Alp)ArenaFloor(eq_trans Key Sc)Safe Cap ltac:(lia)Ren Nen(YaT _ _ _)ltac:(discriminate)Loop)as W.
assert(Save:forall k w,k<>strlit "i" ->Ya en k w ->Ya f k w).
{ intros k w Diff V;assert(B:nested_stride k(Yc8J Withdrawals)=Some 0)by(cbn[Yc8J Yc8I Yc8H Yc6F nested_stride break_free counter_effect];destruct(decide _);congruence||reflexivity).
pose proof(Yhx k _ 0 B en w V)as Fw;rewrite Loop,(proj1 WORD_ADD_0)in Fw;exact Fw. }
assert(K:forall k w,k<>strlit "i" ->k<>strlit "roots" ->k<>strlit "nwd" ->k<>strlit "wd" ->Ya s k w ->Ya f k w).
{ intros k w Ki Kr Kn Kw X;apply Save;[exact Ki|];unfold en,Ya;cbn[set_var set_locals locals];rewrite L;unfold c,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact X. }
rewrite Last in Back,After;destruct(Yc8j Withdrawals start f fin ch scratch n hp ret Yc8p M Floor Sc Back ltac:(apply K;congruence||discriminate)ltac:(apply K;congruence||discriminate) (Save(strlit "nwd") (n2w n)ltac:(discriminate)Nen)Cap Fit Safe After)as(u&Next&Body2&_&Lu&W2).
exists u,fin;split;[exact Next|];split;[exact Body2|];split;[exact(eq_trans End End2)|].
split;[unfold Ya;rewrite Lu;apply K;congruence||discriminate|];split;[unfold Ya;rewrite Lu;apply K;congruence||discriminate|];split;[unfold Ya;rewrite Lu;apply K;congruence||discriminate|].
intros a Old Sep;rewrite(W2 a Old Sep),(W a ltac:(lia)Sep);change(memory d a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaIs.
Module QaIt.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP QaY QaZ Qaa QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs.
Definition Yc8u:=discard "htr_pbytes"[Yc86 64;Yc86 72;Yc7r 544].
Definition Yc8v:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 19);loc "out"].
Definition Yc8w:=quote_fields Yc8p.
Definition Yc8x:=quote_fields(skip_fields 3 Yc8p).
Definition Yc8y:=emit_field_prefix Yc8x(Seq Yc8v release_return).
Example payload_last_shape:Yc8p=emit_field_prefix Yc8w(Seq Yc8u Yc8y) /\ forallb(field_fits 608)Yc8w=true/\forallb(field_fits 608)Yc8x=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc8z {F}(start s t:state 64 F)ch ops tail ret:mapped start ->YaK(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->forallb(field_fits 608)ops=true ->Ya s(strlit "ch")ch ->reached payload_hash_body start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->exists u,reached payload_hash_body start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\ forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M F0 Fit Test;refine(Yc80 _ _ _ _ M Fit _ ops Test tail s t ret);intros p st Path Mark;apply(Yc8A start _ M F0 _ _ Path);unfold Yc89;rewrite Mark;reflexivity.
Qed.
Lemma Yc90 {F}(s t:state 64 F)hp out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yc8v,s)=(None,t) ->Yc4z s t hp out.
Proof.
intros M H Hi O Fit E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pcontainer,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc7Z en z hp out 19 rv M H Hi _ _ ltac:(lia)Fit Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yc91 {F}(start s t:state 64 F)ch pl out scratch n ret:mapped start ->YaK(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->reached payload_hash_body start Yc8p s ->Ya s(strlit "ch")ch ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->w2n pl+136<=w2n ch ->w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->memory s(pl+n2w 72)%w=panSem.Word(n2w n) ->n<=2^32 ->evaluate(Yc8p,s)=(Some(panSem.Return ret),t) ->Yc6W s t ch scratch out.
Proof.
intros M Floor Sc At Ch P O Gap Fit Safe Room Len Cap E;destruct payload_last_shape as(Shape&Before&After);rewrite Shape in At,E.
destruct(Yc8z start s t ch Yc8w _ ret M Floor Fit Before Ch At E)as(b&Sb&B&Lb&W1).
destruct(YaE Yc8u _ _ _ _ eq_refl B)as(z&Bal&Tail).
assert(Here:reached payload_hash_body start Yc8u b)by(eapply reached_child;[exact Sb|apply seq_left_run]).
assert(Next:reached payload_hash_body start Yc8y z)by(eapply reached_child;[exact Sb|apply seq_right_run;exact Bal]).
destruct(Yc8A start _ M Floor _ _ Here eq_refl)as(hp&H&Lo&Hi).
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yai _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Here))as Key.
pose proof(proj1(YyI _ _ _ _ Bal))as Lz;assert(Cb:Ya b(strlit "ch")ch)by(unfold Ya;rewrite Lb;exact Ch).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
destruct(YbM _ _ _ _ _ Bal Logic.I)as(vs&pc&ls&rt&rv&zz&Args&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval b(Yc86 64)),(eval b(Yc86 72))as[val|]eqn:Read;try discriminate Args.
rewrite(Yc8c b pl 72(n2w n)val Pb ltac:(rewrite(W1(pl+n2w 72)%w ltac:(rewrite Yo;lia));exact Len)Read)in Read.
assert(D:w2n(ch+n2w 544)%w=w2n ch+544)by(apply Yo;lia).
pose proof(Yc8O b z _ _ _ hp(ch+n2w 544)%w n scratch(path_mapped _ _ _ _ M Here)H Hi(Ybg _ _ _(n2w 544)Cb)Read Cap(eq_trans Key Sc)Safe ltac:(lia)Bal)as W2.
destruct(Yc8z start z t ch Yc8x _ ret M Floor Fit After ltac:(unfold Ya;rewrite Lz;exact Cb)Next Tail)as(f&Sf&Finish&Lf&W3).
destruct(YaE Yc8v _ _ _ _ eq_refl Finish)as(y&Hash&Close).
destruct(YaE Yc5P _ _ _ _ eq_refl Close)as(last&Release&Done).
assert(EndSite:reached payload_hash_body start Yc8v f)by(eapply reached_child;[exact Sf|apply seq_left_run]).
destruct(Yc8A start _ M Floor _ _ EndSite eq_refl)as(hpf&Hf&Low&High).
pose proof(Yc90 f y hpf out(path_mapped _ _ _ _ M EndSite)Hf High ltac:(unfold Ya;rewrite Lf,Lz,Lb;exact O)Room Hash)as W4.
intros a Old Sep Outside;rewrite(Yp5 _ _ _ Done);change(memory last a=memory s a);rewrite(Yc5R y last(eq_trans(evaluate_code_invariant _ _ _ _ Hash)(YJ _ _(proj1 M)_ _ EndSite))Release).
rewrite(W4 a ltac:(lia)Outside),(W3 a Old),(W2 a ltac:(lia)Sep ltac:(left;lia));exact(W1 a Old).
Qed.
End QaIt.
Module QaIu.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QY Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj.
Definition Yc92:=Yc5y(strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])payload_chunks_body.
Theorem Yc93 {F}(s t:state 64 F)hp pl out scratch n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n pl+136<=w2n hp ->memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->evaluate(payload_hash_body,s)=(Some(panSem.Return ret),t) ->exists u fin,reached payload_hash_body s Y4i u/\evaluate(Y4i,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin/\ Ya u(strlit "pl")pl/\Ya u(strlit "ch")hp/\Ya u(strlit "out")out/\w2n hp+608<=dimword 64/\ forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M H Hi P O Sc Safe Gap Len Bound Run.
destruct(Yc0X(strlit "raw")One(Yc86 0)Yc92 payload_hash_body s s t ret(reached_root _ _)Run)as(v&z&_&Site&Alloc&End).
set(b:=set_var(strlit "raw")v s)in*.
destruct(Yc7l b z(strlit "ch")(Panop Mul[panLang.Const(n2w 19);panLang.Const(n2w 32)])payload_chunks_body hp 608 ret M H Hi ltac:(vm_compute;reflexivity)ltac:(intro;reflexivity)Alloc)as(c&fin&Here&Ch&Vars&Fit&Mem&Body&End2).
assert(At:reached payload_hash_body s payload_chunks_body c)by(exact(QY.reached_trans _ _ _ _ _ _ Site Here)).
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Yc81 s c fin hp ret M Floor Fit Ch At Body)as(x&AtX&Bx&Lx&Prefix).
assert(Pc:Ya c(strlit "pl")pl)by(apply(Vars(strlit "pl")pl ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact P]).
assert(Oc:Ya c(strlit "out")out)by(apply(Vars(strlit "out")out ltac:(discriminate)ltac:(discriminate));apply Yat;[discriminate|exact O]).
assert(LenX:memory x(pl+n2w 24)%w=panSem.Word(n2w n)).
{ rewrite(Prefix(pl+n2w 24)%w ltac:(rewrite Yo;pose proof(w2n_lt hp);lia)),Mem;exact Len. }
destruct(Yc8C s x fin hp pl scratch n ret M Floor Sc Safe Fit ltac:(unfold Ya;rewrite Lx;exact Ch)ltac:(unfold Ya;rewrite Lx;exact Pc)LenX Bound AtX Bx)as(u&Next&Tail&Lu&W).
exists u,fin;split;[exact Next|];split;[exact Tail|];split;[exact(eq_trans End End2)|].
split;[unfold Ya;rewrite Lu,Lx;exact Pc|];split;[unfold Ya;rewrite Lu,Lx;exact Ch|];split;[unfold Ya;rewrite Lu,Lx;exact Oc|].
split;[exact Fit|];intros a Old Sep;rewrite(W _ Old Sep),(Prefix _ Old),Mem;reflexivity.
Qed.
End QaIu.
Module QaIv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QaZ Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu.
Definition Yc94(mem:word 64->word_lab 64)pl off:=exists n,n<=2^32/\mem(pl+n2w off)%w=panSem.Word(n2w n).
Definition Yc95(mem:word 64->word_lab 64)(pl hp scratch:word 64):=w2n scratch+32<=w2n pl/\w2n pl+136<=w2n hp/\Yc94 mem pl 24/\Yc94 mem pl 56/\Yc94 mem pl 72/\ exists txs ntx,mem(pl+n2w 32)%w=panSem.Word txs/\mem(pl+n2w 40)%w=panSem.Word(n2w ntx) /\ntx<=2^32/\ (0<ntx ->w2n scratch+32<=w2n txs) /\w2n txs+16*ntx<=w2n hp/\Yc8M mem txs ntx.
Lemma Yc96 {F}(s t:state 64 F)hp scratch pl off:w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->off+8<=136 ->Yc8L s t hp scratch ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w.
Proof. intros Low Gap Off Frame;assert(A:w2n(pl+n2w off)%w=w2n pl+off)by(apply Yo;pose proof(w2n_lt hp);lia);apply Frame;[lia|right;lia]. Qed.
Theorem Yc97 {F}(s t:state 64 F)hp pl out scratch ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Yc95(memory s)pl hp scratch ->evaluate(payload_hash_body,s)=(Some(panSem.Return ret),t) ->Yc6W s t hp scratch out.
Proof.
intros M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Yc93 s t hp pl out scratch extra ret M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&t1&At&Body&End&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc96 s b hp scratch pl)as Cell1.
destruct(Yc8l s b t1 hp pl out txs ntx scratch ret M Floor Sc At Ch Ob Pb ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)Safe TLow TFit ltac:(destruct(N.eq_dec ntx 0)as[->|Pos];[intros j J;lia|exact(Yc8R s b hp scratch ntx txs(TLow ltac:(lia))TFit Sizes W1)])TCap ChFit Body)as(c&t2&roots&Next&Withdraw&End2&Hr&Range&Cc&Oc&Pc&Mark&W2).
assert(Wc:Yc8L s c hp scratch)by(intros a Old Sep;exact(eq_trans(W2 a Old Sep)(W1 a Old Sep))).
destruct(Yc8t s c t2 roots hp pl out scratch nwd ret M Floor Sc Next Hr Range Cc Pc Oc Mark ltac:(rewrite(Yc96 s c hp scratch pl 56 Low Gap ltac:(lia)Wc);exact WCount)WCap Safe ChFit Withdraw)as(u&fin&Here&Tail&End3&Cu&Pu&Ou&W3).
assert(Wu:Yc8L s u hp scratch)by(intros a Old Sep;exact(eq_trans(W3 a Old Sep)(Wc a Old Sep))).
pose proof(Yc91 s u fin hp pl out scratch bal ret M Floor Sc Here Cu Pu Ou Gap ChFit Safe Room ltac:(rewrite(Yc96 s u hp scratch pl 72 Low Gap ltac:(lia)Wu);exact BCount)BCap Tail)as Last.
intros a Old Sep D;rewrite End,End2,End3,(Last a Old Sep D);exact(Wu a Old Sep).
Qed.
End QaIv.
Module QaIw.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav Qaq QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS Qdc QaM QdV QaX Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfR QaS Qac QaP QeZ QaZ Qh4 Qaa QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd Qpa Qfj QaHf QaHu Qc7 QdV QaHv QaHx QaHy QaI4 QaHl QaHg QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg.
Definition Yc98 p:=invokes_name(strlit "htr_plist_chunks")p||invokes_name(strlit "htr_requests")p||Yc5E p.
Example payload_digest_writers:forallb(YaF Yc98 Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc99 {F}(start:state 64 F)ch scratch:mapped start ->Yn start ch ->w2n ch<=w2n Yy ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->forall p st,reached YUd start p st ->Yc98 p=true ->YaK(w2n ch)(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Proof.
intros M H Hi Sc p st Path Mark;split.
- refine(YnQ YUd start _(proj1 M)_ Yc98 payload_digest_writers eq_refl eq_refl _ p st Path Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)YUd start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
+exists ch;split;[exact H|lia].
- destruct length_path_checks as(_&Keys&_);rewrite(proj2(Yai _ _ Keys YUd start p st(proj1 M)eq_refl Path));exact Sc.
Qed.
Theorem Yc9A {F}(start s t:state 64 F)ch si rq out scratch n ret:mapped start ->Yn start ch ->w2n ch<=w2n Yy ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->reached YUd start Yc7v s ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->Ya s(strlit "out")out ->w2n scratch+32<=w2n si ->w2n scratch+32<=w2n rq ->w2n si+40<=w2n ch ->w2n rq+80<=w2n ch ->w2n ch+128<=dimword 64 ->w2n out+32<=dimword 64 ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->memory s(si+n2w 32)%w=panSem.Word rq ->Yc7F(memory s)rq ->evaluate(Yc7v,s)=(Some(panSem.Return ret),t) ->Yc6W s t ch scratch out.
Proof.
intros M Hp Hlim Sc Site Si Ch Out Ss Sr SiFit RqFit ChFit Safe Count Cap Ptr Table E.
destruct(YaE Yc7s _ _ _ _ eq_refl E)as(u&V&Rest).
destruct(YaE Yc7t _ _ _ _ eq_refl Rest)as(b&Copy&End).
destruct(YaE Yc7u _ _ _ _ eq_refl End)as(y&Hash&Merge).
destruct(YaE Yc5O _ _ _ _ eq_refl Merge)as(z&Root&Tail).
destruct(YaE Yc5P _ _ _ _ eq_refl Tail)as(last&Release&Done).
assert(Av:reached YUd start Yc7s s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Au:reached YUd start(Seq Yc7t(Seq Yc7u Yc5Q))u)by(eapply reached_child;[exact Site|apply seq_right_run;exact V]).
assert(Ab:reached YUd start(Seq Yc7u Yc5Q)b)by(eapply reached_child;[exact Au|apply seq_right_run;exact Copy]).
assert(Ah:reached YUd start Yc7u b)by(eapply reached_child;[exact Ab|apply seq_left_run]).
assert(Ar:reached YUd start Yc5O y)by(eapply reached_child;[eapply reached_child;[exact Ab|apply seq_right_run;exact Hash]|apply seq_left_run]).
pose proof(Yc99 start ch scratch M Hp Hlim Sc)as Obs.
destruct(Obs _ _ Av eq_refl)as((hv&Hv&Lv&HighV) &Sv);destruct(Obs _ _ Ah eq_refl)as((hh&Hh&Lh&HighH) &Sh);destruct(Obs _ _ Ar eq_refl)as((hr&Hr&Lr&HighR) &_).
pose proof(Yc7y s u si ch hv scratch n(path_mapped _ _ _ _ M Av)Hv HighV Sv Si Ch Count Cap ltac:(lia)ChFit V)as Fv.
assert(Slots:forall off,off<=96 ->w2n(ch+n2w off)%w=w2n ch+off)by(intros;apply Yo;lia).
assert(S32:w2n(si+n2w 32)%w=w2n si+32)by(apply Yo;lia).
pose proof(proj1(YyI _ _ _ _ V))as Lu;pose proof(proj1(YyI _ _ _ _ Copy))as Lb;pose proof(proj1(YyI _ _ _ _ Hash))as Ly.
assert(Chu:Ya u(strlit "ch")ch)by(unfold Ya;rewrite Lu;exact Ch).
pose proof(QeZ.copy_call_range u b(Yc7r 64)(Yc7q 24)(panLang.Const(n2w 32)) (ch+n2w 64)%w 32(YJ _ _(proj1 M)_ _ Au)(Ybg _ _ _ _ Chu)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite Slots by lia;lia)Copy)as Fc.
assert(Tu:Yc7F(memory u)rq)by(eapply(Yc7p s u hv scratch(ch+n2w 32)%w rq Table Sr);[lia|left;rewrite Slots by lia;lia|exact Fv]).
assert(Tb:Yc7F(memory b)rq).
{ apply(Yc7o _ _ _ Tu);intros off Sel;assert(K:off+8<=80)by(destruct Sel as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
apply Fc;left;rewrite Slots by lia;rewrite Yo;lia. }
assert(Pb:memory b(si+n2w 32)%w=panSem.Word rq).
{ rewrite(Fc(si+n2w 32)%w ltac:(left;rewrite Slots by lia;lia)),(Fv(si+n2w 32)%w ltac:(lia)ltac:(right;lia)ltac:(left;rewrite Slots by lia;lia));exact Ptr. }
pose proof(Yc7z b y si ch hh rq scratch(path_mapped _ _ _ _ M Ah)Hh HighH Sh ltac:(unfold Ya;rewrite Lb,Lu;exact Si)ltac:(unfold Ya;rewrite Lb;exact Chu)Pb Sr ltac:(lia)ChFit Tb Hash)as Fh.
assert(Oy:Ya y(strlit "out")out)by(unfold Ya;rewrite Ly,Lb,Lu;exact Out).
pose proof(Yc5F y z(loc "ch")(panLang.Const(n2w 4))(panLang.Const(n2w 4))(loc "out")hr out 4(YJ _ _(proj1 M)_ _ Ar)Hr HighR Oy eq_refl ltac:(change(4<=288230376151711744);lia)Safe Root)as Fr.
intros a Old Sep Outside;rewrite(Yp5 _ _ _ Done);change(memory last a=memory s a);rewrite(Yc5R z last(eq_trans(evaluate_code_invariant _ _ _ _ Root)(YJ _ _(proj1 M)_ _ Ar))Release).
rewrite(Fr a ltac:(lia)Outside),(Fh a ltac:(lia)Sep ltac:(left;rewrite Slots by lia;lia)),(Fc a ltac:(left;rewrite Slots by lia;lia)).
exact(Fv a ltac:(lia)Sep ltac:(left;rewrite Slots by lia;lia)).
Qed.
End QaIw.
Module QaIx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QaI Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaI QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z.
Definition Yc9B:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "first");Cmp Lower(loc "len")(loc "o");Cmp Lower(loc "o")(loc "prev")]).
Lemma Yc9C {F}(s t:state 64 F)curr first len prev:code s=Yi ->Ya s(strlit "o")curr ->Ya s(strlit "first")first ->Ya s(strlit "len")len ->Ya s(strlit "prev")prev ->evaluate(YbyQ,s)=(None,t) ->w2n prev<=w2n curr<=w2n len/\t=s.
Proof.
intros C O A L P E;destruct(YOO s t Yc9B(n2w 23)C E)as(G& ->);split;[|reflexivity].
cbn[Yc9B loc eval extra.OPT_MMAP]in G;rewrite O,A,L,P in G;cbn[asm.word_cmp ValWord]in G;rewrite !word_lo_w2n in G.
destruct(N.ltb_spec(w2n curr)(w2n first)),(N.ltb_spec(w2n len)(w2n curr)),(N.ltb_spec(w2n curr)(w2n prev));try discriminate G;lia.
Qed.
Lemma Yc9D arr j:((arr-n2w 8)+n2w((j+1)*16))%w=YmO arr j.
Proof. unfold YmO;rewrite<-!word_add_n2w,<-!word_mul_n2w;stack_removeProof.wring. Qed.
Lemma Yc9E {F}(s t:state 64 F)key high low arr j hi lo:Ya s(strlit "arr")arr ->Ya s key(n2w(j+1)) ->Ya s(strlit high)hi ->Ya s(strlit low)lo ->w2n lo<=w2n hi ->evaluate(panLang.Store(YbyH key)(Op Sub[loc high;loc low]),s)=(None,t) ->memory t(YmO arr j)=panSem.Word(n2w(w2n hi-w2n lo)) /\ forall x,x<>YmO arr j ->memory t x=memory s x.
Proof.
intros A I H L Mono E;pose proof(YbyI s key arr(j+1)A I)as Addr;rewrite Yc9D in Addr.
assert(V:eval s(Op Sub[loc high;loc low])=Some(ValWord(hi-lo)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite H,L;reflexivity).
destruct(YbQ _ _ _ _ _ _ Addr V E)as(_&W&Frame);split;[rewrite<- (word_sub_w2n hi lo ltac:(apply WORD_LS;exact Mono)),n2w_w2n;exact W|exact Frame].
Qed.
Lemma Yc9F {F}(s:state 64 F)j:j<1073741824 ->Ya s(strlit "i")(n2w(j+1)) ->eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1)).
Proof.
intros Small I;cbn[eval loc];rewrite I;cbn[asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64))with 0%Z;unfold Zs;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808(j+1));[lia|];destruct(Z.ltb_spec 0(Z.of_N(j+1)));[reflexivity|lia].
Qed.
Lemma Yc9G {F}(s t:state 64 F)arr j prev curr(len:word 64):Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->w2n prev<=w2n curr<=w2n len ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->Yc8M(memory s)arr(j-1) ->evaluate(YbyO,s)=(None,t) ->Yc8M(memory t)arr j.
Proof.
intros A I O P Bounds Cap Small Fit Old E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia).
rewrite J in I;unfold YbyO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc9F s k ltac:(lia)I)in E.
change(evaluate(YbyN,s)=(None,t))in E.
destruct(Yc9E s t(strlit "i") "o" "prev" arr k curr prev A I O P(proj1 Bounds)E)as(W&Frame).
intros h H;destruct(N.eq_dec h k)as[->|Ne];[exists(w2n curr-w2n prev);split;[lia|exact W]|].
destruct(Old h ltac:(lia))as(b&B&Read);exists b;split;[exact B|rewrite Frame;[exact Read|]].
intro Eq;apply(f_equal w2n)in Eq;unfold YmO in Eq;rewrite !Yo in Eq by lia;lia.
Qed.
End QaIx.
Module QaIy.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QaO Qa3 Qa6 Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QaN QaI Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QhC QaP QaZ Qaa QU QbB.
Import asm.
Import QaB QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import QhC Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QhC QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV Qmc QaI QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z QaIx.
Theorem Yc9H {F}(s t:state 64 F)arr p len first prev j:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->Yc8M(memory s)arr(j-1) ->evaluate(split_row,s)=(None,t) ->Yc8M(memory t)arr j/\exists curr,Ya t(strlit "prev")curr/\w2n curr<=w2n len.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite YbyS in E.
destruct(YdW _ _ _ _ _ _ E)as(v&last&Read&Body& ->);destruct(Yxx _ _ _ _ Read)as(curr& ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in*.
assert(O:Ya b(strlit "o")curr)by apply YaT.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yat;congruence).
destruct(Ya2 _ _ _ _ Body)as(u&Check&Next).
destruct(Yc9C b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L) (K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range&Same);subst u.
destruct(Ya2 _ _ _ _ Next)as(z&Maybe&Rest).
pose proof(Yc9G b z arr j prev curr len(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O(K(strlit "prev")_ ltac:(discriminate)Pr)Range Cap Limit ltac:(lia)Old Maybe)as Sizes.
assert(Kept:forall key w,QaO.framed key YbyO=true ->Ya b key w ->Ya z key w)by(intros key w Test V;unfold Ya;rewrite(QaO.Ybf _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya2 _ _ _ _ Rest)as(y&Ptr&Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(YuZ z(strlit "arr")(strlit "i")arr(n2w j)16(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbQ _ _ _ _ _ _ Addr(Y29 z "p" "o" p curr Pz Oz)Ptr)as(_&_&Frame).
destruct(Ya2 _ _ _ _ Bumps)as(f&Prev&Inc);destruct(YcZ _ _ _ _ Prev)as(pv&V& ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybm _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as<-.
destruct(YcZ _ _ _ _ Inc)as(iv&_& ->);split.
- intros k B;destruct(Sizes k B)as(n&Nc&Cell);exists n;split;[exact Nc|];change(memory y(YmO arr k)=panSem.Word(n2w n)).
rewrite Frame;[exact Cell|];intro Eq;apply(f_equal w2n)in Eq;unfold YmO,YgU in Eq;rewrite word_mul_n2w,!Yo in Eq by lia;lia.
- exists curr;split;[apply Ycy;[discriminate|apply Yat;[discriminate|apply YaT]]|lia].
Qed.
End QaIy.
Module QaIz.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QaO Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qdx Q1Z Q09 QdO Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm Qdx QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z QaIx QaIy.
Lemma Yc9I {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->j<=n ->n<1073741824 ->eval s YN2=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I N Le Small;cbn[YN2 loc eval];rewrite I,N;cbn[ValWord asm.word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Yc9J {F} arr p len first n:forall(s t:state 64 F)j prev,code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->Yc8M(memory s)arr(j-1) ->evaluate(While YN2 split_row,s)=(None,t) ->Yc8M(memory t)arr(n-1) /\exists last,Ya t(strlit "prev")last/\(0<n ->w2n last<=w2n len).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc9I s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as<-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfF split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(Yc9H(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Row)as(Sizes&last&Prev&Last).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaO.framed key split_row=true ->Ya s key w ->Ya u key w)by(intros key w Good V;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(Yhx(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C) (K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit(fun _=>Last)ltac:(replace(j+1-1)with j by lia;exact Sizes)E).
Qed.
End QaIz.
Module QaJ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QaO Qa3 Qa6 Qam Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QaN Qa1 Qhz QtJ Qoa Qbe QaA Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdO QfR QaP Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 QdO Q4e Qa1 QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaA QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z QaIx QaIy QaIz QaGL.
Definition YRd arr n:=panSem.RStruct[ValWord arr;ValWord(n2w n:word 64)].
Theorem Yc9K {F}(s t:state 64 F)arr p len first n ret:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(YbyM,s)=(Some(panSem.Return ret),t) ->ret=YRd arr n/\Yc8M(memory t)arr n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite YbyZ in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &Init& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v&fin&Read&Body& ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yat;[discriminate|exact Fst]).
rewrite V in Read;injection Read as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)by(intros;unfold b;apply Yat;[congruence|apply Yat;congruence]).
destruct(QaA.YdA(While YN2 split_row)_ _ _ _(fun st fin r X=>YfF(While YN2 split_row)eq_refl st fin _ X)Body)as(u&Loop&Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaT]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence||discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence||discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence||discriminate).
destruct(Yc9J arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaT)ltac:(lia)Small Cap Fit ltac:(lia)ltac:(intros j B;lia)Loop)as(Sizes&last&Prev&Bound).
assert(Ku:forall key w,QaO.framed key(While YN2 split_row)=true ->Ya b key w ->Ya u key w)by(intros key w Good H;unfold Ya;rewrite(QaO.Ybf _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcV _ _ _ _ _ _ Tail)as(y&Put&End).
pose proof(proj1(Ybm _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[YbyY evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|];change(Yc8M(memory y)arr n);destruct(N.eq_dec n 0)as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu.
destruct(Yc9E u y(strlit "count") "len" "prev" arr k len last Au Nu Lu Prev(Bound ltac:(lia))Put)as(W&Frame).
intros j J;destruct(N.eq_dec j k)as[->|Ne];[exists(w2n len-w2n last);split;[lia|exact W]|].
destruct(Sizes j ltac:(lia))as(bytes&SmallB&Read);exists bytes;split;[exact SmallB|rewrite Frame;[exact Read|]].
intro D;apply(f_equal w2n)in D;unfold YmO in D;rewrite !Yo in D by lia;lia.
Qed.
End QaJ0.
Module QaJ1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q28 Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Theorem Yc9L {F}(s t:state 64 F)hp p len first n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->evaluate(YbyD,s)=(Some(panSem.Return ret),t) ->ret=YRd hp n/\Yc8M(memory t)hp n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdX en z _ val(proj1 M)eq_refl Run)as(arr&Ptr&Room&Limit& -> &_&Gl)end.
change(Yn s arr)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yab hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end;pose proof(YI _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact V).
pose proof(w2n_lt(Yab hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(Yc9K b fin hp p len first n ret C(YaT _ _ _) (K(strlit "p")_ ltac:(discriminate)P) (K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer&Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yab hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@YuO F(strlit "heap_ptr")4)YbyM eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaJ1.
Module QaJ2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaD QaS Qa1 Qhz QtJ Qoa Qbe Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QaZ QU.
Import asm.
Import QwZ QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q28 Q1Z Q09 Q4e Qa1 QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Import QaJ1.
Import ast.
Definition Yc9M(p:prog 64):=match p with Seq q _=>q|_=>panLang.Skip end.
Definition Yc9N:=panLang.Shift Lsr(loc "first")(panLang.Const(n2w 2)):exp 64.
Lemma Yc9O {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YWl,s)=(Some(panSem.Return ret),t) ->exists n,n<1073741824/\ret=YRd hp n/\Yc8M(memory t)hp n/\YaK(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaE(Yc9M YWl)Yby9 _ _ _ eq_refl E)as(u&Low&Decl).
destruct(YOO s u _(n2w 20)(proj1 M)Low)as(_& ->).
destruct(returned_decl(strlit "first")One YbyA YbyB _ _ _ Decl)as(v&z&R&Body& ->).
destruct(installed_split_first F s v R)as(first& -> &FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in*.
destruct(YaE(Yc9M YbyB) (Dec(strlit "count")One Yc9N YbyC)_ _ _ eq_refl Body)as(w&Checked&Counted).
destruct(YOO b w _(n2w 21)(proj1 M)Checked)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v&fin&Count&More& ->).
assert(Fb:Ya b(strlit "first")first)by apply YaT.
cbn[Yc9N loc eval]in Count;rewrite Fb in Count;injection Count as<-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in*.
destruct(YaE(Yc9M YbyC)YbyD _ _ _ eq_refl More)as(y&Lim&Alloc).
destruct(YOO c y _(n2w 22)(proj1 M)Lim)as(_& ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yat;[congruence|apply Yat;congruence]).
exists(w2n cnt);split;[exact Small|];exact(Yc9L c fin hp p len first(w2n cnt)ret M H Hi(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)ltac:(apply Yat;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaT)Small Cap Alloc).
Qed.
Theorem Yc9P {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(Yby8,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=YRd arr n/\n<1073741824/\Yc8M(memory t)arr n/\(0<n ->arr=hp) /\YaK(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq Ybyc YWl,s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn Ybyc s)in E;change Ybyc with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with|(None,u)=>evaluate(YWl,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(YWl,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(Yc9O s t hp p len ret M H Hi P L Cap E)as(n&Small&Answer&Sizes&Heap).
exists hp,n;auto.
Qed.
End QaJ2.
Module QaJ3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qax Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa Qh7 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaS QaP QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q28 Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Import QaJ1.
Import ast.
Import QaJ2 QaGQ.
Definition Yc9Q:=match Ybyv with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yc9R:exp 64:=Op Add[loc "p";loc "o_txs"].
Definition Yc9S:exp 64:=Op Sub[loc "o_wd";loc "o_txs"].
Example payload_split_instruction:Ybyv=DecCall(strlit "txs")(Comb[One;One])(strlit "ssz_split_var_list") [Yc9R;Yc9S;panLang.Const(n2w 9223372036854775807)]Yc9Q.
Proof. reflexivity. Qed.
Lemma Yc9T(a l lim:word 64)pc ls rt:lookup_code Yi(strlit "ssz_split_var_list")[ValWord a;ValWord l;ValWord lim]=Some(pc,(ls,rt)) ->pc=Yby8/\ ls=(FEMPTY|+ (strlit "p",ValWord a) |+ (strlit "len",ValWord l) |+ (strlit "lim",ValWord lim)).
Proof. assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Yby8,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Theorem Yc9U {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->w2n lo<=w2n hi ->w2n hi<=2^32 ->evaluate(Ybyv,s)=(Some(panSem.Return out),t) ->exists arr n(b last:state 64 F),n<1073741824/\Yc8M(memory b)arr n/\(0<n ->arr=hp) /\ YaK(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(YRd arr n) /\ (forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b/\ (forall start,mapped start ->reached QG.entry_call start Ybyv s ->8<=w2n hp ->YbyJ s b hp) /\ evaluate(Yc9Q,b)=(Some(panSem.Return out),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap E;rewrite payload_split_instruction in E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yc9R;Yc9S;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yc9R Yc9S loc eval]in Args;rewrite P,L,U in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Yc9T _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yc9P en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B Call)as(arr&n& -> &Small&Sizes&Where&Heap)end.
lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YI _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start Yby8 st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);exact(Ybye start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
End QaJ3.
Module QaJ4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qam Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QaN QaI Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR QaP Qaa QU.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Qaa Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 QaH4 QaH8 QaH5 QaHb QaHe Qgs QaHc QaHd QaHf QaHu Qc7 QaHv QaHx QaHy QaI4 QaHl QaHh QaHj QaHs QaI8 QaI1 QaI3 QaHw QaI7 QaI9 QaIA QaIB QaIC QaID QaIE QaHm QaIG QaIH QaIJ QaII QaIK QaIN QZJ QaGS QaGT QaGU.
Import QaIP QaIQ QaGV QaI QaIO QaIR QaIS QaIT QaIU QaIV QaGk QaIW QaGg QaIX QaIY QaII QaIa QaIb QaIc QaId QaIe QaIf QaIJ QaIg QaI9 QaIh QaIi QaIj QaIF QaIE QaIk QaID QgX QaIl QaIm QaIn QaIo QaIp QaIq QaIr QaIs QaIt QaIu QaIv QaIw Qgn Q09 Q1Z QaIx QaIy QaIz QaGL.
Import QaJ0 ProtectedGlobal.
Import QaJ1.
Import ast.
Import QaJ2 QaGQ QaJ3.
Definition Yc9V:=match Yc9Q with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem Yc9W {F}(s t:state 64 F)pl arr n out:Ya s(strlit "pl")pl ->FLOOKUP(locals s)(strlit "txs")=Some(YRd arr n) ->w2n pl+136<dimword 64 -> (0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->Yc8M(memory s)arr n ->evaluate(Yc9Q,s)=(Some(panSem.Return out),t) ->exists u,memory u(pl+n2w 32)%w=panSem.Word arr/\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\Yc8M(memory u)arr n/\ (forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s/\globals u=globals s/\ evaluate(Yc9V,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(YcV _ _ _ _ _ _ E)as(b&Put&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(u&Save&End).
destruct(Ybm _ _ _ _ Put)as(Lb&Gb);destruct(Ybm _ _ _ _ Save)as(Lu&Gu).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr))by(cbn[eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n)))by(cbn[eval loc];rewrite Lb,Tx;reflexivity).
destruct(YbQ s b _ _ _ _(Ybg s(strlit "pl")pl(n2w 32)P)F0 Put)as(_&W0&R0).
destruct(YbQ b u _ _ _ _(Ybg b(strlit "pl")pl(n2w 40)Pb)F1 Save)as(_&W1&R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a)by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
intros j J;destruct(Sizes j J)as(bytes&Bound&V);exists bytes;split;[exact Bound|rewrite Frame;[exact V| |]];intro Eq;apply(f_equal w2n)in Eq;unfold YmO in Eq;rewrite !Yo in Eq by lia;specialize(Apart ltac:(lia));lia.
Qed.
End QaJ4.
Module QaJ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM Qgn Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA QaIQ QaGV QhC Qa00.
Theorem Yc9X {F}(s t:state 64 F)offs len extra tx wd bal ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")(n2w 540) ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w 4) ->memory s(YgU offs(n2w 0)8)=panSem.Word extra ->memory s(YgU offs(n2w 1)8)=panSem.Word tx ->memory s(YgU offs(n2w 2)8)=panSem.Word wd ->memory s(YgU offs(n2w 3)8)=panSem.Word bal ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->w2n extra<=w2n tx/\w2n tx<=w2n wd/\w2n wd<=w2n bal/\w2n bal<=w2n len.
Proof.
intros C O X L Count E0 E1 E2 E3 E.
assert(Next:forall k a b,k+1<4 ->memory s(YgU offs(n2w k)8)=panSem.Word a ->memory s(YgU offs(n2w(k+1))8)=panSem.Word b ->w2n a<=w2n b).
{ intros k a b K A B;destruct(Yc6o s t offs(n2w 540)len 4 k ret C O X L Count K ltac:(lia)E)as(x&y&Rx&Ry&Bound);rewrite A in Rx;rewrite B in Ry;congruence. }
destruct(Ybz9 s t offs(n2w 540)len 4 3 ret C O X L Count ltac:(lia)ltac:(lia)E)as(last&Read&Range).
rewrite E3 in Read;injection Read as<-;split;[exact(Next 0 extra tx ltac:(lia)E0 E1)|];split;[exact(Next 1 tx wd ltac:(lia)E1 E2)|];split;[exact(Next 2 wd bal ltac:(lia)E2 E3)|lia].
Qed.
Definition Yc9Y:prog 64:=panLang.Call(Some(None,None))(strlit "ssz_check_offsets") [Var Global(strlit "ssz_offs");panLang.Const(n2w 4);panLang.Const(n2w 540);loc "len"].
Lemma Yc9Z(scratch len:word 64)pc ls rt:lookup_code Yi(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 4);ValWord(n2w 540);ValWord len]=Some(pc,(ls,rt)) ->pc=offsets/\ls=(FEMPTY|+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 4)) |+ (strlit "fixed",ValWord(n2w 540)) |+ (strlit "len",ValWord len)).
Proof.
assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate].
Qed.
Theorem Yc9a {F}(s t:state 64 F)scratch len extra tx wd bal:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "len")len ->memory s(YgU scratch(n2w 0)8)=panSem.Word extra ->memory s(YgU scratch(n2w 1)8)=panSem.Word tx ->memory s(YgU scratch(n2w 2)8)=panSem.Word wd ->memory s(YgU scratch(n2w 3)8)=panSem.Word bal ->evaluate(Yc9Y,s)=(None,t) ->w2n extra<=w2n tx/\w2n tx<=w2n wd/\w2n wd<=w2n bal/\w2n bal<=w2n len.
Proof.
intros C G L E0 E1 E2 E3 Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite L,G in Args;injection Args as<-.
rewrite C in Look;destruct(Yc9Z _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(Yc9X en z scratch len extra tx wd bal rv C eq_refl eq_refl eq_refl eq_refl E0 E1 E2 E3 Body)end.
Qed.
End QaJ5.
Module QaJ6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa QaM Qgn QaN Qdc QaI Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGN QaJ5 QaIU QJ.
Fixpoint store_payload_offsets off(keys:list string)(tail:prog 64):prog 64:=match keys with[]=>tail|k::ks=>Seq(panLang.Store(scratch_field off)(loc k))(store_payload_offsets(off+8)ks tail)end.
Fixpoint scratch_values(mem:word 64->word_lab 64)(scratch:word 64)(off:N)(values:list(word 64)):Prop:=match values with[]=>True|x::xs=>mem(scratch+n2w off)%w=panSem.Word x/\scratch_values mem scratch(off+8)xs end.
Lemma Yc9b {F} keys:forall off tail(s t:state 64 F)scratch(v:string->word 64)ret,FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) -> (forall k,In k keys ->Ya s(strlit k)(v k)) ->w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->exists u,locals u=locals s/\globals u=globals s/\scratch_values(memory u)scratch off(map v keys) /\ (forall a,w2n a<w2n scratch+off ->memory u a=memory s a) /\ (forall root start,reached root start(store_payload_offsets off keys tail)s ->reached root start tail u) /\ evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(YcV _ _ _ _ _ _ E)as(b&Put&Run).
destruct(YbQ s b _(loc k)_(v k) (Yc74 s scratch off G)(L k(or_introl eq_refl))Put)as(_&W&Other).
destruct(Ybm _ _ _ _ Put)as(Loc&Gl).
cbn[List.length]in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G)ltac:(intros key K;unfold Ya;rewrite Loc;apply L;right;exact K)ltac:(lia)Run)as(u&Lu&Gu&Fields&Prev&Site&Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off)by(apply Yo;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by lia;exact W|exact Fields]|].
split;[intros a B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n)in Eq;lia|].
split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body].
Qed.
Definition Yc9c:=["o_extra";"o_txs";"o_wd";"o_bal"].
Definition Yc9d:=match Ybyg with Seq _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _ q))))=>q|_=>panLang.Skip end.
Definition Yc9e:=match Yc9d with Seq _(Seq _(Seq _(Seq _(Seq _ q))))=>q|_=>panLang.Skip end.
Example installed_offset_writes:Yc9d=store_payload_offsets 0 Yc9c(Seq Yc9Y Yc9e).
Proof. reflexivity. Qed.
End QaJ6.
Module QaJ7.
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
Import QN QT QU QaM Qdc QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGY Qa00 QaIQ QaGV QaA.
Lemma Yc9f(scratch len:word 64)pc ls rt:lookup_code Yi(strlit "ssz_check_offsets")[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord len]=Some(pc,(ls,rt)) ->pc=offsets/\ls=(FEMPTY|+ (strlit "offs",ValWord scratch) |+ (strlit "n",ValWord(n2w 3)) |+ (strlit "fixed",ValWord(n2w 44)) |+ (strlit "len",ValWord len)).
Proof. assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_&&_)%bool;[intros[= <- <- <-];auto|discriminate]. Qed.
Lemma Yc9g {F}(s t:state 64 F)scratch lo vh rq len:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "nlen")len ->memory s(scratch+n2w 0)%w=panSem.Word lo ->memory s(scratch+n2w 8)%w=panSem.Word vh ->memory s(scratch+n2w 16)%w=panSem.Word rq ->evaluate(YbzH,s)=(None,t) ->w2n lo<=w2n vh/\w2n vh<=w2n rq/\w2n rq<=w2n len.
Proof.
intros C G L E0 E1 E2 E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,G in Args;injection Args as<-.
rewrite C in Look;destruct(Yc9f _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Yc6o entry z scratch(n2w 44)len 3 0 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(a&b&A&B&H).
pose proof(Yc6o entry z scratch(n2w 44)len 3 1 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(c&d&C1&D&I).
destruct(Ybz9 entry z scratch(n2w 44)len 3 2 val C eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Body)as(e&J&End).
change(memory s(scratch+n2w 0)%w=panSem.Word a)in A;change(memory s(scratch+n2w 8)%w=panSem.Word b)in B;change(memory s(scratch+n2w 8)%w=panSem.Word c)in C1;change(memory s(scratch+n2w 16)%w=panSem.Word d)in D;change(memory s(scratch+n2w 16)%w=panSem.Word e)in J.
rewrite E0 in A;rewrite E1 in B,C1;rewrite E2 in D,J;injection A as<-;injection B as<-;injection C1 as<-;injection D as<-;injection J as<-;lia.
Qed.
End QaJ7.
Module QaJ8.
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
Import QN QT QU QaM QJ QQ Qbc QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJ6 QaJ7 QaGY QaGX QaD Qbc Qac QaA.
Definition Yc9h:=["o_pl";"o_vh";"o_rq"].
Lemma Yc9i:YbzE=store_payload_offsets 0 Yc9h(Seq YbzH YQH).
Proof. reflexivity. Qed.
Theorem Yc9j {F}(start s t:state 64 F)scratch lo vh rq len ret:mapped start ->reached QG.entry_call start YbzE s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")len ->evaluate(YbzE,s)=(Some(panSem.Return ret),t) ->exists b,reached QG.entry_call start YQH b/\evaluate(YQH,b)=(Some(panSem.Return ret),t) /\ locals b=locals s/\globals b=globals s/\w2n lo<=w2n vh/\w2n vh<=w2n rq/\w2n rq<=w2n len.
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite Yc9i in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl")then lo else if bool_decide(k="o_vh")then vh else rq).
assert(V:forall k,In k Yc9h ->Ya s(strlit k)(v k))by(intros k[<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(Yc9b Yc9h 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia)E)as(c&Lc&Gc& (E0&E1&E2&_) &_&Path&Run).
destruct(YaE YbzH YQH _ _ _ eq_refl Run)as(b&Check&Body).
pose proof(Path _ _ Site)as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc))as C.
assert(R:reached QG.entry_call start YQH b)by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc9g c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc)ltac:(unfold Ya;rewrite Lc;exact Len)E0 E1 E2 Check)as(A&B&D).
pose proof(YdD _(Yb3 5)YbzH eq_refl c b _ C Check)as Clean.
assert(Lb:locals b=locals c)by(destruct(YbM _ _ _ _ _ Check Logic.I)as(? & ? & ? & ? & ? & ? &_&_&_&_& ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|auto].
Qed.
End QaJ8.
Module QaJ9.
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
Import QN QT QU Qaa QaM QJ QQ Qad QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGa QaM Qgn Qac Qad Qae Qaa QgW QgV QsC.
Import GasLimit.
Import alignment.
Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHD Qah Qke QTX QaHC QfS QaHY QaHZ Qad Qac.
Definition Yc9k input(start final:state 64 HostMemory)base scratch:=let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yab si(n2w 96)in let np:=(base+n2w 18)%w in exists b z n ret,reached QG.entry_call start YXo b/\ evaluate(YXo,b)=(Some(panSem.Return ret),z) /\memory final=memory z/\ Ya b(strlit "np")np/\Ya b(strlit "nlen")n/\Ya b(strlit "si")si/\ FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn b pl/\ w2n np+w2n n<=w2n si/\w2n scratch+32<=w2n np/\w2n si+96<=w2n pl/\w2n pl<=w2n Yy/\ YaC0 b np input 18(w2n n).
Theorem Yc9l input(start final:state 64 HostMemory)base scratch:mapped start ->Yc1T input start final base scratch ->YTk input=62/\Yc9k input start final base scratch.
Proof.
intros M(en&last&ret&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
set(n:=n2w(LENGTH input):word 64)in*;change(YyM input)with(w2n n)in*.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite<- (n2w_w2n n)at 1;apply Yo;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yc1V input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)as(First&outer&R1&E1&G1&P1&N1&Fit1&Cells1).
destruct(Yc3M start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn in*;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)as(alloc&done1&wit&R2&E2&M1&G2&P2&O&W&Fit2&Cells2).
destruct(Yc3O start alloc done1 scratch(base+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn in*;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)as(b&done2&R3&E3&M2&G3&SiRoom&Hi&Si&Np&Nlen&Min&Cells3).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yo;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaC0 b(base+n2w 18)%w input(Y4G input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yo;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j/\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j/\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yo;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(Yc3P input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3 ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yn;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
Theorem Yc9m input(start final:state 64 HostMemory)base scratch:mapped start ->Yc1T input start final base scratch ->YTk input=62.
Proof. intros M View;exact(proj1(Yc9l input start final base scratch M View)). Qed.
Local Opaque guestAst evaluate_decls Yc1T.
Theorem Yc9n input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yga s ->evaluate(Yga,s)=(None,t) ->YTk input=62.
Proof.
intros D At Run;destruct(Yc1a input ctxt s0 k s t D At Run)as(base&scratch&_&Bytes).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(Yc9m input(set_clock k s0)t base scratch M Bytes).
Qed.
End QaJ9.
Module QyN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfR Qac QaP.
Import asm.
Import QwZ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGJ Qa6m.
Import Q1Z Q09 Q4e QaGN QZJ Qgn QaGO QaGP QaGM QaGR QaGW QaGX QaGY QaGZ QaGb QaGa QaGc QaGd QaGS.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q0F QaGy QaGu QaGz QJP QaH0 QaH2 QaH3 Qke QaH4 QaH8 QaH5 Qah Qbp Qgs QTX QgW QfS.
Definition attempt_mark(p:prog 64):=match p with|Dec k _ _(Seq panLang.Skip(DecCall _ _ f _ _))=>bool_decide(k=strlit "pl") &&bool_decide(f=strlit "validate_headers") |_=>false end.
Example attempt_mark_body:attempt_mark(Yh guestFn_run_attempt)=true.
Proof. reflexivity. Qed.
Example attempt_excluded_callers:forallb(YaF attempt_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yc9o(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->attempt_mark p=true ->exists d c,reached root start Yga d/\evaluate(Yga,d)=(None,c) /\reached YnX c p u.
Lemma Yc9p a b:excludes_site attempt_mark outside_array_callers a=true ->Yc9o b ->Yc9o(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ attempt_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yc9q k sh e b:attempt_mark(Dec k sh e b)=false ->Yc9o b ->Yc9o(Dec k sh e b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yc9r k sh args b:attempt_mark(DecCall k sh(strlit "alloc")args b)=false ->Yc9o b ->Yc9o(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ attempt_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yc9s:Yc9o(Seq Yga YnX).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ attempt_excluded_callers Yga _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem Yc9t:Yc9o(Yh guestFn_main).
Proof. repeat first[exact Yc9s|apply Yc9p;[reflexivity|]|apply Yc9r;[reflexivity|]|apply Yc9q;[reflexivity|]]. Qed.
Import QaJ9 QgV.
Definition Yc9u input:= (Y4G input=? 18) && (YTk input=? 62) && (YyM input<=? 134217712).
Theorem Yc9v input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_run_attempt)u ->Yc9u input=true.
Proof.
intros D Path;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Yc9t HostMemory _ start _ u _ M Site Tail attempt_mark_body)as(d&c&At&Run&Suffix).
unfold Yc9u;apply andb_true_iff;split.
- apply andb_true_iff;split;apply N.eqb_eq;[exact(Yc1b input ctxt s0 k d c D At Run)|exact(Yc9n input ctxt s0 k d c D At Run)].
- apply N.leb_le;exact(Yc1c input ctxt s0 k d c D At Run).
Qed.
End QyN.
Module QyW.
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
Import QT QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import QJ.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qa3f QmJ Qo8 QyA.
Definition Yc9w si ph eb:=YamJ(Yc3G+si+ph+eb).
End QyW.
Module QaJA.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate.
Import Qa7a Qbt Qap Qaz Qbf Qb4 QqJ QQ QlO QpF Qh0 QbZ QEs.
Local Opaque Yi.
Lemma Yc9x {F} (s:state 64 F)n:mapped s ->Ya s(strlit "ll")(n2w n) ->n<=8 ->Ybr s YbE4(1+(5+(1+((6+161)+4)))).
Proof.
intros M Len Small;apply(Yr7 s YbE5(Seq YbE6 YbE7)5 _).
- intros r t k;exact(@Yeg F Yta Yvz YbE5 5 eq_refl s r t k M).
- intros u E;assert(Mu:mapped u)by exact(YI _ _ _ _ E M).
apply(YGr YbE6 YbE7 _ 4 u Mu);[|exact(@Yeg F Yta Yvz YbE7 4 eq_refl)].
apply(YbE9 u n Mu);[pose proof(Yp1(strlit "ll")YbE5 0 eq_refl s(n2w n)Len)as X;rewrite E in X;cbn[Yvy]in X;rewrite(proj1 WORD_ADD_0)in X;exact X|exact Small].
Qed.
Definition Yc9y:=2+(113+(1+(5+(1+((6+161)+4))))).
Lemma Yc9z {F}:@Yb7 F YE YbE3 Yc9y.
Proof.
intros s r t k M;apply(YaPY s(strlit "ll")One(strlit "rlp_be_len") [Var Local(strlit "w")]YbE4 113 _ M).
intros vs pc ls sh Args Look entry;cbn[OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "w")))as[arg|]in Args;[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look.
destruct(_&&_)%bool eqn:Accept in Look;[injection Look as<- L<-|discriminate Look].
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? Shape Tail];subst.
destruct arg as[[w]| |];try discriminate Shape.
split;[intros o u j;exact(@length_price F entry o u j M)|intros ret u Run].
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDx entry u w ret V Run)as(len& -> &Small).
apply(Yc9x _ len);[exact(YI _ entry _ _ Run M)| |exact Small].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition YcA0:=1+(10+(1+(10+Yc9y))).
Theorem YcA1 {F}:@Yb7 F YE YZe YcA0.
Proof.
intros s r t k M;apply(YGr(fst YbE2) (Seq(snd YbE2)YbE3)10 _ s M).
- intros o u j;exact(@Yeg F Yta Yvz(fst YbE2)10 eq_refl s o u j M).
- intros u o z j Mu;apply(YGr(snd YbE2)YbE3 10 _ u Mu);[|apply Yc9z].
intros res fin cost;exact(@Yeg F Yta Yvz(snd YbE2)10 eq_refl u res fin cost Mu).
Qed.
End QaJA.
Module QxZ.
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
Import QT Qbf Qap QN QbR QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw7 QuK QaJA QEs.
Definition Y2P(update digest:N)f:=if bool_decide(f=strlit "rlp_encode_word")then Some YcA0 else YanV update digest f.
Lemma YcA2 {F} root(s:state 64 F)update digest:YbY root s(Yh guestFn_mpt_set)update ->YbY root s(Yh guestFn_mpt_root)digest ->YhX root s(Y2P update digest).
Proof.
intros U R f ps p sh n D;unfold Y2P;destruct(bool_decide(f=strlit "rlp_encode_word"))eqn:K.
- apply bool_decide_spec in K;subst f;intros[= <-].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YZe,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _<- _;apply Ydy,YcA1.
- exact(YanZ _ _ _ _ U R f ps p sh n D).
Qed.
Definition YcA3 update digest:=7776239615+1944059872*(340+update)+digest.
Definition YcA4 update digest row:=normal_quote_using(YanW row) (Y2P update digest) (Yh guestFn_build_mpt_indexed).
Ltac reduce_sized_trie_calls update digest:=change(Y2P update digest(strlit "heap_mark"))with(Some 2);change(Y2P update digest(strlit "heap_release"))with(Some 5);change(Y2P update digest(strlit "rlp_encode_word"))with(Some 315);change(Y2P update digest(strlit "mpt_new"))with(Some 100);change(Y2P update digest(strlit "mpt_set"))with(Some update);change(Y2P update digest(strlit "mpt_root"))with(Some digest).
Lemma YcA5 update digest:Ydp(Y2P update digest)Yhm=Some(340+update).
Proof.
unfold Yhm,YanO,Yh,Ydp;cbn[guestFn_build_mpt_indexed body snd normal_quote_using].
reduce_sized_trie_calls update digest;cbn[YiK YnW Yyj option_map].
f_equal;repeat match goal with|-context[YE ?p]=>let n:=eval vm_compute in(YE p)in change(YE p)with n end;lia.
Qed.
Lemma YcA6 update digest:YcA4 update digest(340+update)=Some(YcA3 update digest).
Proof.
unfold YcA4,Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[YanW YiK YnW Yyj option_map].
f_equal;repeat match goal with|-context[YE ?p]=>let n:=eval vm_compute in(YE p)in change(YE p)with n end;rewrite trie_window_checked;unfold YcA3;lia.
Qed.
End QxZ.
Module QyX.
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
Import QT Qbf QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qw7 QuK QxZ.
Lemma YcA7 {F} root(start:state 64 F)b:YbY root start Yhm b ->reached_loops root start(YanW b)(Yh guestFn_build_mpt_indexed).
Proof.
intro Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold YanW in H;injection H as<-;exact(YanS root start b Row).
Qed.
Local Opaque Yhm Y2P YanW YanR guestFn_build_mpt_indexed.
Theorem YcA8 {F} root(start:state 64 F)update digest:YbY root start(Yh guestFn_mpt_set)update ->YbY root start(Yh guestFn_mpt_root)digest ->YbY root start(Yh guestFn_build_mpt_indexed)(YcA3 update digest).
Proof.
intros U R;pose proof(YcA2 _ _ _ _ U R)as Env.
apply(YVZ root start(YanW(340+update))(Y2P update digest)Env); [apply YcA7;exact(YMX root start _ _ Env Yhm _(YSD _) (YcA5 update digest))|exact(YcA6 update digest)].
Qed.
End QyX.
Module Qzi.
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
Import QT QN QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ QuK Qqo QjH.
Lemma YcA9 {F} root(start:state 64 F)trie:YbY root start(Yh guestFn_build_mpt_indexed)trie ->YbY root start(Yh guestFn_payload_header) (Yank+2*trie).
Proof.
intro Indexed.
refine(YMX root start Yanh(Yang trie)_ _ _(Yann _) (Yanl trie)).
intros f ps p sh n D;unfold Yang;destruct(bool_decide(f=strlit "build_mpt_indexed"))eqn:C.
{ apply bool_decide_spec in C;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;exact Indexed. }
intros Q;apply Ydy;exact(@Yanm F f ps p sh n D Q).
Qed.
End Qzi.
Module Q5p.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QmU QjH QuK.
Open Scope N_scope.
Import QgV QyW QyA QxZ.
Definition YcAA update digest block:=Yc9w YanM(Yank+2*YcA3 update digest)block.
Local Opaque Yank YanX YcA3 YanM Yc3G.
End Q5p.
Module QaJB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QgB QfA QaI.
Import SourceSemantics Parameters.
Import lemmas.
Import QrL QaN.
Definition YcAB key(p:prog 64):=match p with|Seq(Store _ _)(Seq(Store _ _)(Seq(Store a(panLang.Const _))_))=>match Yzz key a with Some off=>off=?16|None=>false end|_=>false end.
Lemma YcAC {F} key prog(s t:state 64 F)q:YcAB key prog=true ->Ya s key q ->mapped s ->evaluate(prog,s)=(None,t) ->w2n q<33806089704.
Proof.
destruct prog;try discriminate;destruct prog1;try discriminate;destruct prog2;try discriminate;destruct prog2_1;try discriminate;destruct prog2_2;try discriminate;destruct prog2_2_1;try discriminate;match goal with|-YcAB _(Seq _(Seq _(Seq(Store ?a ?v)_)))=_ ->_=>destruct v;try discriminate;cbn[YcAB];destruct(Yzz key a)as[off|]eqn:Off;[|discriminate]end.
intros Eq Base M E;apply N.eqb_eq in Eq;subst off.
destruct(Yqr _ _ _ _ E)as(u&S0&R0);destruct(Yqr _ _ _ _ R0)as(v&S1&R1);destruct(Yqr _ _ _ _ R1)as(z&S2&R2).
assert(B:Ya v key q)by(unfold Ya;rewrite(proj1(Ybm _ _ _ _ S1)),(proj1(Ybm _ _ _ _ S0));exact Base).
lazymatch type of S2 with evaluate(Store ?a(panLang.Const ?c),v)=_=>pose proof(proj1(YbQ v z a(panLang.Const c)_ c(Yaeh _ _ _ _ _ Off B)eq_refl S2))as Inside end.
assert(Mv:mapped v)by exact(YI _ _ _ _ S1(YI _ _ _ _ S0 M)).
rewrite(proj2 Mv)in Inside;destruct(YCD _ Inside)as[Lo Hi].
change(2701131776<=w2n(q+n2w 16)%w)in Lo;change(w2n(q+n2w 16)%w+8<=33806089704)in Hi.
unfold word_add in Lo,Hi;rewrite !w2n_n2w in Lo,Hi;change(dimword 64)with 18446744073709551616 in*.
change(16 mod 18446744073709551616)with 16 in*;pose proof(w2n_lt q)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n q+16)18446744073709551616)as[Small|Big];[rewrite N.mod_small in Hi by lia;lia|].
replace(w2n q+16)with((w2n q+16-18446744073709551616)+1*18446744073709551616)in Lo by lia.
rewrite N.Div0.mod_add in Lo;rewrite N.mod_small in Lo by lia;lia.
Qed.
End QaJB.
Module QaJC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QU.
Open Scope N_scope.
Import panLang.
Import Qqk Qkb Qbw QQ QT QaB QnL.
Import SourceSemantics Parameters.
Import lemmas.
Import QaJB Qlp.
Definition YcAD:=4225761215.
Lemma YcAE {F} allow key sh args q(s t:state 64 F): @global_env F allow ->YaEp args=true ->YcAB key q=true ->globals_check allow q=true ->mapped s ->evaluate(DecCall key sh(strlit "scratch_alloc")args q,s)=(None,t) ->YaEj(globals t)<YcAD.
Proof.
intros Env Size Check Keep M E.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&b&ls&rt&v&z&u&Args&L&Alloc&Run& ->).
destruct(YaEt _ _ _ Size Args)as(bytes& -> &W);rewrite(proj1 M)in L.
destruct(Yeb _ _ _ _ _ _ _ _ Yz5 L)as(w& [= <-] &Arg& ->).
destruct(Yzm bytes(set_locals ls(dec_clock s))z v(proj1 M)Arg Alloc)as(p&low&P&Low&Above&_& -> &_&G).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Me:mapped entry)by exact(YI _ _ _ _ Alloc M).
assert(B:Ya entry key(YqL bytes p))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YcAC key q entry u _ Check B Me Run)as Fits.
change(YaEj(globals u)<YcAD);rewrite(globals_check_sound _ Env _ Keep _ _ _(proj1 Me)Run).
change(YaEj(globals z)<YcAD).
unfold YaEj,YcAD;rewrite G,!FLOOKUP_UPDATE.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
change((match FLOOKUP(globals s)(strlit "frame_mem_ptr")with|Some(Val(Word f))=>if w2n f<=?w2n(YqL bytes p)then 1+(w2n(YqL bytes p)-w2n f)/8 else 2+dimword 64/8|_=>2+dimword 64/8 end)<4225761215). rewrite Low;cbn[ValWord].
destruct(N.leb_spec(w2n low)(w2n(YqL bytes p)));lia.
Qed.
End QaJC.
Module QaJD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QU.
Open Scope N_scope.
Import panLang.
Import Qqk QQ QT QaB QnL QaO.
Import SourceSemantics Parameters.
Import lemmas.
Import QaJB Qlp QaZ QaJC QkH Qsd QQ.
Fixpoint capped_after_reset allow key(p:prog 64) :=match p with|Seq a b=>QaO.framed key a&&capped_after_reset allow key b|If _ a b=>capped_after_reset allow key a&&capped_after_reset allow key b|Dec name _ _ b=>bool_decide(name<>key) &&capped_after_reset allow key b|DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc")then YaEp args&&YcAB name b&&globals_check allow b else bool_decide(name<>key) &&capped_after_reset allow key b|_=>QaO.framed key p end.
Lemma YcAF {F} allow key:@global_env F allow ->forall p,capped_after_reset allow key p=true ->forall(s t:state 64 F),mapped s ->inactive key s ->evaluate(p,s)=(None,t) ->inactive key t \/YaEj(globals t)<YcAD.
Proof.
intros Env p;induction p;cbn[capped_after_reset];try solve[intros C s t M I E;left;unfold inactive,Ya;rewrite(Ybf key _ C s t None E Logic.I);exact I].
- intros C st t M I E;apply Bool.andb_true_iff in C as[D C];apply bool_decide_spec in D.
destruct(YdW _ _ _ _ _ _ E)as(v&u&_&B& ->).
destruct(IHp C(set_var m v st)u M(YaEq _ _ _ st st D I)B)as[H|H]; [left;apply YaEr;assumption|right;exact H].
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(Ya2 _ _ _ _ E)as(u&A&B).
refine(IHp2 Cb u t(YI _ _ _ _ A M)_ B).
unfold inactive,Ya;rewrite(Ybf key _ Ca _ _ _ A Logic.I);exact I.
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IHp1 Ca st t M I E)|exact(IHp2 Cb st t M I E)].
- intros C st t M I E;destruct(bool_decide _)eqn:Alloc.
+apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as[B G];apply Bool.andb_true_iff in B as[Size Check].
right;eapply YcAE;eassumption.
+apply Bool.andb_true_iff in C as[D Tail];apply bool_decide_spec in D.
destruct(Yhp _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&u&z&Args&L&Run&B& ->).
lazymatch type of B with evaluate(_,?entry)=_=>destruct(IHp Tail entry z(YI _ _ _ _ Run M) (YaEq _ _ _ st u D I)B)as[H|H]end; [left;apply YaEr;assumption|right;exact H].
Qed.
Example capped_erase_tail:capped_after_reset YaEy(strlit "go")YaI2=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcAG {F}(s t:state 64 F):mapped s ->evaluate(YjH,s)=(None,t) ->inactive(strlit "go")t \/YaEj(globals t)<YcAD.
Proof.
intros M E;rewrite erase_reset_site in E;destruct(Ya2 _ _ _ _ E)as(u&Reset&Tail).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as<-|discriminate Reset].
lazymatch type of Tail with evaluate(_,?st)=_=>refine(YcAF _ _(@YaF0 F)_ capped_erase_tail st t M _ Tail)end.
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QaJD.
Module QaJE.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QbZ QaR Qap.
Open Scope N_scope.
Import QkH QiN QQ Qbt QmP.
Import Classical.
Import mlstring.
Import QaJD QaJC Qdd QmT.
Definition YcAH {F}(s:state 64 F):=N.min YcAD(YaI4 s).
Lemma YcAI {F}(s t:state 64 F)v r:mapped s ->eval s YeD=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(YjH,dec_clock s)=(r,t) ->r<>Some TimeOut ->match r with None|Some panSem.Continue=>YcAH t<YcAH s|_=>0<YcAH s end.
Proof.
intros M G NZ P E Good;pose proof(YaI6 _ _ _ _ M G NZ P E Good)as Drop.
assert(L:0<YcAD)by reflexivity.
destruct r as[exit|];[destruct exit|];unfold YcAH;try lia.
- exfalso;exact(YE5 YjH eq_refl _ _ E).
- destruct(YcAG(dec_clock s)t M E)as[Stop|Bound];unfold YaI4 at 1;destruct(classical_dec _)as[Off|On];try contradiction;try lia.
unfold YaI4 at 1 in Drop;destruct(classical_dec _)as[Off|Ok];try contradiction;lia.
Qed.
Theorem YcAJ {F}:@Yb7 F YE(While YeD YjH) (4+(4+Yne YjH YaDz)*YcAD).
Proof.
intros s r t k M E NT W.
eapply N.le_trans with(m:=4+(4+Yne YjH YaDz)*YcAH s).
- eapply(Yn7 YE YeD YjH(fun u j=>mapped u/\j=YcAH u)_); [|exact(conj M eq_refl)|exact E|exact NT|exact W].
intros u j v res z(Mu& ->)G NZ C Body Good;split;[intros i I;exact(Yb13(dec_clock u)_ _ _ Mu Body Good I)|].
pose proof(YcAI u z v res Mu G NZ C Body Good)as R.
destruct res as[exit|];[destruct exit|];try exact R.
all:exists(YcAH z);split;[exact R|split;[exact(YI _ _ _ _ Body Mu)|reflexivity]].
- apply N.add_le_mono_l,N.mul_le_mono_l,N.le_min_l.
Qed.
End QaJE.
Module QaJF.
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
Import QJ Qgb QmP Qdd.
Import Parameters.
Import Qnj QkH QaDX QaJC QbZ.
Definition YcAK:=4+(4+Yne YjH YaDz)*YcAD.
Definition YcAL:=4+(4+Yne YqZ YaE0)*Ybim.
Definition YcAM:=Eval vm_compute in(2+(2+(2+(1+(YcAK+(1+(YcAL+2))))))).
Local Opaque Yne.
End QaJF.
Module QaJG.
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
Import QJ Qgb QmT QbQ QoB QaFw QaJF.
Definition YcAN:=fold_left YRm Yb10(Yb0v|+ (strlit "_mpt_insert_node",Ybvk) |+ (strlit "_mpt_delete_node_body",YcAM)).
Definition YcAO:=Eval vm_compute in match YaN YcAN(strlit "mpt_set")with Some n=>n|None=>0 end.
End QaJG.
Module QaJH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT Qph QJ.
Local Opaque evaluate.
Import Ast.
Definition YcAP:list(exp 64):=[Var Local(strlit "top");Var Local(strlit "nd")].
Definition YcAQ:prog 64:=Call(Some(None,None))(strlit "_node_rlp_finish")YcAP.
Definition YcAR:=match YVq with Seq _ p=>p|_=>Skip end.
Example pop_code:YVq=Seq YcAQ YcAR.
Proof. reflexivity. Qed.
Lemma YcAS:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Yh.
End QaJH.
Module QaJI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Definition YcAT:=1073392291.
End QaJI.
Module QjL.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import QgV QxZ QN QmT QaF1 QoB QmP QbQ QlK Qdd QaJI.
Import finite_map.
Import string.
Import mlstring.
Definition YcAU:=Yb0w Yb0v(YbrA YhA YaE1 YcAT)guestFn__node_rlp_fill.
Definition YcAV:=Eval vm_compute in match YcAU with Some n=>n|None=>0 end.
Definition YcAW:=fold_left YRm Yb10(Yb0v|+ (strlit "_node_rlp_fill",YcAV)).
Definition YcAX:=Eval vm_compute in match YaN YcAW(strlit "mpt_root")with Some n=>n|None=>0 end.
Lemma YcAY:YaN YcAW(strlit "mpt_root")=Some YcAX.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yb0v Yne Yi panSem.evaluate.
Local Transparent Yi panSem.evaluate.
End QjL.
Module QaJJ.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT.
Open Scope N_scope.
Import Ast.
Import QJ Qa2u QbQ QfO Qa3d Qa3W Qbt Qaz Qap QQ QaM Qa68.
Import extra.
Import Qa3W Qa6C Qa2Y Qj4 Qa6.
Import lemmas.
Import alignment.
Import alignment.
Import Qa6b Qa6Y Qa6B Qbf QbZ Qa9l Qa9c Qa9k Qa6d Qa6c Qa6S QGg QS4.
Lemma YcAZ {F} (s:state 64 F)a b qb x y tmp:full_workspace s a b qb x y tmp ->full_workspace(dec_clock s)a b qb x y tmp.
Proof. destruct 1;constructor;assumption. Qed.
Lemma YcAa {F} (s t:state 64 F)r k:mapped s ->YbPv s ->evaluate(YOt,s)=(r,t) ->r<>Some TimeOut ->source_work YE YOt s=Some k ->k<=Yazp.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st/\YbPv st/\n=1+YYe st).
assert(B:k<=YE YOt+(YE YOt+pass_cost)*(1+YYe s)).
{ eapply(Yn7 YE Yazo YFn inv pass_cost);[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a&b&qb&x&y&tmp&Init) ->]]G NZ C Run NT.
pose proof(YcAZ _ _ _ _ _ _ _ Init)as At.
assert(A:YbPT(dec_clock st))by(apply YbPw;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YbPu(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yb0X _ _ _ Run)].
exists(1+YYe u);split.
- pose proof(YbPt(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YYe(dec_clock st)=YYe st).
{ unfold YYe;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply Yaiz;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YI _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YbPy(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold Yazp;pose proof(Yazq s);nia.
Qed.
Local Opaque YOt Yb4C source_work evaluate YaN YyT.
Lemma YcAb {F} (s t:state 64 F)r k:mapped s ->YbPv s ->evaluate(Yb4B,s)=(r,t) ->r<>Some TimeOut ->source_work YE Yb4B s=Some k ->k<=1+Yazp+Yb4G.
Proof.
intros M I E NT W;rewrite Yb4D in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite YaR in W;cbn[work_layer]in W.
destruct(evaluate(YOt,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaB YE YOt s)as(j&J).
pose proof(YcAa _ _ _ _ M I Loop NT J);rewrite<-!YaR,J in W;injection W as<-;change(1+j<=1+Yazp+Yb4G);lia.
- destruct(YaB YE YOt s)as(j&J).
pose proof(YcAa _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaB YE Yb4C mid)as(h&H).
pose proof(@Y9M F _ 2 YY2 _ _(f_equal snd init_finish_prices)mid r t h(YI _ _ _ _ Loop M)E NT H).
rewrite<-!YaR,J,H in W;injection W as<-;change(1+(j+h)<=1+Yazp+Yb4G);lia.
Qed.
Import QS4.
Definition YcAc {F} (s:state 64 F):=forall u,caller_path Yb4A Yb4B u Qa6B.inverse_body s ->YbPv u.
Theorem YcAd {F} (s t:state 64 F)r k:mapped s ->YcAc s ->evaluate(Qa6B.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YE Qa6B.inverse_body s=Some k ->k<=Yb0R.
Proof.
intros M Init E NT W;pose proof(Yb49 _ _ _ _ Yb4F(1+Yazp+Yb4G)s r t k Yb4E(@Yeg F _ YY2 _ _(f_equal fst init_finish_prices))ltac:(lia) (fun u P Mu r' t' j=>YcAb u t' r' j Mu(Init u P))M E NT W)as Bound.
assert(Num:Yb4F+(1+Yazp+Yb4G)=Yb0R+1)by(vm_compute;reflexivity);lia.
Qed.
Theorem YcAe {F} (s:state 64 F)hp:mapped s ->Yb3Q hp ->Yb3U s hp ->YbPv s.
Proof.
intros Map Space Layout;exists(Y3d hp 0),(Y3d hp 1),(Y3d hp 4),(Y3d hp 2),(Y3d hp 3),(Y3d hp 5).
constructor;try assumption.
all:try solve[exact(Layout _ 0%nat eq_refl)|exact(Layout _ 1%nat eq_refl)|exact(Layout _ 2%nat eq_refl)|exact(Layout _ 3%nat eq_refl)|exact(Layout _ 4%nat eq_refl)|exact(Layout _ 5%nat eq_refl)].
all:try solve[apply Yb3N;[exact Map|apply Yb3R;[exact Space|lia]]].
all:try solve[exact(proj2(proj2(Yb3R hp 4 Space ltac:(lia))))].
all:unfold Yb41;repeat first[split|solve[apply Yb48;[exact Space|lia]]|solve[apply N.lt_le_incl,Yb48;[exact Space|lia]]|solve[apply Yb47;[exact Space|lia|lia|lia]]].
Qed.
End QaJJ.
Module QaJK.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN.
Open Scope N_scope.
Import Ast.
Import QJ Qa3W QQ QaM.
Import extra.
Import Qa3W Qa2Y Qj4 Qa6.
Import lemmas.
Import alignment.
Import alignment.
Import Qa6b Qa6Y QbZ Qa9l Qa6d Qax Qad Qa6S.
Definition YcAf(hp:word 64):=Yab hp(n2w 416).
Definition YcAg(hp:word 64)(i:nat):=Nat.iter i YcAf hp.
Fixpoint raw_bind hp i names(ls:fmap decname(v 64)):=match names with|[]=>ls|key::rest=>raw_bind hp(S i)rest(ls|+ (key,ValWord(YcAg hp i)))end.
Lemma YcAh {F} (s t:state 64 F)pc ls sh v:mapped s ->lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\v=ValWord hp/\ FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(YcAf hp)) /\w2n(YcAf hp)<=w2n Yy.
Proof.
intros M L E;unfold lookup_code in L;rewrite(proj1 M),YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
destruct(YdX entry t(n2w 416)v(proj1 M)eq_refl E)as(p&P&_&Room& -> &_&Global).
exists p;split;[exact P|split;[reflexivity|split;[rewrite Global,FLOOKUP_UPDATE;reflexivity|exact Room]]].
Qed.
Local Opaque Yb4B Yi evaluate.
Lemma YcAi {F} hp names i(s u:state 64 F)tail:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(YcAg hp i)) ->caller_path Yb4A Yb4B u(Yb3S names tail)s ->exists st,mapped st/\locals st=raw_bind hp i names(locals s) /\ (names<>[] ->w2n(YcAg hp(i+List.length names)%nat)<=w2n Yy) /\ caller_path Yb4A Yb4B u tail st.
Proof.
revert i s;induction names as[|key rest IH];intros i s M Ptr P.
- exists s;split;[exact M|split;[reflexivity|split;[congruence|exact P]]].
- cbn[Yb3S]in P;rewrite Yb4D in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&Look&_)end;injection Args as<-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>destruct(YcAh s _ _ _ _ _ M Look H)as(p&Key& -> &Updated&Room);pose proof(YI _ _ _ _ H(M:mapped(set_locals _(dec_clock s))))as Map end.
rewrite Ptr in Key;injection Key as<-.
match goal with T:caller_path _ _ _(Yb3S rest tail) ?st|-_=>rewrite<-Yb4D in T;destruct(IH(S i)st Map Updated T)as(z&Mz&Loc&Limit&End)end.
exists z;split;[exact Mz|split;[exact Loc|split;[|exact End]]].
intros _;cbn[List.length];rewrite Nat.add_succ_r,<-Nat.add_succ_l.
destruct rest;[cbn[List.length];rewrite Nat.add_0_r;exact Room|apply Limit;discriminate].
Qed.
End QaJK.
Module QaJL.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT.
Open Scope N_scope.
Import Ast.
Import QJ Qa3W QQ QaM.
Import extra.
Import Qa3W Qa2Y Qj4 Qa6.
Import lemmas.
Import alignment.
Import alignment.
Import Qa6b Qa6Y Qa6B QbZ Qa9l Qa6d Qad Qa6S QaJK.
Lemma YcAj {F} key keys body(s u:state 64 F):mapped s ->caller_path Yb4A Yb4B u(Yb3S(key::keys)body)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros M P;cbn[Yb3S]in P;rewrite Yb4D in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs&Args&Look&_)end;injection Args as<-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>destruct(YcAh s _ _ _ _ _ M Look H)as(p&Ptr&_);eauto end.
Qed.
Theorem YcAk {F} (s u:state 64 F):mapped s ->caller_path Yb4A Yb4B u Qa6B.inverse_body s ->exists hp st ls,mapped st/\locals st=raw_bind hp 0 YSs ls/\ w2n(YcAg hp 6)<=w2n Yy/\caller_path Yb4A Yb4B u Yb3T st.
Proof.
intros M P;change Qa6B.inverse_body with(Yh guestFn_fq12_inv)in P;rewrite checked_allocation_prefix,Yb4D in P;inversion P;subst.
match goal with T:caller_path _ _ _ _ ?st|-_=>set(entry:=st)in T;rewrite<-Yb4D in T;rename T into Tail end.
assert(Map:mapped entry).
{ unfold entry;match goal with H:evaluate(_,?ent)=(Some(panSem.Return _),_)|-_=>exact(YI _ ent _ _ H(M:mapped ent))end. }
destruct(YcAj(strlit "r0") (List.tl YSs)Yb3T entry u Map Tail)as(hp&Ptr).
destruct(YcAi hp YSs 0 entry u Yb3T Map Ptr Tail)as(st&Ms&Loc&Bound&Init).
exists hp,st,(locals entry);split;[exact Ms|split;[exact Loc|split;[exact(Bound ltac:(discriminate))|exact Init]]].
Qed.
End QaJL.
Module QaJM.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU.
Open Scope N_scope.
Import Ast.
Import QJ Qa3W Qaz Qap QQ QaM.
Import extra.
Import Qa3W Qa2Y Qj4 Qa6.
Import lemmas.
Import alignment.
Import alignment.
Import Qa6b Qa6Y Qa6B QbZ Qa9l Qa6e Qa6S QGg QS4.
Import Parameters SourceSemantics.
Import alignment.
Import QfA QaJJ Quc QaJL QaJK Qad Qaa.
Lemma YcAl p:aligned 3(YcAf p)=true.
Proof. apply aligned_align. Qed.
Lemma YcAm hp i:ordinaryDomain hp ->(i<=6)%nat ->w2n(YcAg hp i)=w2n hp+416*N.of_nat i.
Proof.
intros Dom;induction i as[|i IH];intro Cap;[change(w2n hp=w2n hp+0);lia|].
rewrite Nat2N.inj_succ;change(YcAg hp(S i))with(YcAf(YcAg hp i)).
pose proof(YCD hp Dom)as Bounds;change heapEnd with 33806089704 in Bounds.
assert(Prev:=IH ltac:(lia)).
assert(Al:aligned 3(YcAg hp i)=true)by(destruct i;[exact(YJ6 hp Dom)|apply YcAl]).
apply aligned_iff in Al;change(w2n(YcAg hp i)mod 8=0)in Al.
unfold YcAf,Yab;rewrite w2n_align;change(w2n(YcAg hp i+n2w 423)%w/8*8=w2n hp+416*N.succ(N.of_nat i)).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YcAn hp i:ordinaryDomain hp ->(i<=6)%nat ->YcAg hp i=Y3d hp(N.of_nat i).
Proof.
intros D Bound;pose proof(YCD hp D)as Room;change heapEnd with 33806089704 in Room.
rewrite<-(n2w_w2n(YcAg hp i)),<-(n2w_w2n(Y3d hp(N.of_nat i))).
rewrite(YcAm hp i D Bound),Yb3P by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Lemma YcAo {F} (s:state 64 F)hp ls:ordinaryDomain hp ->locals s=raw_bind hp 0 YSs ls ->Yb3U s hp.
Proof.
intros Dom L name idx Nth;unfold Ya;rewrite L.
do 6(destruct idx as[|idx];[injection Nth as<-;cbn[YSs List.map raw_bind];rewrite !FLOOKUP_UPDATE;rewrite<-YcAn by(exact Dom||lia);reflexivity|]).
destruct idx;discriminate Nth.
Qed.
Theorem YcAp {F} (s t:state 64 F)r k:mapped s ->evaluate(Qa6B.inverse_body,s)=(r,t) ->r<>Some TimeOut ->source_work YE Qa6B.inverse_body s=Some k ->k<=Qa6B.Yb0R.
Proof.
intros M E NT W;apply(YcAd s t r k M);try assumption.
intros u Path;destruct(YcAk s u M Path)as(hp&st&ls&Map&Loc&Bound&Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YSs List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YbQ1 st u hp Map Ptr Init)as Dom.
assert(Space:Yb3Q hp).
{ split;[exact(proj1(YCD _ Dom))|split;[rewrite(YcAm hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YJ6 hp Dom)]]. }
refine(YcAe u hp _ Space(Yb4I st u hp(YcAo st hp ls Dom Loc)Init)).
exact(Qac.path_mapped _ _ _ _ Map(YMS _ _ _ _ _ Init _ _(reached_root Yb3T st))).
Qed.
End QaJM.
Module QyY.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QQ Qar QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QjK QSV QbQ QYI Q7i QXa QoB Qbr Qbf QrG Qar.
Import alignment.
Import Qm7 QaJM.
Lemma YcAq {F} root(start:state 64 F):YbY root start(Yh guestFn_frame_start)Ybr2.
Proof.
refine(YaqF _ _ _ _(YasD root start _)startup_budget_checked).
intros s r t k Site M E NT W.
eapply N.le_trans;[exact(YcAp s t r k M E NT W)|].
vm_compute;discriminate.
Qed.
Local Opaque YavT Ybr2 Ybr3 Yi Yh.
Theorem YcAr {F} root(start:state 64 F)driver price:YaN(Ybr6 driver)(strlit "process_message_call")=Some price ->YbY root start(Yh guestFn_run_frames)driver ->YbY root start(Yh guestFn_process_message_call)price.
Proof.
intros Priced Driver.
assert(Base:YhX root start(YaN YavT)).
{ intros f ps p sh n D Q;apply Ydy;exact(YavU _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
assert(Op:YbY root start(Yh guestFn_frame_open)5856480364847).
{ apply Ydy;exact(YahZ _ _ _ _ _ Decl(f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Dr:FLOOKUP Yi(strlit "run_frames")=Some([],(Yh guestFn_run_frames,One)))by(vm_compute;reflexivity).
pose proof(Y4w root start _ _ _ _ _ _ Base Decl Op)as B.
pose proof(Y4w root start _ _ _ _ _ _ B St(YcAq root start))as C.
pose proof(Y4w root start _ _ _ _ _ _ C Dr Driver)as Seed.
assert(Table:YhX root start(YaN(Ybr6 driver))).
{ unfold Ybr6;exact(Ypn YRm(fun m=>YhX root start(YaN m)) (Yas3 root start)Ybr5(Ybr4 driver)Seed). }
assert(Wrapper:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Yh guestFn_process_message_call,One)))by(vm_compute;reflexivity).
exact(Table _ _ _ _ _ Wrapper Priced).
Qed.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QQ Qar QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY QN Qe4 QjK QSV QbQ QYI Q7i QXa QoB.
Import Qm7 FrameIterationWork Qa4 Qqm Qbr QrG Qbf.
Import QyF Qva Qa50 QnV.
Local Opaque YavT Ybr2 Yi Yh Yasn Yaa9.
Theorem YcAs {F} root(start:state 64 F)decoder price:YbrJ decoder=Some price ->YbY root start(Yh guestFn_htab_truncate)(8+Yaa9(2^64)) ->YbY root start(Yh guestFn_decode_witness_to_mpt)decoder ->YbY root start YR price.
Proof.
intros Checked Roll Decode.
assert(Base:YhX root start(YaN YavT)).
{ intros f ps p sh n D Q;apply Ydy;exact(YavU _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
assert(Op:YbY root start(Yh guestFn_frame_open)5856480364847).
{ apply Ydy;exact(YahZ _ _ _ _ _ Decl(f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Dec:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
assert(Tr:FLOOKUP Yi(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(Yh guestFn_htab_truncate,One)))by(vm_compute;reflexivity).
pose proof(Y4w root start _ _ _ _ _ _ Base Decl Op)as B.
pose proof(Y4w root start _ _ _ _ _ _ B St(YcAq root start))as C.
pose proof(Y4w root start _ _ _ _ _ _ C Dec Decode)as D.
pose proof(Y4w root start _ _ _ _ _ _ D Tr Roll)as Seed.
assert(Table:YhX root start(YaN(YbrI decoder))).
{ unfold YbrI;exact(Ypn YRm(fun m=>YhX root start(YaN m)) (Yas3 root start)Ybr8(YbrH decoder)Seed). }
exact(YMX root start _ _ Table _ _(YSD _)Checked).
Qed.
Lemma YcAt {F} root(start:state 64 F):YbY root start(Yh guestFn_htab_truncate)(8+Yaa9(2^64)) -> (forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->YZ s) ->YbY root start YR YbrK.
Proof.
intros Roll Layout;apply(YcAs root start _ _ ordered_row_checked Roll).
intros s r t k Site M;exact(Yafo s M(Layout s Site M)r t k).
Qed.
End QyY.
Module QaJN.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4 QjK QyM.
Import HostMemory.
Import FrameIterationWork.
Import Ql4 Qk8 Qyw Qva QaFJ QaFK QyR Qqm QjL QaJG QxZ.
Definition YcAu:=YbsJ YcAO YcAX Yasq.
Definition YcAv:=Eval vm_compute in match YcAu with Some n=>n|None=>0 end.
Local Opaque Ybqv Ybt7 YcAv Ybt8 YbsJ Y9i Ybqy Ybt5.
End QaJN.
Module Q5k.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import QgV QxZ QN QmT Qdd.
Import finite_map.
Import string.
Import mlstring.
Local Opaque Yb0v Yne Yi panSem.evaluate.
Local Transparent Yi panSem.evaluate.
End Q5k.
Module Qk0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QQ QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qr8 Qi2 QbY Q4p Qe4 QyM Qak.
Import HostMemory.
Import FrameIterationWork.
Import Ql4 Qk8 Qyw Qva QaFJ QaFK QyR Qqm QxZ QaJN QgV Qap QkH QCD Qba Qbt.
Definition window_rows processing:=(row_fixed+processing)*(1+YaiK).
Lemma YcAw {F} root(start:state 64 F)processing:YbY root start Yaf processing ->YbY root start Yet(4+window_rows processing).
Proof.
intros P s r t k At M E Good Work.
pose proof(Qi2.priced_row root start processing P)as Price.
set(b:=26+YamV+processing)in*.
assert(B:k<=4+(4+b)*(1+YaiI s)).
{ eapply(Yn7 YE tx_guard YdI(fun st j=>mapped st/\reached root start Yet st/\j=1+YaiI st)b); [|exact(conj M(conj At eq_refl))|exact E|exact Good|exact Work].
intros st j w res u(Map&Visit& ->)G Nz Tick Step NT.
assert(Row:reached root start YdI(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
split;[intros h;exact(Price _ _ _ h Row Map Step NT)|].
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YE5 YdI eq_refl _ _ Step).
- exists(1+YaiI u);split;[pose proof(YaiJ st u(proj2 Map)Step);lia|].
split;[exact(YI _ _ _ _ Step Map)|split;[|reflexivity]].
eapply reached_child;[exact Visit|eapply while_next_run;[exact G|exact Nz|lia|exact Step|auto]]. }
unfold window_rows;change(row_fixed+processing)with(4+b) ||replace(row_fixed+processing)with(4+b)by(unfold b,row_fixed;lia).
pose proof(YaiL s);nia.
Qed.
Definition YcAx update digest processing(other:mlstring->N)f:=if bool_decide(f=Yans)then window_rows processing else if bool_decide(f=strlit "build_mpt_indexed")then YcA3 update digest else other f.
Local Opaque Ybqv Ybt7 YcAv Ybt8 YbsJ Y9i Ybqy Ybt5.
End Qk0.
Module QaJO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Definition YcAy {F} (s:state 64 F):N:=1+match eval s(Ye3 24)with|Some(Val(Word w))=>w2n w|_=>0 end.
Lemma YcAz {F} (s:state 64 F):YcAy s<=2^64.
Proof.
unfold YcAy;destruct(eval s(Ye3 24))as[[[w]| | ]|];try lia;pose proof(w2n_lt w);change(w2n w<2^64)in H;lia.
Qed.
Lemma YcB0 {F} (s:state 64 F)v:eval s YO9=Some(ValWord v) ->v<>n2w 0 ->exists tab saved current,Ya s(strlit "t")tab/\Ya s(strlit "n")saved/\ memaddrs s(tab+n2w 24)%w/\Yl s tab 24=Word current/\w2n saved<w2n current.
Proof.
intros G NZ;unfold YO9 in G;cbn[eval]in G.
destruct(FLOOKUP(locals s)(strlit "n"))as[[[saved]| | ]|]eqn:N;try discriminate G.
destruct(eval s(Ye3 24))as[[[current]| | ]|]eqn:C;try discriminate G.
cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n saved)(w2n current));[|injection G as<-;contradiction].
unfold Ye3 in C;cbn[eval]in C.
destruct(FLOOKUP(locals s)(strlit "t"))as[[[tab]| | ]|]eqn:T.
all:try solve[unfold increment in C;cbn[eval extra.OPT_MMAP]in C;rewrite T in C;discriminate C].
rewrite(Ybg s _ tab _ T)in C;cbn[mem_load mem_load_f ValWord is_wf_shape]in C.
destruct(classical_dec _)as[D|D];[|discriminate C].
destruct(memory s(tab+n2w 24)%w)eqn:Cell;injection C as<-.
exists tab,saved,w;repeat split;assumption.
Qed.
End QaJO.
Module QaJP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Definition YcB1(_:exp 64)(_:prog 64):option N:=Some((7+5268402250320)*2^64).
End QaJP.
Module QBA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QaM.
Lemma binding_return_frame {F} k sh f args q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcU s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]].
Qed.
Lemma declaration_return_frame {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v last,eval s e=Some v/\ shape_of v=sh/\ reached root start q(set_var k v s) /\ evaluate(q,set_var k v s)=(Some(panSem.Return ret),last) /\ t=YcU s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|split;[exact Body|reflexivity]].
Qed.
End QBA.
Module QaJQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsz QdL.
Import asm.
Import QVE QBA QJ QaM.
Section Trace.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition YcB2(p:prog 64):=forall(s t:state 64 F)tab,reached root start p s ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists u z,reached root start YaXz u/\Ya u(strlit "t")tab/\ Yj u=Yj s/\ evaluate(YaXz,u)=(Some(panSem.Return(ValWord(n2w 1))),z) /\ Yj z=Yj t.
Lemma YcB3 k sh e q:k<>strlit "t" ->YcB2 q ->YcB2(Dec k sh e q).
Proof.
intros Diff P s t tab Site C T E;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v&last&_&_&R&Run& ->).
apply(P(set_var k v s)last tab R C);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact Run].
Qed.
Lemma YcB4 k sh f es q args pc rt:k<>strlit "t" ->FLOOKUP Yi f=Some(args,(pc,rt)) -> @YaXj F pc ->YcB2 q ->YcB2(DecCall k sh f es q).
Proof.
intros Diff D Pure P s t tab Site C T E;destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site E)as(vs&b&ls&shape&v&u&z&_&L&_&B&R&Run& ->).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Te:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
destruct(P entry z tab R(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Te Run)as(v0&z0&Next&T0&Fr&R0&End).
exists v0,z0;split;[exact Next|];split;[exact T0|split;[lazymatch type of B with evaluate(_,?st)=_=>exact(eq_trans Fr(Pure st u _ C B))end|auto]].
Qed.
Lemma YcB5 g q:YcB2 q ->YcB2(Seq(If g(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)q).
Proof.
intros P s t tab Site C T E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|xs|nm xs]|]eqn:G;try discriminate E;destruct(negb _)eqn:Take in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;refine(P _ _ _ _ C T E);eapply reached_child;[exact Site|apply seq_right_run];rewrite evaluate_eqn;cbn[evaluate_body];rewrite G,Take;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma YcB6:YcB2(Yh guestFn_htab_del).
Proof.
apply YcB3;[discriminate|apply YcB3;[discriminate|]].
eapply YcB4;[discriminate| |exact YzD|];[vm_compute;reflexivity|].
apply YcB5,YcB3;[discriminate|].
eapply YcB4;[discriminate| |exact YZx|];[vm_compute;reflexivity|].
apply YcB5,YcB3;[discriminate|apply YcB3;[discriminate|]].
intros s t tab Site C T E;exists s,t;auto.
Qed.
End Trace.
End QaJQ.
Module QaJR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qao Qab Qil QaO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ QaI QcG.
Import asm.
Import QVE QaJQ QBA QJ.
Theorem YcB7 {F} root(initial s t:state 64 F)tab current:reached root initial(Yh guestFn_htab_del)s ->code s=Yi ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 24)%w ->Yl s tab 24=panSem.Word current ->0<w2n current ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists(after last:state 64 F)next,reached root initial YaY0 after/\Yl after tab 24=panSem.Word next/\ w2n next+1=w2n current/\ Ya after(strlit "t")tab/\ evaluate(YaY0,after)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ memory last=memory t.
Proof.
intros Site C T Dom Old Pos E;destruct(YcB6 root initial _ _ _ Site C T E)as(u&z&Cu&Tu&Fu&Hit&Fz).
assert(Mu:memory u=memory s)by exact(YaY3 _ _ Fu).
assert(Du:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fu).
assert(Read:eval u(Ye3 24)=Some(ValWord current)).
{ apply(YaXg u tab current Tu);[rewrite Du;exact Dom|unfold Yl;rewrite Mu;exact Old]. }
rewrite YaY2 in Hit,Cu;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Cu Hit)as(next&z' &V&_&Stage&Rest& ->).
cbn[YaY1 eval extra.OPT_MMAP]in V;rewrite Read in V;injection V as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in Rest end.
assert(Keys:Ya start(strlit "count") (current-n2w 1)%w/\ Ya start(strlit "t")tab).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y5p,start))as[[r|]x]eqn:Sh in Rest.
{ injection Rest as -> ->;exact(False_ind _(YiD Y5p eq_refl _ _ _ Sh)). }
assert(Kx:Ya x(strlit "count") (current-n2w 1)%w/\ Ya x(strlit "t")tab).
{ split;unfold Ya;[rewrite(Ybf(strlit "count")Y5p eq_refl _ _ _ Sh Logic.I);exact(proj1 Keys)|rewrite(Ybf(strlit "t")Y5p eq_refl _ _ _ Sh Logic.I);exact(proj2 Keys)]. }
destruct(YcV _ _ _ _ _ _ Rest)as(y&Put&Run).
destruct(YbQ x y _(Var Local(strlit "count"))_ _(Ybg x _ _(n2w 24) (proj2 Kx)) (proj1 Kx)Put)as(_&Stored&_).
exists y,z',(current-n2w 1)%w;split.
{ eapply reached_child;[eapply reached_child;[exact Stage|apply seq_right_run;exact Sh]|apply seq_right_run;exact Put]. }
split;[exact Stored|split].
- rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1+1=w2n current);lia.
- split;[unfold Ya;rewrite(proj1(QaN.Ybm _ _ _ _ Put));exact(proj2 Kx)|split;[exact Run|exact(YaY3 _ _ Fz)]].
Qed.
End QaJR.
Module QaJS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Definition YcB8 {F}(s:state 64 F)tab:=w2n(theWord(Yl s tab 24)).
End QaJS.
Module QaJT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qax.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import Qdb Qqj QfL Qoa.
Lemma YcB9 {F}(s t:state 64 F)tab rv:Ya s(strlit "t")tab ->memory s(tab+n2w 56)%w=Word(n2w 0) ->evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(kb&z1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(nodes&z2&_&R2& ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(n&last&Read&Body& ->).
lazymatch type of Read with eval ?st _=_=>set(entry:=st)in*end.
assert(T:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
destruct(Yg4 _ _ _ Read)as(w& ->).
pose proof(YbFY entry(strlit "t")tab 56(n2w 0)w T Empty Read)as ->.
lazymatch type of Body with evaluate(Seq(While ?g ?p) ?ret,?st)=_=>set(cur:=st)in*;assert(Guard:eval cur g=Some(ValWord(n2w 0)))by reflexivity;assert(Loop:evaluate(While g p,cur)=(None,cur))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;reflexivity);rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,Loop in Body;assert(Nn:Ya cur(strlit "n")(n2w 0))by reflexivity end.
destruct(Yml cur last(Var Local(strlit "n")) (n2w 0)rv Nn Body)as[->_];reflexivity.
Qed.
Import alist.
Lemma YcBA {F}(s t:state 64 F)tab rv:code s=Yi ->Ya s(strlit "t")tab ->memory s(tab+n2w 56)%w=Word(n2w 0) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros C Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(klen&z1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride&z2&_&R2& ->).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&pc&ls&rt&val&z&last&Args&L&Search&Tail& ->).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)_=_=>set(entry:=st)in*end.
assert(T:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;destruct(FLOOKUP(locals entry)(strlit "key"))as[key|];[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Search with evaluate(_,?st)=_=>set(callee:=st)in Search end.
assert(Tc:Ya callee(strlit "t")tab)by(unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YcB9 _ _ _ _ Tc Empty Search)as ->.
lazymatch type of Tail with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(mid:=st)in*;destruct(Y7Z mid last g p q rv eq_refl Tail)as(w&G&End);assert(One:eval mid g=Some(ValWord(n2w 1)))by reflexivity;rewrite One in G;injection G as<- end.
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return rv),last))in End.
exact(proj1(Yml mid last(panLang.Const(n2w 0)) (n2w 0)rv eq_refl End)).
Qed.
End QaJT.
Module QaJU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import byte.
Fixpoint misses_store_words(slot addr:word 64)(xs:list(word_lab 64)):bool:=match xs with[]=>true|_::tl=>bool_decide(slot<>addr) &&misses_store_words slot(addr+bytes_in_word)%w tl end.
Definition store_misses {F} (s:state 64 F)slot a e:=forall addr v,eval s a=Some(ValWord addr) ->eval s e=Some v ->misses_store_words slot addr(flatten v)=true.
End QaJU.
Module QaJV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Fixpoint store_block(p:prog 64):bool:=match p with|Seq a b|If _ a b=>store_block a&&store_block b|Dec _ _ _ b=>store_block b|panLang.Store _ _|panLang.Skip|Assign Local _ _|panLang.Return _=>true|_=>false end.
End QaJV.
Module QaJW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import byte.
Fixpoint bounded_store_words(slot addr:word 64)(limit:N)(xs:list(word_lab 64)):bool:=match xs with[]=>true|v::tl=>(negb(bool_decide(slot=addr)) || (w2n(theWord v)<=?limit)) &&bounded_store_words slot(addr+bytes_in_word)%w limit tl end.
End QaJW.
Module QaJX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ QaI QcG.
Import asm.
Import QVE QaN Qmk QV8 Qe2 QaR QfR Qqm QJ.
Import QaAk.
Theorem YcBB {F} (s t:state 64 F)tab leaf slot test value:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->eval s YaY5=Some(ValWord slot) ->slot=(tab+n2w 24)%w ->eval s YaY4=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=true ->evaluate(YaY0,s)=(Some(panSem.Return value),t) ->Yl t tab 56=Word(n2w 0).
Proof.
intros T L A D G Yes E.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return value),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
cbn[ValWord]in E;rewrite Yes in E.
destruct(evaluate(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s))as[[r|]u]eqn:Put in E.
{ injection E as -> ->;exact(False_ind _(YiD(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))eq_refl _ _ _ Put)). }
destruct(Ybm _ _ _ _ Put)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite Lu;exact L).
assert(Au:eval u YaY5=Some(ValWord slot))by(unfold YaY5 in*;change(eval u(Op Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 0)])=Some(ValWord slot)) ;cbn[eval extra.OPT_MMAP]in*;rewrite Lu;exact A).
unfold Yl;rewrite(YaY8 _ _ _ _ _ _ Tu Le Au E)by(subst slot;frame_offsets).
destruct(YbQ _ _ _ _ _ _(Ybg s _ _(n2w 56)T) (eq_refl:eval s(panLang.Const(n2w 0))=_)Put)as(_&Cell&_);exact Cell.
Qed.
Theorem YcBC {F}(s t:state 64 F)tab test ret:Ya s(strlit "t")tab ->eval s YaY4=Some(ValWord test) ->test<>n2w 0 ->evaluate(YaY0,s)=(Some(panSem.Return ret),t) ->Yl t tab 24=Yl s tab 24 \/Yl t tab 56=Word(n2w 0).
Proof.
intros T G Nz Run;destruct(YbXj s t ret Run)as(nodes&leaf&_&Nodes&Leaf&_).
assert(D:negb(bool_decide(test=n2w 0))=true)by(destruct(bool_decide(test=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
pose proof(YDC s _ nodes leaf(n2w 0)Nodes Leaf)as Slot.
change(eval s YaY5=Some(ValWord(Yb1 nodes leaf(n2w 0))))in Slot.
destruct(classical_dec((tab+n2w 24)%w=Yb1 nodes leaf(n2w 0)))as[Hit|Miss].
- right;eapply YcBB;[exact T|exact Leaf|exact Slot|symmetry;exact Hit|exact G|exact D|exact Run].
- left;eapply YaY9;eassumption.
Qed.
End QaJX.
Module QaJY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import QVE Qmk QV8 QKD QQ Qbt QaR Qap QfR Qqm QJ QaJO QaJP Qkd QaJR QaFs.
Import QaJS QaJT QaJX QaAk.
Definition YcBD {F}(s:state 64 F):=exists tab,Ya s(strlit "t")tab/\Yl s tab 56=Word(n2w 0).
Definition YcBE {F}(s:state 64 F):N:=if classical_dec(YcBD s)then 1 else YcAy s.
Definition YcBF {F} root(start:state 64 F):=forall s after z tab next,reached root start YU1 s ->mapped s ->Yan YO9 s=true ->reached truncate_body(dec_clock s)YaY0 after ->Ya after(strlit "t")tab ->Yl after tab 24=Word next ->eval after YaY4=Some(ValWord(n2w 0)) ->evaluate(YaY0,after)=(Some(panSem.Return(ValWord(n2w 1))),z) ->YcB8 z tab<=w2n next \/Yl z tab 56=Word(n2w 0).
Theorem YcBG {F} root(start:state 64 F):YcBF root start ->forall s u r finish,reached root start YU1 s ->mapped s ->Yan YO9 s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YU1,s)=(r,finish) ->r<>Some TimeOut ->YcBE u<YcBE s.
Proof.
intros Protect s u r finish Site M On Body Loop Done.
pose proof On as Cond;unfold Yan in Cond;destruct(eval s YO9)as[[[v]| | ]|]eqn:G;try discriminate Cond.
apply Bool.andb_true_iff in Cond as[NZ Tick];apply Bool.negb_true_iff in Tick;apply N.eqb_neq in Tick.
assert(Pos:v<>n2w 0)by(intro E;subst;discriminate NZ).
destruct(YcB0 s v G Pos)as(tab&saved&current&T&N&Dom&Cell&Above).
destruct(Yb77 truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc&rv&Call&Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(YbvZ YO9 truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args&ls&sh&entry&last&RS&L&Fr&_&Del&End&Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@memaddrs 64 F)Fr)as De;change(memaddrs entry=memaddrs s)in De.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
assert(Nonempty:~YcBD s).
{ intros(tab' &T' &Zero);unfold Ya in T';rewrite T in T';injection T' as<-.
pose proof(YcBA entry last tab _(eq_trans Ce(proj1 M)) (Arg tab T)ltac:(rewrite Me;exact Zero)Del)as Bad;discriminate Bad. }
unfold YcBE;destruct(classical_dec(YcBD s));[contradiction|].
destruct(classical_dec(YcBD u))as[Empty|Live].
{ unfold YcAy;rewrite(YaXg s tab current T Dom Cell);cbn[ValWord];lia. }
destruct(YcB7 truncate_body(dec_clock s)entry last tab current RS(eq_trans Ce(proj1 M)) (Arg tab T)ltac:(rewrite De;exact Dom)ltac:(unfold Yl;rewrite Me;exact Cell)ltac:(lia)Del)as(after&z&next&Reach&Stored&Paid&Ta&Tail&Mem).
pose proof(f_equal(@memory 64 F)End)as EndMem;change(memory u=memory last)in EndMem.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Loc;exact T).
assert(NotZero:Yl z tab 56<>Word(n2w 0)).
{ intro H;apply Live;exists tab;split;[exact Tu|unfold Yl in*;rewrite EndMem,<-Mem;exact H]. }
destruct(YbXj after z _ Tail)as(nodes&leaf&test&_&_&RootTest).
assert(Bound:YcB8 z tab<=w2n next).
{ destruct(classical_dec(test=n2w 0))as[->|Different].
- destruct(Protect s after z tab next Site M On Reach Ta Stored RootTest Tail);tauto.
- destruct(YcBC after z tab test _ Ta RootTest Different Tail)as[Same|Zero];[unfold YcB8;rewrite Same,Stored;reflexivity|contradiction]. }
destruct(Yl z tab 24)as[actual]eqn:Final;unfold YcB8 in Bound;rewrite Final in Bound;cbn[theWord]in Bound.
assert(U:Yl u tab 24=Word actual)by(unfold Yl in*;rewrite EndMem,<-Mem;exact Final).
assert(Du:memaddrs u(tab+n2w 24)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom).
unfold YcAy;rewrite(YaXg u tab actual Tu Du U),(YaXg s tab current T Dom Cell);cbn[ValWord];lia.
Qed.
Theorem YcBH {F} root(start:state 64 F):YcBF root start ->YbY root start YU1(Yaa9(2^64)).
Proof.
intros Repairs s r t k Site M Run Done Work.
assert(B:k<=7+(7+5268402250320)*YcBE s).
{ eapply(Yn7 YE YO9 truncate_body(fun st j=>reached root start YU1 st/\mapped st/\evaluate(YU1,st)=(r,t) /\j=YcBE st)5268402250320); [|exact(conj Site(conj M(conj Run eq_refl)))|exact Run|exact Done|exact Work].
intros st j w res u(Reached&Map&Loop& ->)G NZ Tick Body OK;split.
- intros h H;exact(YaYQ(dec_clock st)res u h Map Body OK H).
- destruct res as[exit|];[destruct exit;try(unfold YcBE;destruct(classical_dec _);unfold YcAy;lia);exfalso;eapply Yaa8;exact Body|].
assert(Zero:(clock st=?0)=false)by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:Yan YO9 st=true)by(unfold Yan;rewrite G;cbn[ValWord];rewrite Take,Zero;reflexivity).
exists(YcBE u);split;[exact(YcBG root start Repairs st u r t Reached Map On Body Loop Done)|].
split;[eapply reached_child;[exact Reached|eapply while_next_run;[exact G|exact NZ|lia|exact Body|auto]]|].
split;[exact(YI _ _ _ _ Body Map)|split;[|reflexivity]].
change(evaluate(While YO9 truncate_body,st)=(r,t))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord]in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop. }
unfold Yaa9;pose proof(YcAz s);unfold YcBE in B;destruct(classical_dec _);lia.
Qed.
Theorem YcBI {F} root(start:state 64 F):YcBF root start ->YbY root start(Yh guestFn_htab_truncate)(8+Yaa9(2^64)).
Proof.
intro D;apply(YVZ root start YcB1(fun _=>None)).
- intros f ps p sh n L Q;discriminate Q.
- change((forall extra,YcB1 YO9 truncate_body=Some extra ->YbY root start YU1(7+extra)) /\True).
split;[intros extra[= <-];exact(YcBH root start D)|exact I].
- vm_compute;reflexivity.
Qed.
End QaJY.
Module QaJZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Lemma YcBJ {F}(s t:state 64 F)a e r:evaluate(panLang.Store a e,s)=(None,t) ->eval s a=Some(ValWord r) ->exists v,eval s e=Some v.
Proof.
intros E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;destruct(eval s e)as[v|];[exists v;reflexivity|discriminate E].
Qed.
End QaJZ.
Module QaJa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qbe QaR QfR Qqm QJ.
Definition YcBK:=match YaYR with Seq _(Seq p _)=>p|_=>panLang.Skip end.
End QaJa.
Module QQT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 Qbe QaR QfR Qqm QJ QaJa Qoa.
Definition YEE:=word 64 ->word_lab 64.
Definition YR3(mem:YEE)addr(val:word 64):YEE:=combin.UPDATE addr(Word val)mem.
Lemma YcBL {F}(s t:state 64 F)a e addr val:eval s a=Some(ValWord addr) ->eval s e=Some(ValWord val) ->evaluate(panLang.Store a e,s)=(None,t) ->memory t=YR3(memory s)addr val.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Definition YcBM(m:YEE)(tab nodes parent grand:word 64):=if bool_decide(grand=n2w 0)then(tab+n2w 56)%w else let left:=Yb1 nodes grand(n2w 8)in if bool_decide(theWord(m left)=parent)then left else Yb1 nodes grand(n2w 16).
Lemma YcBN {F}(s t:state 64 F)tab nodes parent grand sib:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "p")parent ->Ya s(strlit "g")grand ->Ya s(strlit "s")sib ->evaluate(YcBK,s)=(None,t) ->memory t=YR3(memory s)(YcBM(memory s)tab nodes parent grand)sib.
Proof.
intros T N P G S Run;let c:=eval hnf in YcBK in change(evaluate(c,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite G in Run;cbn[ValWord asm.word_cmp]in Run.
unfold YcBM;destruct(bool_decide(grand=n2w 0))eqn:E.
- exact(YcBL s t _ _ _ _(Ybg _ _ _(n2w 56)T) (S:eval s(Var Local(strlit "s"))=_)Run).
- lazymatch type of Run with context[If ?guard ?yes ?no]=>change(evaluate(If guard yes no,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s guard)as[[[w]| |]|]eqn:Read;try discriminate Run end.
lazymatch type of Read with eval _(Cmp _ ?lhs _)=_=>change((match eval s lhs,FLOOKUP(locals s)(strlit "p")with Some(Val(Word x)),Some(Val(Word y))=>Some(ValWord(if bool_decide(x=y)then n2w 1 else n2w 0))|_,_=>None end)=Some(ValWord w))in Read;destruct(eval s lhs)as[[[v]| |]|]eqn:Left;try discriminate Read end.
rewrite P in Read;cbn[ValWord asm.word_cmp]in Read.
pose proof(YaYT s(strlit "g")nodes grand 8(theWord(memory s(Yb1 nodes grand(n2w 8))))_ N G ltac:(unfold YfQ;destruct(memory s _);reflexivity)Left)as Eq;injection Eq as ->.
destruct(bool_decide(theWord(memory s(Yb1 nodes grand(n2w 8)))=parent));injection Read as<-; [exact(YcBL s t _ _ _ _(YDC s _ nodes grand(n2w 8)N G) (S:eval s(Var Local(strlit "s"))=_)Run)|exact(YcBL s t _ _ _ _(YDC s _ nodes grand(n2w 16)N G) (S:eval s(Var Local(strlit "s"))=_)Run)].
Qed.
End QQT.
Module QaJb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil QaO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import QaN Qmk Qe2 Qbe QaR QfR Qqm QJ QgB Qdb Qqj QQT QaJZ.
Lemma YcBO {F}(s t:state 64 F)a addr tab off:Ya s(strlit "t")tab ->eval s a=Some(ValWord addr) ->evaluate(panLang.Store a(Ye3 off),s)=(None,t) ->memory t=YR3(memory s)addr(theWord(memory s(tab+n2w off)%w)).
Proof.
intros T A E;destruct(YcBJ _ _ _ _ _ E A)as(v&Read);destruct(Yg4 _ _ _ Read)as(w& ->).
assert(C:memory s(tab+n2w off)%w=Word(theWord(memory s(tab+n2w off)%w)))by(destruct(memory s _);reflexivity).
pose proof(YbFY s _ tab off _ w T C Read)as ->.
exact(YcBL s t _ _ _ _ A Read E).
Qed.
Definition YcBP(m:YEE)tab nodes parent grand sibling:=let m1:=YR3 m(Yb1 nodes sibling(n2w 0))grand in let m2:=YR3 m1(YcBM m1 tab nodes parent grand)sibling in let head:=(tab+n2w 72)%w in let m3:=YR3 m2(Yb1 nodes parent(n2w 0))(theWord(m2 head))in YR3 m3 head parent.
Theorem YcBQ {F}(s t:state 64 F)tab nodes parent grand sibling:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "p")parent ->Ya s(strlit "g")grand ->Ya s(strlit "s")sibling ->evaluate(YaYR,s)=(None,t) ->memory t=YcBP(memory s)tab nodes parent grand sibling.
Proof.
intros T N P G S Run;destruct(Yqr _ _ _ _ Run)as(u&First&Body).
destruct(Yqr _ _ _ _ Body)as(v&Second&Next).
destruct(Yqr _ _ _ _ Next)as(z&Third&Last).
pose proof(YcBL _ _ _ _ _ _(YDC s _ nodes sibling(n2w 0)N S)(G:eval s(Var Local(strlit "g"))=_)First)as M1.
pose proof(proj1(Ybm _ _ _ _ First))as Lu.
assert(Lv:forall key,FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key;lazymatch type of Second with evaluate(?cmd,_)=_=>rewrite(Ybf key cmd eq_refl _ _ _ Second I),Lu;reflexivity end. }
assert(U:forall key w,Ya s key w ->Ya u key w)by(unfold Ya;intros;rewrite Lu;assumption).
pose proof(YcBN u v tab nodes parent grand sibling(U _ _ T)(U _ _ N)(U _ _ P)(U _ _ G)(U _ _ S)Second)as M2.
assert(V:forall key w,Ya s key w ->Ya v key w)by(unfold Ya;intros;rewrite Lv;assumption).
pose proof(YcBO _ _ _ _ tab 72(V _ _ T) (YDC v _ nodes parent(n2w 0)(V _ _ N)(V _ _ P))Third)as M3.
pose proof(proj1(Ybm _ _ _ _ Third))as Lz.
assert(Z:forall key w,Ya s key w ->Ya z key w)by(unfold Ya;intros;rewrite Lz,Lv;assumption).
pose proof(YcBL _ _ _ _ _ _(Ybg z _ tab(n2w 72)(Z _ _ T))(Z _ _ P:eval z(Var Local(strlit "p"))=_)Last)as M4.
rewrite M4,M3,M2,M1;reflexivity.
Qed.
End QaJb.
Module QaJc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qao Qab QaO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QcG.
Import asm.
Import QVE QaN Qmk QV8 Qe2 Qbe QaR QfR Qqm QJ QaJb QQT QkS.
Definition YYk(m:YEE)tab nodes leaf:=let head:=(tab+n2w 72)%w in YR3(YR3 m(Yb1 nodes leaf(n2w 0))(theWord(m head)))head leaf.
Lemma YcBR {F}(s t:state 64 F)tab nodes leaf ret:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->evaluate(YaY7,s)=(Some(panSem.Return ret),t) ->memory t=YYk(memory s)tab nodes leaf.
Proof.
intros T N L Run;destruct(YcV _ _ _ _ _ _ Run)as(u&First&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(z&Second&End).
pose proof(YcBO s u _ _ tab 72 T(YDC s _ nodes leaf(n2w 0)N L)First)as M1.
pose proof(proj1(Ybm _ _ _ _ First))as Lu.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:eval u(Var Local(strlit "leaf"))=Some(ValWord leaf))by(cbn[eval];rewrite Lu;exact L).
pose proof(YcBL u z _ _ _ _(Ybg u _ tab(n2w 72)Tu)Le Second)as M2.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(memory z=YYk(memory s)tab nodes leaf);rewrite M2,M1;reflexivity.
Qed.
Theorem YcBS {F} (s t:state 64 F)tab nodes leaf p g left right:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->YfQ s nodes leaf 0 p ->YfQ s nodes p 0 g ->YfQ s nodes p 8 left ->YfQ s nodes p 16 right ->evaluate(YaY6,s)=(None,t) ->memory t=YcBP(memory s)tab nodes p g(if bool_decide(left=leaf)then right else left).
Proof.
intros T B L Mp Mg Ml Mr E.
destruct(YaYV _ _ _ _ _ _ _ B L Mp Mg Ml E)as(z&R&Mz).
set(pre:=YaYU s p g left)in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(YaYS,pre))as[[r|]u]eqn:U in R;[discriminate R|].
assert(B0:Ya pre(strlit "nodes")nodes)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact B).
assert(T0:Ya pre(strlit "t")tab)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact T).
assert(L0:Ya pre(strlit "leaf")leaf)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);exact L).
assert(P0:Ya pre(strlit "p")p)by(unfold pre,YaYU;repeat(apply Yat;[discriminate|]);apply YaT).
assert(G0:Ya pre(strlit "g")g)by(unfold pre,YaYU;apply Yat;[discriminate|apply YaT]).
assert(S0:Ya pre(strlit "s")left)by apply YaT.
pose proof(YaYW _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U)as ->.
destruct(bool_decide(left=leaf)).
- set(new:=set_var(strlit "s") (ValWord right)pre)in R.
rewrite<-Mz;apply(YcBQ new z tab nodes p g right);try(apply Yat;[discriminate|assumption]);[apply YaT|exact R].
- rewrite<-Mz;exact(YcBQ pre z tab nodes p g left T0 B0 P0 G0 S0 R).
Qed.
Definition YcBT(m:YEE)tab nodes leaf:=let index:=fun i off=>theWord(m(Yb1 nodes i(n2w off)))in let parent:=index leaf 0 in let grand:=index parent 0 in let left:=index parent 8 in let sibling:=if bool_decide(left=leaf)then index parent 16 else left in YYk(YcBP m tab nodes parent grand sibling)tab nodes leaf.
Theorem YcBU {F}(s t:state 64 F)tab nodes leaf val:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->eval s YaY4=Some(ValWord(n2w 0)) ->evaluate(YaY0,s)=(Some(panSem.Return val),t) ->memory t=YcBT(memory s)tab nodes leaf.
Proof.
intros T B L Guard E;set(test:=n2w 0:word 64)in Guard;assert(No:negb(bool_decide(test=n2w 0))=false)by reflexivity.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Guard in E;cbn[ValWord]in E;rewrite No in E.
destruct(evaluate(YaY6,s))as[[r|]u]eqn:Rep in E.
{ injection E as -> ->;exact(False_ind _(YiD YaY6 eq_refl _ _ _ Rep)). }
pose proof(YcBS _ _ tab nodes leaf _ _ _ _ T B L(YbXc s nodes leaf 0)(YbXc s nodes _ 0)(YbXc s nodes _ 8)(YbXc s nodes _ 16)Rep)as Mid.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Ybf(strlit "t")YaY6 eq_refl _ _ _ Rep Logic.I);exact T).
assert(Lu:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite(Ybf(strlit "leaf")YaY6 eq_refl _ _ _ Rep Logic.I);exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite(Ybf(strlit "nodes")YaY6 eq_refl _ _ _ Rep Logic.I);exact B).
rewrite(YcBR u t tab nodes leaf val Tu Bu Lu E),Mid;reflexivity.
Qed.
End QaJc.
Module QaJd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QQT.
Lemma YyQ(m:YEE)slot addr val:slot<>addr ->YR3 m addr val slot=m slot.
Proof. intro D;unfold YR3;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
Lemma put_at(m:YEE)addr val:YR3 m addr val addr=Word val.
Proof. unfold YR3;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
End QaJd.
Module QaJe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QQT.
Definition YcBV(m:YEE)nodes leaf:=theWord(m(Yb1 nodes leaf(n2w 0))).
Definition YcBW(m:YEE)nodes leaf parent:=let left:=theWord(m(Yb1 nodes parent(n2w 8)))in if bool_decide(left=leaf)then theWord(m(Yb1 nodes parent(n2w 16)))else left.
End QaJe.
Module QaJf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Section RepairValues.
Variable P:word 64 ->Prop.
End RepairValues.
End QaJf.
Module QaJg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Section Parents.
Variable P:word 64 ->Prop.
End Parents.
End QaJg.
Module QaJh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QcG.
Import asm.
Import QVE QaN Qmk QV8 QaR QfR Qqm QJ QQT QaJc.
Theorem YcBX {F}(s t:state 64 F)tab nodes leaf test ret:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->eval s YaY4=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=true ->evaluate(YaY0,s)=(Some(panSem.Return ret),t) ->memory t=YYk(YR3(memory s)(tab+n2w 56)%w(n2w 0))tab nodes leaf.
Proof.
intros T B L G Yes E.
change(evaluate(Seq(If YaY4(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaY6)YaY7,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
cbn[ValWord]in E;rewrite Yes in E.
destruct(evaluate(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s))as[[r|]u]eqn:Put in E.
{ injection E as -> ->;exact(False_ind _(YiD(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))eq_refl _ _ _ Put)). }
destruct(Ybm _ _ _ _ Put)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite Lu;exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
rewrite(YcBR u t tab nodes leaf ret Tu Bu Le E).
rewrite(YcBL s u _ _ _ _(Ybg s _ tab(n2w 56)T) (eq_refl:eval s(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))Put);reflexivity.
Qed.
End QaJh.
Module QaJi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QaI.
Import asm.
Import QVE QaN Qmk Qe2 Qbe QaR QfR Qqm QJ QQT QaJd QaAi QaL QeM QsX QaAf.
Definition YcBY(m:YEE)nodes order pos last moved:=if bool_decide(pos=last)then m else YR3(YR3 m(YfR order pos)moved)(Yb1 nodes moved(n2w 16))pos.
Theorem YcBZ {F} (s t:state 64 F)tab nodes order pos last moved:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "count")last ->Yao s tab 48 order ->memory s(YfR order last)=panSem.Word moved ->evaluate(Y5p,s)=(None,t) ->memory t=YcBY(memory s)nodes order pos last moved.
Proof.
intros T B P C[D Ord]Old Run.
destruct(decide(pos=last))as[->|Ne].
{ rewrite(YbXN s last P C)in Run;injection Run as<-;unfold YcBY;destruct(bool_decide(last=last))eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true)by(apply bool_decide_spec;reflexivity);congruence]. }
rewrite YbXa,evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite P,C in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(YbXZ,s)=(None,t))in Run.
destruct(YdW _ _ _ _ _ _ Run)as(ptr&fin&Read&Next& ->).
change(eval s(Ye3 48)=Some ptr)in Read;rewrite(Ydt _ _ _ _ T D Ord)in Read;injection Read as<-.
set(one:=set_var(strlit "order")(ValWord order)s)in*.
destruct(YdW _ _ _ _ _ _ Next)as(v&out&Read&Stores& ->).
assert(Co:Ya one(strlit "count")last)by(apply Yat;[discriminate|exact C]).
change(eval one(panLang.Load One(YbXV(strlit "count")))=Some v)in Read.
cbn[eval]in Read;rewrite(YbXW one order _ last(YaT _ _ _)Co)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
change(memory one)with(memory s)in Read;rewrite Old in Read;injection Read as<-.
set(two:=set_var(strlit "moved")(ValWord moved)one)in*.
assert(O:Ya two(strlit "order")order)by(apply Yat;[discriminate|apply YaT]).
assert(P2:Ya two(strlit "pos")pos)by(repeat(apply Yat;[discriminate|]);exact P).
assert(B2:Ya two(strlit "nodes")nodes)by(repeat(apply Yat;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn[YbXX Y5p YaXz site Yh guestFn_htab_del panLang.body evaluate_body]in Stores;rewrite fix_clock_evaluate in Stores.
change(set_var(strlit "moved")(Val(Word moved))one)with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two))as[[rr|]u]eqn:First in Stores end;try discriminate Stores.
destruct(YbQ two u _(Var Local(strlit "moved"))_ _(YbXW two order _ pos O P2) (YaT _ _ _)First)as(_&Written&Rest).
pose proof(proj1(Ybm _ _ _ _ First))as L.
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite L;exact B2).
assert(Mu:Ya u(strlit "moved")moved)by(unfold Ya;rewrite L;exact(YaT one _ _)).
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite L;exact P2).
destruct(YbQ u out _(Var Local(strlit "pos"))_ _(YDC u _ _ _(n2w 16)Bu Mu)Pu Stores)as(_&Second&Frame).
unfold YcBY;destruct(bool_decide(pos=last))eqn:Q;[apply bool_decide_spec in Q;contradiction|].
change(memory out=YR3(YR3(memory s)(YfR order pos)moved)(Yb1 nodes moved(n2w 16))pos).
apply functional_extensionality;intro x;destruct(decide(x=Yb1 nodes moved(n2w 16)))as[->|A];[rewrite put_at;exact Second|rewrite YyQ,Frame by exact A].
destruct(decide(x=YfR order pos))as[->|B'];[rewrite put_at;exact Written|rewrite YyQ,Rest by exact B';reflexivity].
Qed.
End QaJi.
Module Qbu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import QVE Qmk QaR QfR Qqm QJ QQT QaAi QeM QaAf QaJi.
Definition Y8(m:YEE)tab off:=theWord(m(tab+n2w off)%w).
Definition YcBa(m:YEE)tab nodes pos last:=let order:=Y8 m tab 48 in YcBY m nodes order pos last(theWord(m(YfR order last))).
Lemma YcBb {F}(s:state 64 F)tab off v:Ya s(strlit "t")tab ->eval s(Ye3 off)=Some v ->memaddrs s(tab+n2w off)%w.
Proof. intros T R;unfold Ye3 in R;cbn[eval]in R;rewrite(Ybg s _ tab(n2w off)T)in R.
cbn[ValWord mem_load mem_load_f is_wf_shape]in R;destruct(classical_dec _)in R;[assumption|discriminate].
Qed.
Lemma loaded_word(m:YEE)addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Theorem YcBc {F}(s t:state 64 F)tab nodes pos last:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "count")last ->evaluate(Y5p,s)=(None,t) ->memory t=YcBa(memory s)tab nodes pos last.
Proof.
intros T B P C Run;unfold YcBa.
destruct(bool_decide(pos=last))eqn:Same.
- apply bool_decide_spec in Same;subst pos;rewrite(YbXN s last P C)in Run;injection Run as<-.
unfold YcBY;destruct(bool_decide(last=last))eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true)by(apply bool_decide_spec;reflexivity);congruence].
- assert(D:memaddrs s(tab+n2w 48)%w).
{ pose proof Run as Arm;rewrite YbXa,evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite P,C in Arm;cbn[ValWord word_cmp]in Arm;rewrite Same in Arm.
change(evaluate(YbXZ,s)=(None,t))in Arm;destruct(YdW _ _ _ _ _ _ Arm)as(v&u&Read&_).
exact(YcBb s tab 48 v T Read). }
apply(YcBZ s t tab);try assumption;[split;[exact D|apply loaded_word]|apply loaded_word].
Qed.
End Qbu.
Module QaJj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import QVE Qmk QV8 QaR QfR Qqm QJ QaAk QQT QaJc QaJh Qbu.
Definition YcBd(m:YEE)tab nodes leaf:=if bool_decide(leaf=Y8 m tab 56)then YYk(YR3 m(tab+n2w 56)%w(n2w 0))tab nodes leaf else YcBT m tab nodes leaf.
Lemma YcBe {F}(s:state 64 F)tab leaf test:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->eval s YaY4=Some(ValWord test) ->test=if bool_decide(leaf=Y8(memory s)tab 56)then n2w 1 else n2w 0.
Proof.
intros T L G;change(eval s(Cmp Equal(Var Local(strlit "leaf"))(Ye3 56))=Some(ValWord test))in G.
cbn[eval]in G;rewrite L in G;unfold Ye3 in G;cbn[eval]in G;rewrite(Ybg s _ tab(n2w 56)T)in G.
cbn[ValWord mem_load mem_load_f is_wf_shape]in G;destruct(classical_dec _)in G;try discriminate.
unfold Y8;destruct(memory s(tab+n2w 56)%w)as[w];cbn[theWord word_cmp]in*;destruct(bool_decide(leaf=w));injection G as<-;reflexivity.
Qed.
Theorem YcBf {F}(s t:state 64 F)tab nodes leaf ret:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->evaluate(YaY0,s)=(Some(panSem.Return ret),t) ->memory t=YcBd(memory s)tab nodes leaf.
Proof.
intros T B L E;destruct(YbXj _ _ _ E)as(_&_&test&_&_&G).
pose proof(YcBe s tab leaf test T L G)as R;unfold YcBd.
destruct(bool_decide(leaf=Y8(memory s)tab 56));subst test.
- exact(YcBX s t _ _ _ _ _ T B L G eq_refl E).
- exact(YcBU s t _ _ _ _ T B L G E).
Qed.
End QaJj.
Module QaJk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qao Qab Qa1 Qil QaO.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QcG.
Import asm.
Import QVE QaN Qmk Qbe QaR QfR Qqm QJ QQT QsX QaO QaJj Qbu.
Definition YcBg(m:YEE)tab nodes pos leaf:=let last:=(Y8 m tab 24-n2w 1)%w in let shuffled:=YcBa m tab nodes pos last in YcBd(YR3 shuffled(tab+n2w 24)%w last)tab nodes leaf.
Theorem YcBh {F}(s t:state 64 F)tab nodes pos leaf ret:Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "leaf")leaf ->evaluate(YaXz,s)=(Some(panSem.Return ret),t) ->memory t=YcBg(memory s)tab nodes pos leaf.
Proof.
intros T B P L Run;rewrite YaY2 in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(next&finish&V&Rest& ->).
cbn[YaY1 eval extra.OPT_MMAP]in V.
destruct(eval s(Ye3 24))as[value|]eqn:Read;[|discriminate V].
assert(D:memaddrs s(tab+n2w 24)%w)by exact(YcBb s tab 24 value T Read).
rewrite(Ydt s tab 24(Y8(memory s)tab 24)T D(loaded_word _ _))in Read;injection Read as<-;injection V as<-.
set(last:=(Y8(memory s)tab 24-n2w 1)%w)in*;set(start:=set_var(strlit "count")(ValWord last)s)in*.
assert(C:Ya start(strlit "count")last)by apply YaT.
assert(T0:Ya start(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(B0:Ya start(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(P0:Ya start(strlit "pos")pos)by(apply Yat;[discriminate|exact P]).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y5p,start))as[[r|]x]eqn:Sh in Rest.
{ injection Rest as -> ->;exact(False_ind _(YiD Y5p eq_refl _ _ _ Sh)). }
pose proof(YcBc _ _ _ _ _ _ T0 B0 P0 C Sh)as Mid.
assert(Cx:Ya x(strlit "count")last)by(unfold Ya;rewrite(Ybf(strlit "count")Y5p eq_refl _ _ _ Sh I);exact C).
assert(Tx:Ya x(strlit "t")tab)by(unfold Ya;rewrite(Ybf(strlit "t")Y5p eq_refl _ _ _ Sh I);exact T0).
destruct(YcV _ _ _ _ _ _ Rest)as(y&Put&Tail).
pose proof(YcBL x y _(Var Local(strlit "count"))_ _(Ybg x _ tab(n2w 24)Tx)Cx Put)as Store.
pose proof(proj1(Ybm _ _ _ _ Put))as Ly.
assert(Ty:Ya y(strlit "t")tab)by(unfold Ya;rewrite Ly;exact Tx).
assert(By:Ya y(strlit "nodes")nodes)by(unfold Ya;rewrite Ly,(Ybf(strlit "nodes")Y5p eq_refl _ _ _ Sh I);exact B0).
assert(Ly':Ya y(strlit "leaf")leaf)by(unfold Ya;rewrite Ly,(Ybf(strlit "leaf")Y5p eq_refl _ _ _ Sh I);apply Yat;[discriminate|exact L]).
change(memory finish=YcBg(memory s)tab nodes pos leaf).
rewrite(YcBf _ _ _ _ _ _ Ty By Ly' Tail),Store,Mid;reflexivity.
Qed.
End QaJk.
Module QaJl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import QVE Qmk Qe2 Qbe QaR QfR Qqm QJ QQT QsX Qbu QaJk.
Definition YIP(m:YEE)tab leaf:=let nodes:=Y8 m tab 40 in let pos:=theWord(m(Yb1 nodes leaf(n2w 16)))in YcBg m tab nodes pos leaf.
Definition YcBi:=Dec(strlit "nodes")One(Ye3 40) (Dec(strlit "pos")One(panLang.Load One(YIE(strlit "leaf")(n2w 16)))YaXz).
Lemma YcBj {F}(s:state 64 F)nodes v:Ya s(strlit "nodes")nodes ->eval s(panLang.Load One(YIE(strlit "leaf")(n2w 16)))=Some v ->exists leaf,Ya s(strlit "leaf")leaf/\ v=ValWord(theWord(memory s(Yb1 nodes leaf(n2w 16)))).
Proof.
intros B Read;destruct(FLOOKUP(locals s)(strlit "leaf"))as[[[leaf]| | ]|]eqn:L;try solve[cbn[YIE eval extra.OPT_MMAP]in Read;rewrite B,L in Read;discriminate].
exists leaf;split;[exact L|];cbn[eval]in Read;rewrite(YDC s _ nodes leaf(n2w 16)B L)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate.
destruct(memory s(Yb1 nodes leaf(n2w 16)));injection Read as<-;reflexivity.
Qed.
Lemma YcBk {F}(s t:state 64 F)tab:code s=Yi ->Ya s(strlit "t")tab ->evaluate(YcBi,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists leaf,Ya s(strlit "leaf")leaf/\ memory t=YIP(memory s)tab leaf.
Proof.
intros C T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ptr&a&Read&Body& ->).
assert(D:memaddrs s(tab+n2w 40)%w)by exact(YcBb s tab 40 ptr T Read).
set(nodes:=Y8(memory s)tab 40).
rewrite(Ydt s tab 40 nodes T D(loaded_word _ _))in Read;injection Read as<-.
set(u:=set_var(strlit "nodes")(ValWord nodes)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(pos&z&Slot&Tail& ->).
destruct(YcBj u nodes pos(YaT _ _ _)Slot)as(leaf&L& ->).
set(w:=theWord(memory u(Yb1 nodes leaf(n2w 16))))in*;set(start:=set_var(strlit "pos")(ValWord w)u)in*.
exists leaf;split;[unfold u,Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;exact L|];change(memory z=YIP(memory s)tab leaf).
apply(YcBh start z tab nodes w leaf(ValWord(n2w 1)));try exact Tail;first[apply YaT|apply Yat;[discriminate|first[apply YaT|exact L|apply Yat;[discriminate|exact T]]]].
Qed.
End QaJl.
Module QaJm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qax.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsz QdL.
Import asm.
Import Qmk Qbe QaR QfR Qqm QJ QaJl QaAh.
Theorem YcBl {F}(s t:state 64 F)tab:code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists(findst z:state 64 F)leaf,Ya findst(strlit "t")tab/\ Yj findst=Yj s/\leaf<>n2w 0/\ evaluate(Yh guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\memory t=YIP(memory s)tab leaf.
Proof.
intros Code T Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in*end.
assert(W:exists i,val=ValWord i).
{ destruct val as[[i]|fs|lab fs];[exists i;reflexivity| |];rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;discriminate Tail. }
destruct W as[i ->].
pose proof(YzD findst z _ Code Call)as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st)in Tail end.
assert(ReadZero:Ya checked(strlit "leaf")(n2w 0))by apply YaT.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval]in Tail;rewrite ReadZero in Tail;cbn[ValWord word_cmp]in Tail.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;destruct(_<=?_)in Tail;discriminate Tail. }
apply YbXS in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys&last3&_&K& ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in*end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")i)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ybc _ _ _ _ _ _ _ _ K)as(args&body&env&shape&result&cmp&out&_&Look&Compare&Body& ->).
assert(Fn2:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in*end.
pose proof(YZx cmpentry cmp _ Ck Compare)as F2.
apply YbXS in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in*end.
assert(Fr:Yj compared=Yj s)by(change(Yj cmp=Yj s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yat;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")i)by(apply Yat;[discriminate|exact Ik]).
destruct(YcBk compared out tab(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Ck)Tc Body)as(leaf&Got&Final).
unfold Ya in Got;rewrite Ic in Got;injection Got as<-.
exists findst,z,i;split;[reflexivity|split;[reflexivity|split;[exact Nonzero|split;[exact Call|]]]].
change(memory out=YIP(memory s)tab i);rewrite Mem in Final;exact Final.
Qed.
End QaJm.
Module QaJn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 Q7x Qbe QaR Qh3 QkS.
Lemma YcBm {F}(s:state 64 F)nodes i key off:Ya s(strlit "nodes")nodes ->Ya s key i ->eval s(panLang.Load One(YIE key(n2w off)))=if classical_dec(memaddrs s(Yb1 nodes i(n2w off)))then Some(ValWord(Yk5 s nodes i off))else None.
Proof.
intros B I;cbn[eval];rewrite(YDC s key nodes i(n2w off)B I);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[Dom|Missing];try reflexivity.
unfold Yk5;destruct(memory s _);reflexivity.
Qed.
Lemma YcBn {F}(s t:state 64 F)nodes i r:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->evaluate(leaf_body,s)=(r,t) ->r<>Some Error ->Ylz s nodes i 24(Yk5 s nodes i 24).
Proof.
intros B I Run Good;split;[apply YbXc|].
pose proof(YcBm s nodes i(strlit "n")24 B I)as Read;destruct(classical_dec _)as[D|Missing];[exact D|].
unfold leaf_body,Yh,guestFn_htab_find_leaf in Run;cbn[panLang.body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;unfold YIE in Read;rewrite Read in Run;injection Run as<- <-;contradiction.
Qed.
Lemma YcBo {F} (s t:state 64 F)nodes i off r:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->evaluate(Assign Local(strlit "n")(panLang.Load One(YIE(strlit "n")(n2w off))),s)=(r,t) ->Ykp r=true ->t=set_var(strlit "n")(ValWord(Yk5 s nodes i off))s.
Proof. intros B I E Rep;pose proof(YcBm s nodes i(strlit "n")off B I)as Read.
destruct(classical_dec _)in Read;[eapply YaYX;eassumption|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Read in E;injection E as<- <-;discriminate Rep].
Qed.
Lemma YcBp {F}(s t:state 64 F)nodes i bits r:Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "keybits")bits ->evaluate(leaf_body,s)=(r,t) ->Ykp r=true ->Yk5 s nodes i 24<>bits/\ (t=set_var(strlit "n")(ValWord(Yk5 s nodes i 8))s \/t=set_var(strlit "n")(ValWord(Yk5 s nodes i 16))s).
Proof.
intros B I Bits E Repeats;set(b:=Yk5 s nodes i 24)in*.
assert(Good:r<>Some Error)by(intro R;subst;discriminate Repeats).
destruct(YcBn _ _ _ _ _ B I E Good)as[Val Dom].
pose proof(YaYY s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YIE in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|injection E as<- <-;discriminate Repeats].
set(u:=set_var(strlit "b") (ValWord b)s)in*.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaT.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yat;[discriminate|exact Bits]).
change(set_locals(locals s|+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;cbn[evaluate_body]in Body.
injection Body as<- <-;discriminate Repeats.
- assert(Diff:b<>bits)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
split;[exact Diff|].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
assert(N:Ya u(strlit "nodes")nodes)by(apply Yat;[discriminate|exact B]).
assert(J:Ya u(strlit "n")i)by(apply Yat;[discriminate|exact I]).
destruct(eval u _)as[[[v]|xs|nm xs]|]in Body;try(injection Body as<- <-;discriminate Repeats).
destruct(negb _)in Body.
+left;pose proof(YcBo u z nodes i 8 r N J Body Repeats)as ->;apply Ya5g;discriminate.
+right;pose proof(YcBo u z nodes i 16 r N J Body Repeats)as ->;apply Ya5g;discriminate.
Qed.
End QaJn.
Module QaJo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 Q7x Qbe QaR QU9 QaAg QaJn QQT.
Definition Ygl(m:YEE)nodes i off:=theWord(m(Yb1 nodes i(n2w off))).
Fixpoint check_lookup_tree(depth:nat)(m:YEE)nodes bits(accept:word 64->bool)i:bool:=if bool_decide(i=n2w 0)then true else if bool_decide(Ygl m nodes i 24=bits)then accept i else match depth with O=>false|S d=>check_lookup_tree d m nodes bits accept(Ygl m nodes i 8) &&check_lookup_tree d m nodes bits accept(Ygl m nodes i 16)end.
Lemma YcBq {F}(s t:state 64 F)nodes bits accept depth i:Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->check_lookup_tree depth(memory s)nodes bits accept i=true ->evaluate(YBI,s)=(None,t) ->exists leaf,Ya t(strlit "n")leaf/\(leaf=n2w 0 \/accept leaf=true).
Proof.
remember(clock s)as fuel;revert s i depth Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i depth ->B K I Check Run;change YBI with(While(YCX(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YCX eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as<-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:Ykp res=true ->exists child d,Ya u(strlit "n")child/\Ya u(strlit "nodes")nodes/\Ya u(strlit "keybits")bits/\ check_lookup_tree d(memory u)nodes bits accept child=true).
{ intro Rep;destruct(YcBp(dec_clock s)u _ _ _ _ B I K E Rep)as(Diff&Link).
assert(Other:bool_decide(Ygl(memory s)nodes i 24=bits)=false).
{ destruct(bool_decide(Ygl(memory s)nodes i 24=bits))eqn:Q;[apply bool_decide_spec in Q;exfalso;exact(Diff Q)|reflexivity]. }
destruct depth as[|d];cbn[check_lookup_tree]in Check;rewrite Zero,Other in Check;try discriminate Check.
apply Bool.andb_true_iff in Check as[L H];destruct Link as[->| ->].
all:lazymatch goal with|-context[set_var _(ValWord ?child)_]=>exists child,d end.
all:split;[apply YaT|split;[apply Yat;[discriminate|exact B]|split;[apply Yat;[discriminate|exact K]|first[exact L|exact H]]]]. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child&d&J&B' &K' &Ch);exact(IH _ Step u child d eq_refl B' K' J Ch Run)].
injection Run as<-;exists i;split;[unfold Ya;rewrite(YbXP _ _(strlit "n")ltac:(discriminate)E);exact I|right].
pose proof(YbXo(dec_clock s)u _ _ _ _ B I K(YcBn(dec_clock s)u _ _ _ B I E ltac:(discriminate))E)as Same.
assert(At:bool_decide(Ygl(memory s)nodes i 24=bits)=true)by(apply bool_decide_spec;exact Same).
destruct depth;cbn[check_lookup_tree]in Check;rewrite Zero,At in Check;exact Check.
Qed.
End QaJo.
Module QaJp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Q7x Qbe QaR QaJo Qbu QsX Q2j QaA.
Lemma YcBr {F}(s:state 64 F)tab off v:Ya s(strlit "t")tab ->eval s(Ye3 off)=Some v ->v=ValWord(Y8(memory s)tab off).
Proof.
intros T R;pose proof(YcBb _ _ _ _ T R)as D;rewrite(Ydt s tab off _ T D(loaded_word _ _))in R;injection R as<-;reflexivity.
Qed.
Definition YcBs depth m tab accept:=check_lookup_tree depth m(Y8 m tab 40) ((Y8 m tab 0)*n2w 8)%w accept(Y8 m tab 56).
Theorem YcBt {F}(s t:state 64 F)tab ret depth accept:Ya s(strlit "t")tab ->YcBs depth(memory s)tab accept=true ->evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->exists i,ret=ValWord i/\(i=n2w 0 \/accept i=true).
Proof.
intros T Check E;set(bytes:=Y8(memory s)tab 0);set(nodes:=Y8(memory s)tab 40);set(root:=Y8(memory s)tab 56).
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits&last&Read&Body& ->).
change(eval s YaYg=Some bits)in Read;unfold YaYg in Read;cbn[eval extra.OPT_MMAP]in Read.
destruct(eval s(Ye3 0))as[v|]eqn:V;[|discriminate Read].
pose proof(YcBr _ _ _ _ T V)as ->;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as<-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in*.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr&mid&Read&Tail& ->).
change(eval one(Ye3 40)=Some ptr)in Read;pose proof(YcBr one tab 40 ptr ltac:(apply Yat;[discriminate|exact T])Read)as ->.
clear Read;change(Y8(memory one)tab 40)with nodes in*;set(two:=set_var(strlit "nodes")(ValWord nodes)one)in*.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i&fin&Read&Run& ->).
change(eval two(Ye3 56)=Some i)in Read;pose proof(YcBr two tab 56 i ltac:(repeat(apply Yat;[discriminate|]);exact T)Read)as ->.
change(Y8(memory two)tab 56)with root in*;set(entry:=set_var(strlit "n")(ValWord root)two)in*.
destruct(YdA YBI(panLang.Return(Var Local(strlit "n")))entry fin ret ltac:(intros a b w R;exact(proj2(Y60(strlit "t")YBI eq_refl a b _ R)))Run)as(u&Loop&End).
destruct(YcBq entry u nodes(bytes*n2w 8)%w accept depth root ltac:(apply Yat;[discriminate|apply YaT])ltac:(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]) (YaT _ _ _)Check Loop)as(leaf&L&Good).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as<- _;exists leaf;auto|discriminate End].
Qed.
End QaJp.
Module QaJq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QKD QQ Qbt QaR Qap Qaz QfR Qqm QJ QaJO Qkd QaFs.
Import QQT QaJm QaJl Qbu QaJp.
Fixpoint check_rollback_run(passes depth:nat)(m:YEE)tab(saved:word 64):bool:=if w2n(Y8 m tab 24)<=? w2n saved then true else match passes with O=>false|S remaining=>YcBs depth m tab(fun leaf=>check_rollback_run remaining depth(YIP m tab leaf)tab saved)end.
Lemma YcBu {F}(s:state 64 F)tab saved v:Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->eval s YO9=Some(ValWord v) ->v<>n2w 0 -> (w2n(Y8(memory s)tab 24)<=?w2n saved)=false.
Proof.
intros T N G NZ;destruct(YcB0 s v G NZ)as(tab' &n' &current&T' &N' &Dom&Cell&Above).
unfold Ya in T',N';rewrite T in T';rewrite N in N';injection T' as<-;injection N' as<-.
unfold Y8;unfold Yl in Cell;rewrite Cell;apply N.leb_gt;exact Above.
Qed.
Lemma YcBv {F}(s u finish:state 64 F)tab saved depth n r:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->Yan YO9 s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YU1,s)=(r,finish) ->r<>Some TimeOut ->YcBs depth(memory s)tab(fun leaf=>check_rollback_run n depth(YIP(memory s)tab leaf)tab saved)=true ->Ya u(strlit "t")tab/\Ya u(strlit "n")saved/\ check_rollback_run n depth(memory u)tab saved=true.
Proof.
intros M T N On Body Loop Done Checked.
destruct(Yb77 truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc&rv&Call&Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(YbvZ YO9 truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args&ls&sh&entry&last&RS&C&Fr&_&Del&End&Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
destruct(YcBl entry last tab(eq_trans Ce(proj1 M))(Arg tab T)Del)as(findst&z&leaf&Tf&Ff&NZ&Lookup&Result).
pose proof(f_equal(@memory 64 F)Ff:memory findst=memory entry)as Mf.
rewrite<-Me,<-Mf in Checked;destruct(YcBt _ _ _ _ depth _ Tf Checked Lookup)as(i&Val&Good);injection Val as<-.
destruct Good as[Z|Paid];[contradiction|];rewrite Mf in Paid;rewrite<-Result in Paid.
pose proof(f_equal(@memory 64 F)End)as Out;change(memory u=memory last)in Out.
split;[unfold Ya;rewrite Loc;exact T|split;[unfold Ya;rewrite Loc;exact N|rewrite Out;exact Paid]].
Qed.
Theorem YcBw {F}(s t:state 64 F)tab saved passes depth r k:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->check_rollback_run passes depth(memory s)tab saved=true ->evaluate(YU1,s)=(r,t) ->r<>Some TimeOut ->source_work YE YU1 s=Some k ->k<=Yaa9(N.of_nat passes).
Proof.
intros M T N Check Run Done Work;unfold Yaa9.
eapply(Yn7 YE YO9 truncate_body(fun st j=>mapped st/\Ya st(strlit "t")tab/\Ya st(strlit "n")saved/\evaluate(YU1,st)=(r,t) /\ exists n,j=N.of_nat n/\check_rollback_run n depth(memory st)tab saved=true)5268402250320); [|exact(conj M(conj T(conj N(conj Run(ex_intro _ passes(conj eq_refl Check))))))|exact Run|exact Done|exact Work].
intros st j v res u(Map&Tb&Sv&Loop&n& -> &Check0)G NZ Tick Body OK.
pose proof(YcBu st tab saved v Tb Sv G NZ)as Enabled;destruct n as[|n];cbn[check_rollback_run]in Check0;rewrite Enabled in Check0;try discriminate.
split;[intros h H;exact(YaYQ(dec_clock st)res u h Map Body OK H)|].
destruct res as[exit|];[destruct exit;try lia;exfalso;eapply Yaa8;exact Body|].
assert(Zero:(clock st=?0)=false)by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(v=n2w 0))=true)by(destruct(bool_decide(v=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:Yan YO9 st=true)by(unfold Yan;rewrite G;cbn[ValWord];rewrite Take,Zero;reflexivity).
destruct(YcBv st u t tab saved depth n r Map Tb Sv On Body Loop Done Check0)as(Tu&Nu&Ch).
exists(N.of_nat n);split;[lia|split;[exact(YI _ _ _ _ Body Map)|split;[exact Tu|split;[exact Nu|split;[|exists n;auto]]]]].
change(evaluate(While YO9 truncate_body,st)=(r,t))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord]in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
End QaJq.
Module QaJr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QQT QaJo QaJp QaJq Qbu QaJl Qqm.
Fixpoint lookup_max(depth:nat)(m:YEE)nodes bits(visit:word 64->option nat)i:option nat:=if bool_decide(i=n2w 0)then Some O else if bool_decide(Ygl m nodes i 24=bits)then visit i else match depth with O=>None|S d=>match lookup_max d m nodes bits visit(Ygl m nodes i 8),lookup_max d m nodes bits visit(Ygl m nodes i 16)with|Some lo,Some hi=>Some(Nat.max lo hi) |_,_=>None end end.
Lemma YcBx depth m nodes bits visit accept:forall i n budget,(forall leaf k,visit leaf=Some k ->(k<=budget)%nat ->accept leaf=true) ->lookup_max depth m nodes bits visit i=Some n ->(n<=budget)%nat ->check_lookup_tree depth m nodes bits accept i=true.
Proof.
induction depth as[|d IH];intros i n budget Good Run Le;cbn[lookup_max]in Run;cbn[check_lookup_tree];destruct(bool_decide(i=n2w 0));[reflexivity| |reflexivity|];destruct(bool_decide(Ygl m nodes i 24=bits));try exact(Good i n Run Le);try discriminate Run.
destruct(lookup_max d m nodes bits visit(Ygl m nodes i 8))as[a|]eqn:A;[|discriminate Run].
destruct(lookup_max d m nodes bits visit(Ygl m nodes i 16))as[b|]eqn:B;[|discriminate Run].
injection Run as<-;apply Bool.andb_true_iff;split;[eapply IH;[exact Good|exact A|lia]|eapply IH;[exact Good|exact B|lia]].
Qed.
Fixpoint rollback_pass_bound(fuel depth:nat)(m:YEE)tab(saved:word 64):option nat:=if w2n(Y8 m tab 24)<=?w2n saved then Some O else match fuel with O=>None|S remaining=>option_map S(lookup_max depth m(Y8 m tab 40)((Y8 m tab 0)*n2w 8)%w(fun leaf=>rollback_pass_bound remaining depth(YIP m tab leaf)tab saved)(Y8 m tab 56))end.
Lemma YcBy fuel depth:forall m tab saved n budget,rollback_pass_bound fuel depth m tab saved=Some n ->(n<=budget)%nat ->check_rollback_run budget depth m tab saved=true.
Proof.
induction fuel as[|fuel IH];intros m tab saved n budget Run Le;cbn[rollback_pass_bound]in Run;destruct budget as[|budget];cbn[check_rollback_run];destruct(w2n(Y8 m tab 24)<=?w2n saved);try reflexivity;try discriminate Run.
all:destruct(lookup_max depth m _ _ _ _)as[res|]eqn:Res;try discriminate Run;injection Run as<-;try lia.
unfold YcBs;eapply(YcBx depth m _ _ _ _ _ res budget);[|exact Res|lia].
intros leaf k Recur K;exact(IH _ _ _ _ _ Recur K).
Qed.
End QaJr.
Module QgI.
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
Import Qzk.
Open Scope N_scope.
Import QZ Qa3 QQT Qbu.
Definition YcBz {F}(s:state 64 F)key:option(word 64):=match FLOOKUP(globals s)key with Some(Val(Word w))=>Some w|_=>None end.
Fixpoint read_frames(depth:nat)(m:YEE)(ev rec:word 64):option(list(word 64*word 64)):=match depth with O=>None|S rest=>if bool_decide(Y8 m rec 16=n2w 0)then Some[(ev,rec)]else option_map(cons(ev,rec))(read_frames rest m(theWord(m rec))(Y8 m rec 8))end.
Lemma YcC0 {F} depth(s:state 64 F)ev rec fs:read_frames depth(memory s)ev rec=Some fs ->spill_chain s ev rec fs.
Proof.
revert ev rec fs;induction depth as[|depth IH];intros ev rec fs Run;cbn[read_frames]in Run;[discriminate Run|].
destruct(bool_decide(Y8(memory s)rec 16=n2w 0))eqn:Root.
- injection Run as<-;constructor;apply bool_decide_spec in Root;unfold Yl;rewrite(loaded_word(memory s)(rec+n2w 16)%w);f_equal;exact Root.
- destruct(read_frames depth(memory s)(theWord(memory s rec))(Y8(memory s)rec 8))as[tail|]eqn:Next;[|discriminate Run].
injection Run as<-;eapply(spill_child _ ev rec _ _(Y8(memory s)rec 16)(Y8(memory s)rec 40)).
+intro E;assert(Same:bool_decide(Y8(memory s)rec 16=n2w 0)=true)by(apply bool_decide_spec;exact E);congruence.
+repeat split;apply loaded_word.
+exact(IH _ _ _ Next).
Qed.
Lemma YcC1 {F}(s:state 64 F)ev rec fs:spill_chain s ev rec fs ->forall depth,(length fs<=depth)%nat ->read_frames depth(memory s)ev rec=Some fs.
Proof.
intro Chain;induction Chain as[ev rec K|ev rec parent prev kind msg tail NZ Link Sub IH];intros depth Enough;destruct depth as[|depth];cbn[List.length]in Enough;try lia;cbn[read_frames].
- unfold Y8,Yl in*;rewrite K;reflexivity.
- destruct Link as(P&R&K&M);unfold Y8,Yl in*;rewrite P,R,K;cbn[theWord].
destruct(bool_decide(kind=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|].
rewrite(IH depth ltac:(lia));reflexivity.
Qed.
Definition YcC2(m:YEE)(f:word 64*word 64):=w2n(Y8 m(fst f)64)+w2n(Y8 m(fst f)192)+1+ (if((w2n(Y8 m(snd f)32)=?0) &&negb(w2n(Y8 m(fst f)104)=?0))then 1 else 0).
Definition YcC3(m:YEE)fs:=List.fold_right(fun f n=>YcC2 m f+n)0 fs.
Lemma YcC4 {F}(s:state 64 F)p off:w2n(Y8(memory s)p off)=Ybn s p off.
Proof. unfold Y8,Ybn,Yl;destruct(memory s _);reflexivity. Qed.
Lemma YcC5 {F}(s:state 64 F)fs:YcC3(memory s)fs=Yg1 s fs.
Proof. induction fs as[|f fs IH];[reflexivity|].
change(YcC2(memory s)f+YcC3(memory s)fs=YHW s f+Yg1 s fs).
unfold YcC2,YHW,Ygv;rewrite !YcC4,IH;reflexivity. Qed.
Definition YAo {F} depth(s:state 64 F):=match YcBz s(strlit "ev"),YcBz s(strlit "cur_cont")with|Some ev,Some rec=>option_map(YcC3(memory s))(read_frames depth(memory s)ev rec)|_,_=>None end.
Theorem Y0t {F}(s:state 64 F)n:Ye5 s n<->exists depth,YAo depth s=Some n.
Proof.
split.
- intros(ev&rec&fs&E&R&Chain& ->);exists(length fs);unfold YAo,YcBz;rewrite E,R;cbn[ValWord].
rewrite(YcC1 _ _ _ _ Chain _(Nat.le_refl _));cbn[option_map];rewrite YcC5;reflexivity.
- intros(d&Run);unfold YAo,YcBz in Run.
destruct(FLOOKUP(globals s)(strlit "ev"))as[[[ev]| | ]|]eqn:E;try discriminate Run;destruct(FLOOKUP(globals s)(strlit "cur_cont"))as[[[rec]| | ]|]eqn:R;try discriminate Run;destruct(read_frames d(memory s)ev rec)as[fs|]eqn:Trace;try discriminate Run.
injection Run as<-;exists ev,rec,fs;split;[exact E|split;[exact R|split;[exact(YcC0 _ _ _ _ _ Trace)|apply YcC5]]].
Qed.
End QgI.
Module QaJs.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT Qar QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4.
Import HostMemory.
Import FrameIterationWork.
Import Qva Qqm QxZ QgV QCD QaR QQT.
Import words.
Import Qbu Qa3 Qbm Qd5 QdM Qjs QFz Qao.
Import alignment.
Import Parameters.
Definition YcC6 fs(test:word 64->bool):=List.forallb(fun f:word 64*word 64=>List.forallb(fun off=>test(fst f+n2w off)%w)Yay1&&List.forallb(fun off=>test(snd f+n2w off)%w)Yay0)fs.
Lemma YcC7 fs test:YcC6 fs test=true<->YWN fs(fun a=>test a=true).
Proof.
unfold YcC6,YWN,Yay3,Yay2;rewrite List.forallb_forall;split;intros H f In;specialize(H f In).
- apply Bool.andb_true_iff in H as[L R];split;intros off In';[exact(proj1(List.forallb_forall _ _)L off In')|exact(proj1(List.forallb_forall _ _)R off In')].
- apply Bool.andb_true_iff;destruct H as[L R];split;apply List.forallb_forall;assumption.
Qed.
Definition YcC8(ev rec:word 64)tail:=let below:=w2n rec+104 in(scratchStart<=?w2n ev) && (w2n ev+280<=?scratchEnd) &&aligned 3 ev&&(below<=?w2n ev) &&YcC6 tail(fun a=>((w2n a<?w2n ev)||(w2n ev+280<=?w2n a)) && (below<=?w2n a)).
Lemma YcC9 ev rec tail:YcC8 ev rec tail=true<->YjY ev rec tail.
Proof.
unfold YcC8,YjY,YH,Yaxw;rewrite !Bool.andb_true_iff,!N.leb_le,YcC7.
unfold YWN,Yay3,Yay2;setoid_rewrite Bool.andb_true_iff;setoid_rewrite Bool.orb_true_iff;setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;tauto.
Qed.
Definition YcCA ev rec tail(base:word 64)cap:= (w2n base+32*cap<?dimword 64) &&YcC6((ev,rec)::tail)(fun a=> (w2n a<?w2n base)||(w2n base+32*cap<=?w2n a)).
Lemma YcCB ev rec tail base cap:YcCA ev rec tail base cap=true<->YbUV ev rec tail base cap.
Proof.
unfold YcCA,YbUV,YmA;rewrite Bool.andb_true_iff,N.ltb_lt,YcC7;unfold YWN,Yay3,Yay2;setoid_rewrite Bool.orb_true_iff;setoid_rewrite N.ltb_lt;setoid_rewrite N.leb_le;reflexivity.
Qed.
Definition YcCC(m:QQT.YEE) (scratch:word 64)ev rec tail:=let base:=Y8 m ev 8 in let sp:=Y8 m ev 16 in let cap:=w2n(Y8 m ev 232)in YcCA ev rec tail base cap&&(w2n sp<=?cap)&&(0<?cap)&&(cap<=?1024)&&(w2n scratch<=?w2n rec).
Lemma YcCD {F}(s:state 64 F)ev rec tail hp fp scratch:YaI s hp fp scratch ->YbA hp fp scratch ->YcCC(memory s)scratch ev rec tail=true ->YUs s ev rec tail.
Proof.
intros(_&Fp&Sp) (_&_&_&Order&_)H;unfold YcCC in H;rewrite !Bool.andb_true_iff,!N.leb_le,N.ltb_lt,YcCB in H.
exists(Y8(memory s)ev 8),(Y8(memory s)ev 16),(Y8(memory s)ev 232).
destruct H as((((R&Bound) &Pos) &Cap) &Place);split;[exact R|split;[apply loaded_word|split;[apply loaded_word|split;[apply loaded_word|split;[exact Bound|split;[lia|]]]]]].
exists fp,scratch;auto.
Qed.
End QaJs.
Module QaJt.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QQ QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4.
Import HostMemory.
Import FrameIterationWork.
Import Qva Qqm QxZ QgV Qap QU QCD QaR Qil.
Import words.
Import QaJq Qbe Qaz Qap QaJr Qmv QO8.
Definition YcCE n:=8+Yaa9(N.of_nat n).
Theorem YcCF {F}(s t:state 64 F)tab saved depth r k n:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->check_rollback_run n depth(memory s)tab saved=true ->evaluate(Yh guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh guestFn_htab_truncate)s=Some k ->k<=YcCE n.
Proof.
intros M T N Calc Run Done Work.
change(evaluate(Dec(strlit "stride")One(Ye3 8)(Seq YU1(panLang.Return(panLang.Const(n2w 0)))),s)=(r,t))in Run.
assert(A:forall v,eval s(Ye3 8)=Some v ->forall u o h,evaluate(Seq YU1(panLang.Return(panLang.Const(n2w 0))),set_var(strlit "stride")v s)=(o,u) ->o<>Some TimeOut ->source_work YE(Seq YU1(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "stride")v s)=Some h ->h<=1+Yaa9(N.of_nat n)+(1+operand_steps(panLang.Const(n2w 0):exp 64))).
{ intros v V u o h;apply YaIW;intros exit last j;apply(YcBw(set_var(strlit "stride")v s)last tab saved n depth exit j M); [apply Yat;[discriminate|exact T]|apply Yat;[discriminate|exact N]|exact Calc]. }
pose proof(Ypt _ _ _ _ s t r k _ A Run Done Work)as Bound.
change(k<=5+(1+Yaa9(N.of_nat n)+2))in Bound;unfold YcCE;lia.
Qed.
Theorem YcCG {F}(s t:state 64 F)tab saved fuel depth r k n:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->rollback_pass_bound fuel depth(memory s)tab saved=Some n ->evaluate(Yh guestFn_htab_truncate,s)=(r,t) ->r<>Some TimeOut ->source_work YE(Yh guestFn_htab_truncate)s=Some k ->k<=YcCE n.
Proof. intros M T N Calc;apply(YcCF s t tab saved depth r k n M T N).
exact(YcBy _ _ _ _ _ _ _ Calc(Nat.le_refl _)). Qed.
End QaJt.
Module QAk.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4.
Import HostMemory.
Import FrameIterationWork.
Import Qva Qqm QxZ QgV QCD QaR.
Import words.
Import Qa4 QBX QgI Qex QbN Qa3.
Import Parameters.
Definition YcCH {F}(s:state 64 F)depth ev rec tail:=YcBz s(strlit "ev")=Some ev/\YcBz s(strlit "cur_cont")=Some rec/\ read_frames depth(memory s)ev rec=Some((ev,rec)::tail).
Lemma YcCI {F}(s:state 64 F)ev rec tail:YaH s ev rec tail ->exists d,YcCH s d ev rec tail.
Proof.
intros(E&R&Chain);exists(length((ev,rec)::tail));unfold YcCH,YcBz;rewrite E,R;split;[reflexivity|split;[reflexivity|]].
exact(YcC1 _ _ _ _ Chain _(Nat.le_refl _)).
Qed.
Definition YcCJ {F} depth(s:state 64 F)n:=match YAo depth s with Some m=>m<?n|None=>false end.
End QAk.
Module QaJu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import Qa7e Q6r.
Import alist.
Import Qa7n.
Local Opaque Yi.
Import QaM.
Fixpoint has_buffer(p:prog 64):bool:=YbH1 p||match p with|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>has_buffer b|Seq a b|If _ a b=>has_buffer a||has_buffer b|_=>false end.
Fixpoint buffer_spine(p:prog 64):bool:=match p with|Dec _ _ _ b=>buffer_spine b|DecCall _ _ _ _ b=>(negb(YbH1 p) ||negb(has_buffer b)) &&buffer_spine b|Seq a b=>negb(has_buffer a) &&buffer_spine b|If _ a b=>negb(has_buffer a||has_buffer b) |While _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(has_buffer b) |_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=let p:=fst(snd(snd d))in(negb(has_buffer p) ||bool_decide(fst d=strlit "_node_rlp_finish")) &&buffer_spine p.
Example guest_buffer_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma all_spines f ps b rt:FLOOKUP Yi f=Some(ps,(b,rt)) -> (negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) &&buffer_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,rt)) ->(negb(has_buffer b)||bool_decide(f=strlit "_node_rlp_finish")) &&buffer_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_buffer_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma YcCK {F} (u:state 64 F)p s:caller_path YbH1 YbFU u p s ->has_buffer p=true.
Proof.
induction 1;[reflexivity| | |];cbn[has_buffer];rewrite H;cbn;try assumption.
apply Bool.orb_true_iff;right;assumption.
Qed.
Definition YcCL {F} (post:state 64 F->Prop)p s:=forall u,caller_path YbH1 YbFU u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop)p s:has_buffer p=false ->YcCL post p s.
Proof. intros Missing u P;pose proof(YcCK u p s P);congruence. Qed.
Lemma YcCM p:has_buffer p=false ->buffer_spine p=true.
Proof.
induction p;cbn[has_buffer buffer_spine];try reflexivity;repeat match goal with|-context[match ?o with _=>_ end]=>destruct o as[o|] ||destruct o end;intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false|-context[?x]=>rewrite H end;cbn;auto.
Qed.
End QaJu.
Module QaJv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import Qa7e QG.
Import alist.
Import Qa7n Qaf.
Local Opaque Yi.
Import QaM QaJu QaJH.
Local Opaque Yi.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached QG.entry_call start(Yh guestFn__node_rlp_finish)st ->YcCL post(Yh guestFn__node_rlp_finish)st.
Definition spine_fact p s:=buffer_spine p=true/\YcCL post p s.
Lemma off_spine p s:has_buffer p=false ->spine_fact p s.
Proof. intro H;exact(conj(YcCM p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C(vs&_&L&_)R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D))as[Name Sp].
split;[exact Sp|destruct(has_buffer p)eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite YcAS in D;injection D as _<- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=Yi ->reached QG.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as[Sp Post];pose proof(YJ _ _ C _ _ R)as Code;destruct H;cbn[buffer_spine]in Sp.
+split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+apply andb_true_iff in Sp as[No _];apply off_spine,Bool.negb_true_iff,No.
+apply andb_true_iff in Sp as[_ S];split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;[reflexivity|exact H|exact Path]].
+apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as[A B];destruct(negb _);apply off_spine;assumption.
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+apply off_spine,Bool.negb_true_iff,Sp.
+apply off_spine;cbn[has_buffer YbH1];apply Bool.negb_true_iff,Sp.
+apply off_spine,Bool.negb_true_iff,Sp.
+apply andb_true_iff in Sp as[Safe S];destruct(YbH1(DecCall key sh f args q))eqn:Marked.
*cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
*split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.
End Transfers.
End QaJv.
Module QaJw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QpG Q6r Qa7r Qa7n QaM.
Definition buffer_suffix {F} (dest:state 64 F):=caller_path YbH1 YbFU dest.
Lemma YcCN {F} (dest s:state 64 F):buffer_suffix dest Y6p s ->FLOOKUP(locals dest)YvT=FLOOKUP(locals s)YvT.
Proof.
intro Path;inversion Path;subst.
match goal with H:caller_path _ _ _ YbFU _|-_=>inversion H;subst end.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- congruence||discriminate.
Qed.
End QaJw.
Module QaJx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaM.
Definition YcCO {F}(s:state 64 F)(e:exp 64):option(word 64):=match eval s e with Some(panSem.Val(panSem.Word w))=>Some w|_=>None end.
Lemma YcCP {F}(s:state 64 F)e w:eval s e=Some(ValWord w) ->YcCO s e=Some w.
Proof. intro E;unfold YcCO;rewrite E;reflexivity. Qed.
End QaJx.
Module QaJy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QpG QaM.
Fixpoint finish_prefix_payload {F}(p:prog 64)(s:state 64 F):option(panSem.v 64):=match p with|Dec k _ e tail=>match eval s e with Some v=>finish_prefix_payload tail(set_var k v s)|None=>None end|Seq first tail=>match evaluate(first,s)with(None,u)=>finish_prefix_payload tail u|_=>None end|DecCall _ _ _ _ _=>FLOOKUP(locals s)YvT|_=>None end.
End QaJy.
