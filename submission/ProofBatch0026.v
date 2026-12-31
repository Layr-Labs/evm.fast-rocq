From Candidate Require Import ProofBatch0003 ProofBatch0025 ProofBatch0000 ProofBatch0006 ProofBatch0002 ProofBatch0023 ProofBatch0001 ProofBatch0007 ProofBatch0012 ProofBatch0010 ProofBatch0004 ProofBatch0013 ProofBatch0024 ProofBatch0008 ProofBatch0005 ProofBatch0009 ProofBatch0018 ProofBatch0019 ProofBatch0021 ProofBatch0011 ProofBatch0022 ProofBatch0014.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From InitE.Guest Require Ast.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
Module Qa6j.
Import Base.
Import words.
Import lemmas.
Import Qa0h.
Open Scope N_scope.
Definition prefix_division a i q r:=exists hi,q=hi*2^i/\ a/2^i=192*hi+r/\ r<192.
Definition Yb4g a j r:=2*r+(a/2^j mod 2).
Lemma Yb4h a j:a/2^j=2*(a/2^(N.succ j))+(a/2^j mod 2).
Proof.
rewrite N.pow_succ_r' by lia.
replace(2*2^j)with(2^j*2)by ring.
rewrite<-N.Div0.div_div by(try apply N.pow_nonzero;discriminate).
exact(N.div_mod(a/2^j)2 ltac:(discriminate)).
Qed.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;reflexivity. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->let v:=Yb4g a j r in if v<? 192 then prefix_division a j q v else prefix_division a j(N.lor q(2^j)) (v-192).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb4h a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=192*(2*hi)+v)by(unfold v,Yb4g;lia).
pose proof(N.mod_lt(a/2^j)2 ltac:(discriminate))as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v 192)as[Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor(hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace(hi*(2*2^j))with((2*hi)*2^j)by ring.
replace(2^j)with(1*2^j)at 2 by ring.
rewrite<-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change(N.lor(2*hi)1*2^j=(2*hi+1)*2^j).
replace(2*hi)with(hi*2)by ring;change(N.lor(hi*2^1)1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change(2^1)with 2;ring. }
exists(2*hi+1);repeat split;try assumption;unfold v,Yb4g in*;lia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/192/\r=a mod 192.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
Lemma Yb4i a:a<=2^32 ->45000+34000*(a/192)<dimword 64.
Proof. intro Len;pose proof(N.div_mod a 192 ltac:(discriminate));change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Len;lia. Qed.
End Qa6j.
Module Qa6k.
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
Import Qi8 Qa6j QT QU QBx Qa1b Qa0h QE6.
Open Scope N_scope.
Definition Yb4j:exp 64:=Op And[panLang.Shift ast.Lsr(local_arg "a") (local_arg "i");panLang.Const(n2w 1)].
Definition Yb4k:exp 64:=Op Or[panLang.Shift ast.Lsl(local_arg "r") (panLang.Const(n2w 1));Yb4j].
Definition Yb4l:prog 64:=If(Cmp NotLower(local_arg "r") (local_arg "b")) (Seq(Assign Local(strlit "r")(Op Sub[local_arg "r";local_arg "b"])) (Assign Local(strlit "q")Yb4F))panLang.Skip.
Definition Yb4m:=Seq(YxM(strlit "i")) (Seq(Assign Local(strlit "r")Yb4k)Yb4l).
Definition Yb4n:=While(Ya2O(strlit "i"))Yb4m.
Lemma Yb4o {F} (s:state 64 F)a i:Ya s(strlit "a")a ->Ya s(strlit "i")i ->w2n i<64 ->eval s Yb4j=Some(ValWord(n2w(w2n a/2^w2n i mod 2))).
Proof.
intros A I Bits;cbn[Yb4j eval local_arg extra.OPT_MMAP];rewrite A,I.
assert(Lt:(dimindex 64<=?w2n i)=false)by(apply N.leb_gt;exact Bits).
cbn[ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change(Some(ValWord(word_and(word_lsr a(w2n i)) (n2w 1)))=Some(ValWord(n2w(w2n a/2^w2n i mod 2)))).
unfold word_and;rewrite w2n_lsr;change(w2n(n2w 1:word 64))with(N.ones 1).
rewrite N.land_ones;reflexivity.
Qed.
Lemma Yb4p {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->Ya s(strlit "r")r ->w2n i<64 ->w2n r<192 ->eval s Yb4k=Some(ValWord(n2w(Yb4g(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb4o _ _ _ A I Small)as Bit.
unfold Yb4k;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLR;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma Yb4q {F} (s:state 64 F)q i:Ya s(strlit "q")q ->Ya s(strlit "i")i ->w2n i<64 ->eval s Yb4F=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i)))).
Proof.
intros Q I Bits;cbn[Yb4F eval QE6.local_arg QaY.local_arg extra.OPT_MMAP];rewrite Q,I.
assert(Lt:(dimindex 64<=?w2n i)=false)by(apply N.leb_gt;exact Bits).
cbn[ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change(Some(ValWord(word_or q(word_or(word_lsl(n2w 1)(w2n i))(n2w 0))))=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i))))).
rewrite YaLR,word_lsl_n2w;change(dimindex 64-1)with 63;destruct(N.ltb_spec 63(w2n i));[lia|].
unfold word_or;rewrite w2n_n2w,N.mul_1_l,N.mod_small;[reflexivity|change(2^w2n i<2^64);apply N.pow_lt_mono_r;lia].
Qed.
End Qa6k.
Module Qa6l.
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
Import Qi8 Qa6j QT QU QbB QE6.
Open Scope N_scope.
Import Qa6k QaZ.
Local Opaque evaluate.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w 192) /\ Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\ w2n iw=i/\ prefix_division(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb4m,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya1 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcZ _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya1 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcZ _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<192)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb4k=Some rv)in V.
rewrite(Yb4p u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)Low),J in V.
injection V as<-;set(v:=Yb4g(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb4g;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w 192))by(unfold z,u;slots).
pose proof(division_bit _ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb4l,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb4l evaluate_body eval QE6.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;change(w2n(n2w 192:word 64))with 192 in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?192)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya1 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcZ _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QE6.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w 192)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcZ _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4F=Some val)in V.
rewrite(Yb4q y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:192<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-192).
{ unfold rw;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;change(192<=w2n(n2w v:word 64));rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4J;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.
End Qa6l.
Module Qa6m.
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
Import Qi8 Qa6j QT QU QBx QE6.
Open Scope N_scope.
Import Qa6k Qa6l QhO Qa1.
Local Opaque evaluate.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state s a i ->evaluate(Yb4n,s)=(None,t) ->division_state t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb4n evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2O eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb4m,dec_clock s))as[res u]eqn:Body.
destruct(Yb4N Yb4m eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition Yb4r:=panLang.Return(panLang.RStruct[local_arg "q";local_arg "r"]):prog 64.
Definition Yb4s:=Dec(strlit "q")One(panLang.Const(n2w 0)) (Dec(strlit "r")One(panLang.Const(n2w 0)) (Dec(strlit "i")One(panLang.Const(n2w 64)) (Seq Yb4n Yb4r))).
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/192):word 64);ValWord(n2w(w2n a mod 192):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w 192) ->evaluate(Yb4s,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb4n Yb4r,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb4n,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YNX(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb4n eq_refl _ _ _ L). }
assert(Init:division_state entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;exact(w2n_lt a). }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb4r evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Definition Yb4t:=match Yh guestFn_udivmod with Seq p _=>p|_=>panLang.Skip end.
Definition Yb4u:=match Yh guestFn_udivmod with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Example division_shape:Yh guestFn_udivmod=Seq Yb4t(Seq Yb4u Yb4s).
Proof. reflexivity. Qed.
Theorem Yb4v {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w 192) ->evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4t,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4t Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?192 then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn Yb4u s)in E.
change Yb4u with(If(Cmp Lower(local_arg "a")(local_arg "b")) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)192)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb4s,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb4s,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End Qa6m.
Module Qn1.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QJ Qa6f Qa6g Qam QN QU QQ.
Open Scope N_scope.
Import Qa6m Qa6j QqT QU QT QQ.
Import extra.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 192)].
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qaj QcY.
Lemma division_preserves_frame {F} (s t:state 64 F)r:code s=Yi ->Ya s(strlit "b")(n2w 192) ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4t,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4t Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Ygj no_reads YhD(Seq Yb4u Yb4s)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:code s=Yi ->Ya s(strlit "n")n ->entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=quotient_result n/\Yx mid=Yx s.
Proof.
intros C N(vs&Args&Look&Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(Yb4v entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.
Definition Yb4w:=match YmG with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yb4x:=match YmG with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition Yb4y:=Seq Yb3s(Seq length_guard Yxz).
Definition Yb4z:=DecCall(strlit "qr")(Comb[One;One])(strlit "udivmod")pairing_div_args Yb4y.
Example wrapper_reads:YmG=Dec(strlit "msg")One Yb4w(Dec(strlit "n")One Yb4x Yb4z).
Proof. reflexivity. Qed.
Definition Yb50 {F} (s:state 64 F)n:=exists msg,eval s Yb4w=Some(ValWord msg) /\ eval(set_var(strlit "msg")(ValWord msg)s)Yb4x=Some(ValWord n).
Lemma YXB {F} mark target(u s:state 64 F)key sh e b w:mark(Dec key sh e b)=false ->eval s e=Some(ValWord w) ->caller_path mark target u(Dec key sh e b)s ->caller_path mark target u b(set_var key(ValWord w)s).
Proof. intros Off Val P;inversion P;subst;try congruence;match goal with H:eval s e=Some _|- _=>rewrite Val in H;injection H as<- end;assumption. Qed.
Lemma Yb51 {F} mark target(u s:state 64 F)key sh f args b:mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->exists pc ls rt v mid,entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off P;inversion P;subst;try congruence;eauto 9. Qed.
Theorem Yb52 {F} (s caller:state 64 F)n:code s=Yi ->Yb50 s n ->caller_path Y9j Yxz caller YmG s ->exists charge paid,Yx charge=Yx s/\code charge=Yi/\ FLOOKUP(locals charge)(strlit "qr")=Some(quotient_result n) /\ reached YmG s Yb3s charge/\ evaluate(Yb3s,charge)=(None,paid) /\ evaluate(length_guard,paid)=(None,caller).
Proof.
intros C(msg&M&N)P;rewrite wrapper_reads in P.
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl M P)as PM.
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl N PM)as PN.
set(s1:=set_var(strlit "msg")(ValWord msg)s)in*.
set(s2:=set_var(strlit "n")(ValWord n)s1)in*.
destruct(Yb51 Y9j _ _ _ _ _(strlit "udivmod")_ _ ltac:(vm_compute;reflexivity)PN)as(pc&ls&rt&v&mid&Entry&Run&Rest).
destruct(pairing_division_effect s2 mid n pc ls rt v C eq_refl Entry Run)as(Val&Frame).
set(charge:=set_var(strlit "qr")v(set_locals(locals s2)mid))in*.
destruct(Yb4D _ _ _ _ _ _ eq_refl Rest)as(paid&Meter&PG).
destruct(Yb4D _ _ _ _ _ _ eq_refl PG)as(here&Guard&PB).
pose proof(Yb4E Y9j Yxz _ _ ltac:(vm_compute;reflexivity)PB)as Eq;subst here.
exists charge,paid;split;[exact Frame|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
split;[unfold charge;rewrite<-Val;reflexivity|].
split;[|auto].
rewrite wrapper_reads;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact M|reflexivity]]|eapply dec_run;[exact N|reflexivity]]|eapply continuation_run;[exact Entry|exact Run|rewrite Val;reflexivity|]]|apply seq_left_run].
destruct Entry as(vs&Args&Look&Clock);unfold lookup_code in Look;change(code s2)with(code s)in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as _ _<-;rewrite Val;reflexivity|discriminate].
Qed.
Definition Yb53 {F} (s:state 64 F):=exists ev bal,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ eval s(Ybb(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=200000000.
Import Classical.
Import Qac.
Lemma Yb54 {F} (s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->Yb53 s ->Yb53 t.
Proof.
intros Frame Domain(ev&bal&Ev&Read&Cap);unfold Yx in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Ybb in Read|-*;cbn[eval]in Read|-*.
rewrite(YdJ s _ _ _ Ev)in Read;rewrite(YdJ t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem Yb55 {F} (s caller:state 64 F)n:mapped s ->Yb50 s n ->w2n n<=2^32 ->Yb53 s ->caller_path Y9j Yxz caller YmG s ->exists charge paid,charge_inputs charge/\evaluate(Yb3s,charge)=(None,paid) /\ evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Yb52 _ _ _(proj1 M)Len Path)as(charge&paid&Frame&Code&QR&R&Fee&Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(Yb54 s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)as(ev&bal&Ev&G&Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply Yb4i;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
End Qn1.
Module Qa6n.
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
Import QT QdP.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qp5 Qap Qa6.
Local Opaque evaluate.
Import Qa2P QSX QbY QbP.
Import Qa2j.
Fixpoint selected_leaf idx p(plan:pre_plan p):option(mlstring*N):=match plan with|Last _=>None|Arm i name tail rest=>if word_cmp Equal idx i then Some(name,5)else option_map(fun '(f,n)=>(f,6+n)) (selected_leaf idx tail rest)end.
Fixpoint route_max leaf fallback p(plan:pre_plan p):option N:=match plan with|Last q=>fallback q|Arm i name tail rest=>YiW 5(YyJ N.max(leaf name) (YiW 1(route_max leaf fallback tail rest)))end.
End Qa6n.
Module Qa6o.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN QQ Qbu.
Open Scope N_scope.
Import Qb5 Qbe QJ.
Lemma Yb56 {F} key sh f args tail a b(s:state 64 F) :mapped s -> (forall body ls rt,entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) -> @Yb9 F YF tail b ->Ybr s(DecCall key sh f args tail) (YF(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;pose proof(call body ls ret Entry)as paid;pose proof(paid res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaD YF tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont entry o final z mid T good H)end.
injection W as<-;lia.
Qed.
Import QqT Qa6g Qa6i Qa69 Qbp Qa6h Qa2u QaN QbQ.
Definition Yb57:=before_mark Y9j YmG.
Definition YJW:=match Yxz with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qa6f.
Definition YMD:=2360.
Definition Yb58:=2590459777903.
Example prefix_price:Ydr(YaN YAd)Yb57=Some YMD.
Proof. vm_compute;reflexivity. Qed.
Example post_price:Ydr(YaN YAd)YJW=Some Yb58.
Proof. vm_compute;reflexivity. Qed.
Example checker_cut:normal_tail Y9j(strlit "ev")YmG=Some Yxz.
Proof. reflexivity. Qed.
Definition wrapper_cost:=YMD+YF Yxz+Yb49+Yb58 - 1.
Definition Yb59 {F} (s:state 64 F):=forall caller,caller_path Y9j Yxz caller YmG s ->exists charge paid,charge_inputs charge/\evaluate(Yb3s,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Import Qa5U Qa2j.
Import Ast.
Local Opaque YOv wrapper_cost YLE YaN Yi Yb4C.
Import Qa5o Qa5B QU Qa5n.
Import Qn1.
Import Qc2 Qao QlW QZ MessageFields.
Import Classical.
Definition Yb5A {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ memaddrs s(ev+n2w 112)%w/\Yj s ev 112=panSem.Word msg/\ memaddrs s(msg+n2w 96)%w/\Yj s msg 96=panSem.Word n/\ memaddrs s(ev+n2w 64)%w/\Yj s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=200000000.
Lemma Yb5B {F} (s:state 64 F):mapped s ->Yb5A s ->Yb59 s.
Proof.
intros M(ev&msg&n&gas&Ev&DM&Msg&DN&Len&DG&Gas&Fit&Cap)caller.
apply(Yb55 s caller n M).
- exists msg;split;[exact(Ye1 _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybh st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(Ye1 _ _ _ _ Ev DG Gas)|exact Cap]].
Qed.
End Qa6o.
Module Qa6p.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU Qam QZ Qaj QQ Qa6f Qaz QaN Qfr Qa1 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YT7 {F} (s:state 64 F)e addr v:eval s e=Some(ValWord addr) ->eval s(panLang.Load One e)=Some v ->memaddrs s addr.
Proof.
intros A V;cbn[eval]in V;rewrite A in V;cbn[ValWord mem_load mem_load_f is_wf_shape]in V.
destruct(classical_dec _)as[D|];[exact D|discriminate].
Qed.
Lemma Yb5C {F} (s t:state 64 F)ev q rem:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->evaluate(Yb3s,s)=(None,t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros C Ev QR Run;destruct(YbM(strlit "charge_gas") [Yb3r]s t None Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
change(match eval s Yb3r with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(Yb3u s q rem QR)in Args;injection Args as<-.
rewrite C,YaTE in Look;injection Look as<- <- <-.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>exact(YT7 entry(YfK(strlit "ev")64)_ v(YdJ entry _ ev 64 Ev)Loaded)end.
Qed.
Import Qa6o Qn1 Qc2 Qac.
Lemma Yb5D {F} mark target(s caller:state 64 F)k sh e p:mark(Dec k sh e p)=false ->caller_path mark target caller(Dec k sh e p)s ->exists v,eval s e=Some v.
Proof. intros B P;inversion P;subst;try congruence;eauto. Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 112=panSem.Word msg/\ Yj s msg 96=panSem.Word n/\Yj s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=200000000.
Theorem Yb5E {F} (s:state 64 F):mapped s ->frame_values s ->Yb59 s.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YT7 s(YfK(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye1 s ev 112 msg Ev DM Msg)as M.
pose proof(YXB _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5D _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YT7 st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybh st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Yb50 s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybh st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yj in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Yb52 _ _ _(proj1 Map)L Path)as(charge&paid&Frame&C&QR&R&Fee&Guard).
unfold Yx in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(Yb5C charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(Yb5B s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End Qa6p.
Module QsY.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import Qsu QO2 QBE QZ Qa6p.
Lemma Yb5F {F} (s:state 64 F)e w:eval s(panLang.Load One e)=Some(ValWord w) ->exists addr,eval s e=Some(ValWord addr) /\memaddrs s addr/\memory s addr=panSem.Word w.
Proof.
intro E;pose proof E as V;cbn[eval]in V;destruct(eval s e)as[[[addr]| |]|]eqn:A;try discriminate V.
exists addr;split;[reflexivity|split;[exact(YT7 s e addr _ A E)|exact(Ym0 s e addr w A E)]].
Qed.
Lemma release_lookup a:FLOOKUP Yi(Yb2Y a)=Some([(strlit "m",One)], (match a with ScratchMark=>Yh guestFn_scratch_release|FrameMark=>Yh guestFn_frame_mem_release end,One)).
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End QsY.
Module QzX.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import Qbw Qlg QaA Qap QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yb5G key:prog 64:=Seq(Assign Global key(Var Local(strlit "m")))(panLang.Return(Const(n2w 0))).
Definition Y4h f(x:exp 64):=Call(Some(None,None))f[x].
Lemma Yb5H {F} key(s t:state 64 F)mark value:Ya s(strlit "m")mark ->evaluate(Yb5G key,s)=(Some(panSem.Return value),t) ->globals t=globals s|+ (key,ValWord mark) /\ memory t=memory s.
Proof.
intros arg E;unfold Yb5G in E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite arg in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _<-;split;reflexivity|discriminate E].
Qed.
Theorem Yb5I {F} f key x(s t:state 64 F):FLOOKUP Yi f=Some([(strlit "m",One)],(Yb5G key,One)) ->code s=Yi ->evaluate(Y4h f x,s)=(None,t) ->exists mark,eval s x=Some(ValWord mark) /\globals t=globals s|+ (key,ValWord mark) /\ memory t=memory s/\locals t=locals s.
Proof.
intros Decl C E;destruct(YaD YF(Y4h f x)s)as[j J].
destruct(YCQ _ _ _ _ _ E J)as(vs&b&ls&sh&rv&z&n&Args&L&Body&_& -> &_).
rewrite C in L;destruct(Yd8 _ _ _ _ _ _ _ _ Decl L)as(m& -> &Arg& ->).
cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:V;[injection Args as ->|discriminate Args].
destruct(Yb5H _(set_locals ls(dec_clock s))z m rv Arg Body)as[G M];exists m;repeat split;auto.
Qed.
Definition Yb5J f key:=FLOOKUP Yi f=Some([(strlit "m",One)],(Yb5G key,One)).
Example scratch_release_decl:Yb5J(strlit "scratch_release")(strlit "scratch_ptr").
Proof. vm_compute;reflexivity. Qed.
Example frame_release_decl:Yb5J(strlit "frame_mem_release")(strlit "frame_mem_ptr").
Proof. vm_compute;reflexivity. Qed.
End QzX.
Module QPC.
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
Import QT QN QU QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QGW.
Import Parameters.
Inductive mark_source:=local_mark(key:mlstring)|Yb2a(key:mlstring)(offset:N).
Definition Yb5K a:exp 64:=match a with local_mark k=>Var Local k|Yb2a k off=>panLang.Load One(increment k(n2w off))end.
Definition saved_mark {F} (s:state 64 F)a(w:word 64):=match a with|local_mark k=>Ya s k w|Yb2a k off=>exists base,Ya s k base/\memory s(base+n2w off)%w=panSem.Word w end.
End QPC.
Module Qof.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import Qsu QO2 QzX QPC.
Inductive release_pair:=system_pair|Yb5L|continuation_pair|child_pair.
Definition Yb5M pair:=match pair with|system_pair=>Var Local(strlit "system_mark")|Yb5L=>Var Local(strlit "tx_frame_mark") |continuation_pair=>Var Local(strlit "child_mark") |child_pair=>panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w 208)])end:exp 64.
Definition Yb5N pair:=match pair with|system_pair|Yb5L=>panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 88)]) |continuation_pair=>Var Local(strlit "child_mem_mark") |child_pair=>panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w 224)])end:exp 64.
Definition Yb5O(x y:exp 64):=match x,y with|Var Local a,Var Local b=>bool_decide(a=b) |panLang.Load One(Op Add[Var Local a;panLang.Const i]),panLang.Load One(Op Add[Var Local b;panLang.Const j])=>bool_decide(a=b) &&bool_decide(i=j) |_,_=>false end.
Lemma Yb5P x y:Yb5O x y=true ->x=y.
Proof.
unfold Yb5O;repeat match goal with|- context[match ?z with _=>_ end]=>destruct z;try discriminate end;intros Q;first[apply bool_decide_spec in Q;congruence|apply andb_true_iff in Q as[A B];apply bool_decide_spec in A,B;congruence].
Qed.
Definition Yb5Q:=[system_pair;Yb5L;continuation_pair;child_pair].
Definition Yb5R(p:prog 64):=match p with|panLang.Call(Some(None,None))f[x]=>if bool_decide(f=strlit "scratch_release")then List.find(fun pair=>Yb5O x(Yb5M pair))Yb5Q else None|_=>None end.
Lemma Yb5S p pair:Yb5R p=Some pair ->p=Y4h(strlit "scratch_release")(Yb5M pair).
Proof.
destruct p;cbn[Yb5R];try discriminate;destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
destruct l as[|e[|more tail]];try discriminate;destruct(bool_decide(m=strlit "scratch_release"))eqn:F;[|discriminate];apply bool_decide_spec in F;subst m.
intro Found;apply List.find_some in Found as[_ Same];apply Yb5P in Same;subst;reflexivity.
Qed.
Definition Yb5T prior f(args:list(exp 64)):=if bool_decide(f=strlit "frame_mem_release")then match prior,args with Some pairing,[x]=>Yb5O x(Yb5N pairing)|_,_=>false end else true.
Fixpoint check_release_pair prior(p:prog 64):bool:=match p with|Seq a b=>check_release_pair prior a&&check_release_pair(Yb5R a)b|While _ b|Dec _ _ _ b=>check_release_pair None b|If _ l r=>check_release_pair None l&&check_release_pair None r|DecCall _ _ f _ b=>negb(bool_decide(f=strlit "frame_mem_release")) &&check_release_pair None b|panLang.Call(Some(_,Some(_,(_,h))))f args=>Yb5T prior f args&&check_release_pair None h|panLang.Call _ f args=>Yb5T prior f args|_=>true end.
End Qof.
Module Qa6q.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QO2 QG QPC Qof Qsu.
Local Opaque guestAst.
Local Opaque Yi evaluate.
Section Pairs.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
End Pairs.
End Qa6q.
Module Qli.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QO2 QsY QPC Qof Qsu Qa6q QZ.
Lemma Yb5U {F} tag(s t:state 64 F):locals t=locals s ->memory t=memory s ->memaddrs t=memaddrs s ->structs t=structs s ->eval t(Yb5N tag)=eval s(Yb5N tag).
Proof. intros L M D S;destruct tag;cbn[Yb5N eval lookup_kvar OPT_MMAP];rewrite L,?M,?D,?S;reflexivity. Qed.
Definition pair_words {F} tag(s:state 64 F)scratch frame:Prop:=match tag with|system_pair=>Ya s(strlit "system_mark")scratch/\exists p,Ya s(strlit "out")p/\Yj s p 88=panSem.Word frame|Yb5L=>Ya s(strlit "tx_frame_mark")scratch/\exists p,Ya s(strlit "out")p/\Yj s p 88=panSem.Word frame|continuation_pair=>Ya s(strlit "child_mark")scratch/\Ya s(strlit "child_mem_mark")frame|child_pair=>exists p,Ya s(strlit "child")p/\Yj s p 208=panSem.Word scratch/\Yj s p 224=panSem.Word frame end.
Lemma YJJ {F} (s:state 64 F)k off w:eval s(panLang.Load One(Op Add[Var Local k;panLang.Const(n2w off)]))=Some(ValWord w) ->exists p,Ya s k p/\Yj s p off=panSem.Word w.
Proof.
intro E;destruct(Yb5F _ _ _ E)as(addr&A&_&Cell).
destruct(QeQ.YBi s _ _ _ A)as(p&delta&P&D&Sum).
change(Some(ValWord(n2w off))=Some(ValWord delta))in D;injection D as<-;injection Sum as ->.
exists p;exact(conj P Cell).
Qed.
Lemma Yb5V {F} tag(s:state 64 F)scratch frame:eval s(Yb5M tag)=Some(ValWord scratch) ->eval s(Yb5N tag)=Some(ValWord frame) ->pair_words tag s scratch frame.
Proof.
destruct tag;intros S Fm.
- split;[exact S|exact(YJJ s _ _ _ Fm)].
- split;[exact S|exact(YJJ s _ _ _ Fm)].
- exact(conj S Fm).
- destruct(YJJ s _ _ _ S)as(p&P&S0);destruct(YJJ s _ _ _ Fm)as(q&Q&F0).
unfold Ya in P,Q;rewrite P in Q;injection Q as<-;exists p;auto.
Qed.
Local Opaque Yi guestAst evaluate.
End Qli.
Module Q8C.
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
Import asm.
Import QrP QO2 QG QzX QPC Qof Qsu Qli QbJ QZ.
Definition Yb5W:=strlit "child_mark".
Definition Yb5X:=strlit "child_mem_mark".
Definition Yb5Y i:=panLang.Load One(Op Add[Var Local(strlit "rec");panLang.Const(n2w i)]):exp 64.
Inductive phase:=unseen|first_read|pair_read.
Definition read_step(key:mlstring)sh e name offset:=match sh with One=>bool_decide(key=name) &&Yb5O e(Yb5Y offset)|_=>false end.
Definition Yb5Z k:=bool_decide(k<>Yb5W/\ k<>Yb5X).
Definition Yb5a phase k sh e:=if read_step k sh e Yb5W 48 then first_read else match phase with|first_read=>if read_step k sh e Yb5X 56 then pair_read else unseen|pair_read=>if Yb5Z k then pair_read else unseen|unseen=>unseen end.
Definition Yb5b phase p:=match phase with pair_read=>if YgT Yb5W p&&YgT Yb5X p then pair_read else unseen|_=>unseen end.
Definition legal phase f(args:list(exp 64)):=match args with[Var Local k]=>if bool_decide(f=strlit "scratch_release" /\k=Yb5W)then match phase with pair_read=>true|_=>false end else true|_=>true end.
Fixpoint checked phase(p:prog 64):=match p with|Dec k sh e q=>checked(Yb5a phase k sh e)q|If _ a b=>checked unseen a&&checked unseen b|Seq a b=>checked phase a&&checked(Yb5b phase a)b|While _ q=>checked unseen q|DecCall _ _ f args q=>legal phase f args&&checked unseen q|panLang.Call(Some(_,Some(_,(_,q))))f args=>legal phase f args&&checked unseen q|panLang.Call _ f args=>legal phase f args|_=>true end.
Definition check_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=checked unseen(fst(snd(snd d))).
Example continuation_sources_checked:forallb check_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma check_callee {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->checked unseen b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof continuation_sources_checked as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Section Observed.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with|unseen=>True|first_read=>exists rec w,Ya s(strlit "rec")rec/\Ya s Yb5W w/\Yj s rec 48=panSem.Word w|pair_read=>exists rec w v capture sh q,reached root start(Dec Yb5X sh(Yb5Y 56)q)capture/\ Ya capture(strlit "rec")rec/\Yj capture rec 48=panSem.Word w/\Yj capture rec 56=panSem.Word v/\clock s<=clock capture/\ Ya s Yb5W w/\Ya s Yb5X v end.
Lemma Yb5c(s u:state 64 F):clock u<=clock s ->FLOOKUP(locals u)Yb5W=FLOOKUP(locals s)Yb5W ->FLOOKUP(locals u)Yb5X=FLOOKUP(locals s)Yb5X ->observed pair_read s ->observed pair_read u.
Proof. intros Time A B(r&w&v&c&sh&q&R&K&X&Y&Earlier&W&V);exists r,w,v,c,sh,q;unfold Ya in*;rewrite A,B;repeat split;try assumption;lia. Qed.
Lemma Yb5d k sh e name off:read_step k sh e name off=true ->k=name/\sh=One/\e=Yb5Y off.
Proof. destruct sh;try discriminate;intros H;apply andb_true_iff in H as(K&E);apply bool_decide_spec in K;apply Yb5P in E;auto. Qed.
Lemma Yb5e mode k sh e q(s:state 64 F)v:reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed mode s ->observed(Yb5a mode k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold Yb5a;destruct(read_step k sh e Yb5W 48)eqn:A.
- destruct(Yb5d _ _ _ _ _ A)as(-> & -> & ->);destruct(YfC v(eq_sym Sh))as(w& ->).
destruct(YJJ _ _ _ _ V)as(rec&K&Cell);exists rec,w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
- destruct mode;[exact I| |].
+destruct(read_step k sh e Yb5X 56)eqn:B;[|exact I];destruct(Yb5d _ _ _ _ _ B)as(-> & -> & ->).
destruct(YfC v(eq_sym Sh))as(w& ->);destruct(YJJ _ _ _ _ V)as(rec&K&Cell).
destruct Old as(r&sm&K2&M&S);unfold Ya in K2;rewrite K in K2;injection K2 as<-.
exists rec,sm,w,s,One,q;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;reflexivity.
+destruct(Yb5Z k)eqn:N;[unfold Yb5Z in N;apply bool_decide_spec in N|exact I].
apply(Yb5c s _);try exact Old;try apply N.le_refl;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Theorem reached_phase p s:code start=Yi ->reached root start p s ->exists phase,checked phase p=true/\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(mode&Q&Seen);pose proof(YJ _ _ C _ _ Site)as Code;destruct H;cbn[checked]in Q.
+exists(Yb5a mode x sh e);split;[exact Q|eapply Yb5e;eassumption].
+exists mode;apply andb_true_iff in Q;tauto.
+exists(Yb5b mode p);apply andb_true_iff in Q;split;[tauto|].
destruct mode;try exact I;unfold Yb5b;destruct(_&&_)%bool eqn:Keep;[apply andb_true_iff in Keep as(K&Fm)|exact I].
apply(Yb5c s u);[exact(evaluate_clock _ _ _ _ H)|exact(Ymr _ _ K _ _ _ H I)|exact(Ymr _ _ Fm _ _ _ H I)|exact Seen].
+exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
Qed.
End Observed.
Theorem Yb5f {F} (start s:state 64 F)scratch frame:code start=Yi ->reached QG.entry_call start(Y4h(strlit "scratch_release")(Yb5M continuation_pair))s ->pair_words continuation_pair s scratch frame ->exists rec capture sh q,reached QG.entry_call start(Dec Yb5X sh(Yb5Y 56)q)capture/\ clock s<=clock capture/\Ya capture(strlit "rec")rec/\Yj capture rec 48=panSem.Word scratch/\Yj capture rec 56=panSem.Word frame.
Proof.
intros C Site(M&Fm);destruct(reached_phase start _ s C Site)as(phase&Q&Ob);destruct phase;try discriminate Q.
destruct Ob as(rec&a&b&u&sh&q&At&K&X&Y&Time&Ma&Fb);unfold Ya in M,Fm,Ma,Fb.
change(FLOOKUP(locals s)Yb5W=Some(ValWord scratch))in M;change(FLOOKUP(locals s)Yb5X=Some(ValWord frame))in Fm.
rewrite M in Ma;injection Ma as<-;rewrite Fm in Fb;injection Fb as<-;exists rec,u,sh,q;auto 7.
Qed.
End Q8C.
Module Qcw.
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
Import asm.
Import QO2 QG QzX QPC Qof Qsu Qli QZ Q8C QbJ Qak.
Definition finish_body:=Yh guestFn_finish_child.
Inductive phase:=unseen|finish_entry|record_bound.
Definition Yb5g f:=if bool_decide(f=strlit "finish_child")then finish_entry else unseen.
Definition Yb5h k sh(e:exp 64):=match sh,e with One,Var Global g=>bool_decide(k=strlit "rec" /\g=strlit "cur_cont")|_,_=>false end.
Definition advance phase k sh e:=match phase with|finish_entry=>if Yb5h k sh e then record_bound else unseen|record_bound=>if bool_decide(k<>strlit "rec")then record_bound else unseen|unseen=>unseen end.
Definition inspected k(_:shape)e:=read_step k One e Yb5X 56.
Fixpoint checked_at phase(p:prog 64):=match p with|Dec k sh e q=>(if inspected k sh e then match phase with record_bound=>true|_=>false end else true) &&checked_at(advance phase k sh e)q|Seq a b|If _ a b=>checked_at unseen a&&checked_at unseen b|While _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q))))_ _=>checked_at unseen q|_=>true end.
Definition Yb5i(d:funname*(list(varname*shape)*(prog 64*shape))):=checked_at(Yb5g(fst d))(fst(snd(snd d))).
Example finish_only_source:forallb Yb5i(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example finish_decl:FLOOKUP Yi(strlit "finish_child")=Some([],(finish_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi evaluate finish_body.
Lemma Yb5j rows f ps b rt:FLOOKUP(FUPDATE_LIST FEMPTY rows)f=Some(ps,(b,rt)) ->forallb Yb5i rows=true ->checked_at(Yb5g f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _))Check _ Found).
Qed.
Local Transparent Yi.
Lemma Yb5k {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->checked_at(Yb5g f)b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yb5j(functions guestAst)f ps q rt D finish_only_source).
Qed.
Local Opaque Yi.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with|unseen=>True|finish_entry=>reached root start finish_body s|record_bound=>exists entry rec,reached root start finish_body entry/\memory s=memory entry/\clock s=clock entry/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\Ya s(strlit "rec")rec end.
Lemma Yb5l(s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->reached root start b(set_locals ls(dec_clock s)) ->observed(Yb5g f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs&_&L&_)Site;unfold Yb5g;destruct(bool_decide _)eqn:Is;[apply bool_decide_spec in Is;subst f|exact I].
pose proof(Yak _ _ _ _ _ _ _ _ _ C finish_decl L)as ->;exact Site.
Qed.
Lemma Yb5m k sh e:Yb5h k sh e=true ->k=strlit "rec" /\sh=One/\e=Var Global(strlit "cur_cont").
Proof. unfold Yb5h;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H;intuition congruence. Qed.
Lemma Yb5n phase k sh e(s:state 64 F)v:eval s e=Some v ->sh=shape_of v ->observed phase s ->observed(advance phase k sh e)(set_var k v s).
Proof.
intros V Sh Old;destruct phase;[exact I| |].
- cbn[advance];destruct(Yb5h k sh e)eqn:R;[|exact I];destruct(Yb5m _ _ _ R)as(-> & -> & ->);destruct(YfC v(eq_sym Sh))as(w& ->).
exists s,w;split;[exact Old|split;[reflexivity|split;[reflexivity|split;[exact V|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn[advance];destruct(bool_decide _)eqn:K;[apply bool_decide_spec in K|exact I];destruct Old as(entry&rec&At&Mem&Time&Cur&W).
exists entry,rec;split;[exact At|split;[exact Mem|split;[exact Time|split;[exact Cur|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W.
Qed.
Theorem reached_phase p s:code start=Yi ->reached root start p s ->exists phase,checked_at phase p=true/\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(mode&Q&Obs);pose proof(YJ _ _ C _ _ Site)as Code;pose proof(reached_child _ _ _ _ _ _ Site H)as At;destruct H;cbn[checked_at]in Q.
+exists(advance mode x sh e);apply andb_true_iff in Q;split;[tauto|eapply Yb5n;eassumption].
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+exists(Yb5g f);exact(conj(Yb5k _ _ _ _ _ _ Code H)(Yb5l _ _ _ _ _ _ Code H At)).
+exists(Yb5g f);exact(conj(Yb5k _ _ _ _ _ _ Code H)(Yb5l _ _ _ _ _ _ Code H At)).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
Qed.
End Reach.
Theorem Yb5o {F} (start capture:state 64 F)rec sh q:code start=Yi ->reached QG.entry_call start(Dec Yb5X sh(Yb5Y 56)q)capture ->Ya capture(strlit "rec")rec ->exists entry,reached QG.entry_call start finish_body entry/\ clock capture=clock entry/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\memory capture=memory entry.
Proof.
intros C At K;destruct(reached_phase start _ _ C At)as(mode&Q&Obs);cbn[checked_at]in Q;apply andb_true_iff in Q as(OK&_).
destruct mode;try discriminate OK;destruct Obs as(entry&r&R&Mem&Time&Cur&W).
unfold Ya in W,K;rewrite K in W;injection W as<-;exists entry;auto.
Qed.
Theorem Yb5p {F} (start s:state 64 F)scratch frame:code start=Yi ->reached QG.entry_call start(Y4h(strlit "scratch_release")(Yb5M continuation_pair))s ->pair_words continuation_pair s scratch frame ->exists entry rec,reached QG.entry_call start finish_body entry/\clock s<=clock entry/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\ Yj entry rec 48=panSem.Word scratch/\Yj entry rec 56=panSem.Word frame.
Proof.
intros C Site Values;destruct(Yb5f _ _ _ _ C Site Values)as(rec&cap&sh&q&At&Before&K&X&Y).
destruct(Yb5o _ _ _ _ _ C At K)as(entry&R&Time&Cur&Mem).
exists entry,rec;split;[exact R|split;[lia|split;[exact Cur|unfold Yj in*;rewrite<-Mem;auto]]].
Qed.
End Qcw.
Module QdJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QO2 QPC Qof Qsu Q8C QbJ Qcw Qav.
Definition finish_header(p:prog 64):=match p with Dec k sh e _=>Yb5h k sh e|_=>false end.
Definition Yb5q f:=negb(bool_decide(f=strlit "finish_child")).
Definition outside_driver:=excludes_site finish_header Yb5q.
Definition Yb5r:=Yh guestFn_run_frames.
Local Opaque guestAst.
End QdJ.
Module Qc7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QcB Qcf QaI.
Open Scope N_scope.
Definition Yb5s(p:prog 64):=match p with|Dec k _ _(Seq(While _(Dec d _ _ _))_)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done") |_=>false end.
Definition Yb5t(f:funname):=bool_decide(f=strlit "run_frames").
Definition Yb5u(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>Yb5t f|_=>false end.
Definition Yb5v(f:funname)(p:prog 64):=match p with Call(Some(None,None))name[]=>bool_decide(name=f)|_=>false end.
Definition Yb5w(p:prog 64):=match p with panLang.Return(Var Local k)=>bool_decide(k=strlit "child")|_=>false end.
Definition Yb5x(p:prog 64):=match p with Seq a b=>Yb5v(strlit "run_frames")a&&Yb5w b|_=>false end.
Definition Yb5y(p:prog 64):=match p with Seq a b=>Yb5v(strlit "frame_start")a&&Yb5x b|_=>false end.
Definition Ymm {A:Type}(_:A):=false.
Definition YAK mark parent call:=forallb(Yrh mark call)(functions guestAst)=true/\ forallb(YaG(Yij mark parent)(fun _=>true))(functions guestAst)=true.
Example driver_origins_checked:YAK Yb5s Ymm Yb5t/\ YAK Yb5u Yb5x Ymm/\ YAK Yb5x Yb5y Ymm.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yb5z f p:Yb5v f p=true ->p=Call(Some(None,None))f[].
Proof.
unfold Yb5v;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma Yb60 p:Yb5w p=true ->p=panLang.Return(Var Local(strlit "child")).
Proof.
unfold Yb5w;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma Yb61 p:Yb5x p=true ->p=YpA.
Proof. destruct p;try discriminate;cbn[Yb5x];rewrite andb_true_iff;intros(A&B);rewrite(Yb5z _ _ A),(Yb60 _ B);reflexivity. Qed.
Lemma Yb62 p:Yb5y p=true ->p=Yce.
Proof. destruct p;try discriminate;cbn[Yb5y];rewrite andb_true_iff;intros(A&B);rewrite(Yb5z _ _ A),(Yb61 _ B);reflexivity. Qed.
Local Opaque guestAst Yi evaluate.
End Qc7.
Module Quq.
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
Import QyQ.
Open Scope N_scope.
Import Qea QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal QfS.
Import Qhj QbR Qbn QQ QbL QLB QCd QzL QdD QfX Qaj Qab QbK Qw5.
Local Opaque evaluate Yi.
Definition root_credit {F}(s:state 64 F)ev rec bound:=YaI s ev rec[] /\spendable s ev<=bound.
Lemma YzM {F}(s t:state 64 F)ev rec bound:Yx t=Yx s ->root_credit s ev rec bound ->root_credit t ev rec bound.
Proof.
intros Eq(Ch&Gas);split;[exact(proj1(Ys5 _ _ _ _ _ Eq Ch))|].
pose proof(f_equal fst Eq)as Mem;change(memory t=memory s)in Mem;unfold spendable,Ybk,Yj in*;rewrite Mem;exact Gas.
Qed.
Lemma Yb63 {F}(s t:state 64 F)ev rec err rv bound:mapped s ->empty_word s ->root_credit s ev rec bound ->YjS ev rec[] ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->root_credit t ev rec bound.
Proof.
intros M Em(Ch&Gas)Place Err E.
destruct(Yayd s t ev rec[]err rv M Em Ch Place Err E)as(Ct&Paid).
split;[exact Ct|];change(spendable t ev+1+Ygn t ev rec+0+Ygn s ev rec<=spendable s ev+1+Ygn s ev rec+0)in Paid;lia.
Qed.
Lemma Yb64 {F}(s t:state 64 F)ev rec rv bound:root_credit s ev rec bound ->YjS ev rec[] ->evaluate(Y6u,s)=(Some(panSem.Return rv),t) ->root_credit t ev rec bound.
Proof.
intros(Ch&Gas)Place Run;split;[exact(proj1(Yayn _ _ _ _ _ _ Ch Place Run))|].
destruct(YK6 _ _ _ _(proj1(proj2 Ch))Run)as(_& [Mem|(_&Keep)]).
- unfold spendable,Ybk,Yj;rewrite Mem;exact Gas.
- pose proof(proj1(Yayb _ _ _ Place))as Room;pose proof(proj1(proj2 Place))as Gap.
unfold spendable,Ybk,Yj;rewrite !Keep;[exact Gas| |];intros Eq;apply(f_equal w2n)in Eq;rewrite !YwE in Eq by lia;lia.
Qed.
Definition Yb65(r:option(panSem.result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Theorem Yb66 {F}(s t:state 64 F)ev rec ret bound:mapped s ->empty_word s ->YjS ev rec[] -> (forall entry z r,Yl entry=Yl s ->Yb65 r ->evaluate(prologue,entry)=(r,z) ->root_credit z ev rec bound) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->root_credit t ev rec bound.
Proof.
intros M Em Geo Pro Run;destruct(Yays _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
apply(YzM last t _ _ _ End), (Yb64 before last _ _ ret _);try assumption.
destruct Path as[(value&Body&Eq)|(exn&handler&Body&Err&Eq&Hcode&Catch)].
- exact(YzM z before _ _ _ Eq(Pro en z(Some(panSem.Return value))Entry Logic.I Body)).
- pose proof(Pro en z(Some(Exception(strlit "EvmErr")exn))Entry eq_refl Body)as Credit.
destruct(Yh5 handler before exn Hcode Err Catch)as(err&ls&u&rv&_&Local&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand;assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(split;[exact C|change(memaddrs(Yl en)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Entry;exact(proj2 M)]).
assert(Mz:mapped z)by exact(YI _ _ _ _ Body Men).
assert(Mst:mapped st)by(split;[exact Hcode|change(memaddrs(Yl st)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Hst;exact(proj2 Mz)]).
assert(Een:empty_word en)by(change(empty_word(Yl en));rewrite Entry;exact Em).
assert(Ez:empty_word z)by exact(YtF _ _ _ _(strlit "evm_empty")Een Body).
assert(Est:empty_word st)by(change(empty_word(Yl st));rewrite Hst;exact Ez).
apply(YzM u before _ _ _(f_equal(@Yx F)Res)).
exact(Yb63 st u ev rec err rv bound Mst Est(YzM z st _ _ _(f_equal(@Yx F)Hst)Credit)Geo Local Hand).
Qed.
End Quq.
Module Qlu.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import Qsu QO2 Qag.
Definition YZu:=strlit "frame_mem_ptr".
Definition Yb67:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"charge_with_memory";"copy_from_buffer";"execute_block";"extend_memory";"finish_child";"frame_mem_alloc";"frame_mem_release";"frame_new";"frame_open";"generic_call";"generic_create";"main";"mem_init";"op_call";"op_callcode";"op_calldatacopy";"op_codecopy";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_keccak";"op_log";"op_mcopy";"op_mload";"op_mstore";"op_mstore8";"op_return";"op_returndatacopy";"op_revert";"op_staticcall";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"start_child";"verify_stateless_new_payload"].
Definition Yb68 f:=negb(existsb(fun k=>bool_decide(f=k))Yb67).
Example closed_frame_ptr:forallb(entry_ok YZu Yb68)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yb69 {F} p(s t:state 64 F)r:code s=Yi ->keeps_key YZu Yb68 p=true ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)YZu=FLOOKUP(globals s)YZu.
Proof. intros C Q E;exact(Yap _ _ closed_frame_ptr(p,s)C Q r t E). Qed.
End Qlu.
Module Qcl.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import Qsu QO2 Qag Qr6.
Definition Yb6A:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"frame_open";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"start_child";"verify_stateless_new_payload"].
Definition Ynd f:=negb(existsb(fun k=>bool_decide(f=k))Yb6A).
Example active_writer_table:forallb(entry_ok(strlit "ev")Ynd)(functions guestAst)=true/\forallb(entry_ok(strlit "cur_cont")Ynd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example finish_dispatch_check:keeps_key(strlit "ev")Ynd Yef=true/\keeps_key(strlit "cur_cont")Ynd Yef=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yb6B {F} (s t:state 64 F)r:code s=Yi ->evaluate(Yef,s)=(r,t) ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(Yap _ _(proj1 active_writer_table)(Yef,s)C(proj1 finish_dispatch_check)r t E)|exact(Yap _ _(proj2 active_writer_table)(Yef,s)C(proj2 finish_dispatch_check)r t E)].
Qed.
End Qcl.
Module Qya.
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import Qhg.
Import list.
Import QaN QJ.
Definition Yb6C:=List.map(fun k=>(strlit k,One))["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Example Yb6D:FLOOKUP Yi(strlit "start_child")=Some(Yb6C,(Yh guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb6E {F} (s:state 64 F)vals pc ls rt:code s=Yi ->lookup_code(code s)(strlit "start_child")vals=Some(pc,(ls,rt)) ->YiX(set_locals ls(dec_clock s))YfT.
Proof.
intros C L;unfold lookup_code in L;rewrite C,Yb6D in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
cbv[Yb6C List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
repeat match goal with H:snd(_,One)=shape_of ?v|- _=>destruct(YfC v(eq_sym H))as(? & ->);clear H end.
intros key Inside;cbn[YfT List.map List.In]in Inside;repeat destruct Inside as[<-|Inside];try contradiction;eexists;reflexivity.
Qed.
End Qya.
Module QBm.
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
Import asm.
Import QO2 QG QPC Qof Qsu QbJ Qao.
Definition sk:=strlit "child_mark".
Definition fk:=strlit "child_mem_mark".
Inductive phase:=unseen|scratch_read|both_read.
Definition is_mark(k:mlstring)sh(f:mlstring) (args:list(exp 64))key name:=match sh,args with One,[]=>bool_decide(k=key/\ f=name)|_,_=>false end.
Definition Yb6F phase k sh f args:=if is_mark k sh f args sk(strlit "scratch_mark")then scratch_read else match phase with|scratch_read=>if is_mark k sh f args fk(strlit "frame_mem_mark")then both_read else unseen|both_read=>if bool_decide(k<>sk/\k<>fk)then both_read else unseen|unseen=>unseen end.
Definition admissible phase f(args:list(exp 64)):=if bool_decide(f=strlit "start_child")then match phase,args with|both_read,[a;b;Var Local x;Var Local y;c;d;e;z]=>bool_decide(x=sk/\y=fk)|_,_=>false end else true.
Fixpoint checked phase(p:prog 64):=match p with|Dec _ _ _ q|While _ q=>checked unseen q|If _ a b=>checked unseen a&&checked unseen b|Seq a b=>checked phase a&&checked unseen b|DecCall k sh f args q=>admissible phase f args&&checked(Yb6F phase k sh f args)q|panLang.Call(Some(_,Some(_,(_,q))))f args=>admissible phase f args&&checked unseen q|panLang.Call _ f args=>admissible phase f args|_=>true end.
Definition check_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=checked unseen(fst(snd(snd d))).
Example guest_start_pairs:forallb check_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma check_callee {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->checked unseen b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof guest_start_pairs as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Definition Yb6G name key:=FLOOKUP Yi name=Some([],(panLang.Return(Var Global key),One)) .
Example scratch_decl:Yb6G(strlit "scratch_mark")(strlit "scratch_ptr").
Proof. vm_compute;reflexivity. Qed.
Example frame_decl:Yb6G(strlit "frame_mem_mark")(strlit "frame_mem_ptr").
Proof. vm_compute;reflexivity. Qed.
Lemma Yb6H {F} (s t:state 64 F)name key pc ls sh ret:code s=Yi ->Yb6G name key ->QJ.entry_call s name[]pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->globals t=globals s/\FLOOKUP(globals s)key=Some ret.
Proof.
intros C D(vs&A&L&_)B;injection A as<-;unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in B.
destruct(FLOOKUP(globals s)key)eqn:Ptr;[|discriminate];destruct(_<=?_)in B;[injection B as -> <-;auto|discriminate].
Qed.
Lemma Yb6I k sh f args key name:is_mark k sh f args key name=true ->k=key/\sh=One/\f=name/\ args=[].
Proof. destruct sh,args;try discriminate;cbn[is_mark];intro H;apply bool_decide_spec in H;intuition. Qed.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition Yb6J(s:state 64 F):=exists tail,reached root start(DecCall sk One(strlit "scratch_mark")[]tail)s.
Lemma Yb6K(s t:state 64 F)f args b ls rt r:QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->clock t<clock s.
Proof. intros(_&_&_&T)E;pose proof(evaluate_clock _ _ _ _ E)as L;change(clock t<=clock s-1)in L;lia. Qed.
Definition observed phase(s:state 64 F):=match phase with|unseen=>True|scratch_read=>exists old w,Yb6J old/\clock s<clock old/\globals s=globals old/\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord w) /\Ya s sk w|both_read=>exists old w v,Yb6J old/\clock s<clock old/\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord w) /\FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord v) /\Ya s sk w/\Ya s fk v end.
Lemma Yb6L mode k sh f args q(s mid:state 64 F)body ls rt val:code s=Yi ->reached root start(DecCall k sh f args q)s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh ->observed mode s ->observed(Yb6F mode k sh f args)(set_var k val(set_locals(locals s)mid)).
Proof.
intros C Site Call B Shape Old;pose proof(Yb6K _ _ _ _ _ _ _ _ Call B)as Time;unfold Yb6F;destruct(is_mark k sh f args sk(strlit "scratch_mark"))eqn:A.
- destruct(Yb6I _ _ _ _ _ _ A)as(-> & -> & -> & ->);destruct(YfC val Shape)as(w& ->).
destruct(Yb6H _ _ _ _ _ _ _ _ C scratch_decl Call B)as(G&V).
exists s,w;split;[exists q;exact Site|split;[exact Time|split;[exact G|split;[exact V|]]]]. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct mode;[exact I| |].
+destruct(is_mark k sh f args fk(strlit "frame_mem_mark"))eqn:A2;[|exact I].
destruct(Yb6I _ _ _ _ _ _ A2)as(-> & -> & -> & ->);destruct(YfC val Shape)as(v& ->).
destruct(Yb6H _ _ _ _ _ _ _ _ C frame_decl Call B)as(_&V).
destruct Old as(prev&w&P&Earlier&G&S&W);rewrite G in V;exists prev,w,v;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact P|split;[exact(N.lt_trans _ _ _ Time Earlier)|auto 7]].
+destruct(bool_decide _)eqn:K;[apply bool_decide_spec in K|exact I].
destruct Old as(prev&w&v&R&Earlier&S&V&W&Vm);exists prev,w,v;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try solve[exfalso;intuition congruence];split;[exact R|split;[exact(N.lt_trans _ _ _ Time Earlier)|auto 7]].
Qed.
Theorem Yb6M p s:code start=Yi ->reached root start p s ->exists phase,checked phase p=true/\observed phase s.
Proof.
intros C Path;induction Path.
- exists unseen;split;reflexivity.
- destruct IHPath as(mode&Q&Ob);pose proof(YJ _ _ C _ _ Path)as Code;destruct H;cbn[checked]in Q.
+exists unseen;exact(conj Q I).
+exists mode;apply andb_true_iff in Q;tauto.
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+exists(Yb6F mode key sh f args);apply andb_true_iff in Q;split;[tauto|eapply Yb6L;eassumption].
Qed.
End Reach.
End QBm.
Module QGv.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QO2 QPC Qof Qsu QbJ Qao Qya QBm.
Import list.
Lemma Yb6N phase args:admissible phase(strlit "start_child")args=true ->phase=both_read/\exists a b c d e z,args=[a;b;Var Local sk;Var Local fk;c;d;e;z].
Proof.
unfold admissible;rewrite(proj2(bool_decide_spec _)eq_refl);destruct phase;try discriminate.
destruct args as[|a[|b[|x rest]]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
destruct rest as[|y rest];try discriminate;destruct y;try discriminate;destruct v;try discriminate.
destruct rest as[|c[|d[|e[|z[|more rem]]]]];try discriminate.
intros H;apply bool_decide_spec in H as(-> & ->);split;[reflexivity|exists a,b,c,d,e,z;reflexivity].
Qed.
Lemma Yb6O {F} (s:state 64 F)a b c d e z args pc ls sh scratch frame:code s=Yi ->Ya s sk scratch ->Ya s fk frame ->OPT_MMAP(eval s)[a;b;Var Local sk;Var Local fk;c;d;e;z]=Some args ->lookup_code(code s)(strlit "start_child")args=Some(pc,(ls,sh)) ->Ya(set_locals ls(dec_clock s))sk scratch/\Ya(set_locals ls(dec_clock s))fk frame.
Proof.
intros C S Fm A L;cbn[OPT_MMAP eval]in A;rewrite S,Fm in A.
repeat match type of A with context[eval s ?x]=>destruct(eval s x)eqn:? in A;[|discriminate A]end;injection A as<-.
unfold lookup_code in L;rewrite C,Yb6D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
split;reflexivity.
Qed.
End QGv.
Module Qes.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN.
Open Scope N_scope.
Definition Yru(gs:fmap mlstring(panSem.v 64)) :=match FLOOKUP gs(strlit "heap_ptr")with|Some(Val(Word p))=>if w2n p<=?w2n Yy then w2n Yy-w2n p else 1+w2n Yy|_=>1+w2n Yy end.
Lemma Yb6P gs:Yru gs<=2952790017.
Proof.
unfold Yru;change(w2n Yy)with 2952790016;destruct(FLOOKUP gs _)as[[[p]| |]|];try reflexivity;destruct(_<=?_);lia.
Qed.
Lemma Yb6Q {F} bytes pc ls rt(s t:state 64 F)val:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord bytes]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->Yru(globals t)<=Yru(globals s) /\ (w2n bytes<>0 ->Yru(globals t)<Yru(globals s)).
Proof.
intros C L E;unfold lookup_code in L;rewrite Yex in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdU _ _ bytes val)in E;[|exact C|reflexivity].
destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold Yru;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yac p bytes))(w2n Yy));[|lia].
destruct(N.leb_spec(w2n p)(w2n Yy))as[Within|Outside];[specialize(Room Within)|];split;intros;lia.
Qed.
End Qes.
Module Qdd.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ QhC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbq.
Import finite_map.
Import string.
Section Invariant.
Variable holds:fmap mlstring(panSem.v 64)->Prop.
Hypothesis unrelated:forall gs key v,YaD5 Global key=true ->holds gs ->holds(gs|+ (key,v)).
Definition Y7g {F} p:=forall(s t:state 64 F)r,mapped s ->holds(globals s) ->evaluate(p,s)=(r,t) ->successful r ->holds(globals t).
Definition Yb6R {F} f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->forall(s t:state 64 F)v,mapped s ->holds(globals s) ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->holds(globals t).
Definition Yta {F} allow:=forall f,allow f=true -> @Yb6R F f.
Lemma Yb6S {F} k key v(s:state 64 F) :YaD5 k key=true ->holds(globals s) ->holds(globals(set_kvar k key v s)).
Proof. destruct k;[auto|apply unrelated]. Qed.
Lemma Yb6T {F} p:inert_primitive p=true -> @Y7g F p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold sh_mem_load in E;repeat first[solve[injection E as<- <-;exact A]|solve[injection E as<- <-;exact(Yb6S _ _ _ s H A)]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma Yb6U {F} g b: @Y7g F b -> @Y7g F(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(bool_decide _);[injection E as<- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as<- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok||exact I];try solve[injection E as<- <-;contradiction].
all:exact(IH(clock u)ltac:(lia)u eq_refl t r(YI _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.
Lemma Yql {F} allow: @Yta F allow ->forall p,arena_check allow p=true -> @Y7g F p.
Proof.
intros Env p;induction p;cbn[arena_check];try apply Yb6T;try apply IHp;try(intros Check;apply Yb6U,IHp,Check).
all:intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;exact A];destruct(bool_decide _);[|injection E as<- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as<- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YI _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[inert_primitive]in Check;try discriminate Check.
all:try apply Bool.andb_true_iff in Check as[Check Safe].
all:destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;first[exact Post|exact(Yb6S _ _ _(set_locals(locals st)u)Safe Post)].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YI _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.
Lemma YDk {F} allow f: @Yta F allow -> @Yta F(YqS allow f).
Proof.
intros Env;unfold YqS;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(arena_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Yql allow Env body Check st t _ M A Run I)end.
Qed.
End Invariant.
End Qdd.
Module Qfz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import Qbq QT.
Definition YM4 f:=bool_decide(f=strlit "alloc").
Definition Yb6V:=map strlit["_node_needs_rlp";"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";
"rlp_bytes_encoded_len";"rlp_value_encoded_len";"_node_rlp_begin";"mpt_fail";"node_ref_len";"rlp_list_header_len";
"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";"memcpy";"rlp_encode_bytes";"memzero";"keccak_f1600";
"keccak_absorb_block";"keccak256";"node_hash_cached";"node_write_ref";"_node_rlp_finish"].
Definition Yb6W:=fold_left YqS Yb6V YM4.
End Qfz.
Module QoH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT Qlx.
Definition YNo:=match Yiw with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(If _ p _)))))=>p|_=>panLang.Skip end.
Definition YU8:=match Yiw with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(If _ _ p)))))=>p|_=>panLang.Skip end.
Definition Yb6X:=match Yiw with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(If e _ _)))))=>e|_=>Const(n2w 0)end.
Definition Yb6Y:=match YNo with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example fill_push_code:YNo=DecCall(strlit "cf")One(strlit "scratch_alloc")[Const(n2w 48)]Yb6Y.
Proof. reflexivity. Qed.
End QoH.
Module QjU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QN QU Qao Qab Qib.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QrI QdP.
Import asm.
Import QlW QaR QfC Qqm QJ.
Lemma YvJ {F} root(start:state 64 F)k sh e p(s t:state 64 F):reached root start(Dec k sh e p)s ->evaluate(Dec k sh e p,s)=(None,t) ->exists v last,eval s e=Some v/\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(None,last) /\t=YcU s last k.
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V in E;[|discriminate E].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(p,_))as[r last]eqn:R in E;injection E as -> <-.
exists v,last;split;[exact V|split;[eapply reached_child;[exact Site|apply dec_run;assumption]|auto]].
Qed.
Definition Yb6Z {F} root(start s t:state 64 F)rv:=exists(args:list(panSem.v 64))ls sh(entry last:state 64 F),reached root start(Yh guestFn_htab_del)entry/\ lookup_code(code s) (strlit "htab_del")args=Some(Yh guestFn_htab_del,(ls,sh)) /\ Yl entry=Yl s/\ locals entry=ls/\ evaluate(Yh guestFn_htab_del,entry)=(Some(panSem.Return rv),last) /\ Yl t=Yl last/\ (forall tab,Ya s(strlit "t")tab ->Ya entry(strlit "t")tab).
Lemma Yb6a {F} root(start s t:state 64 F):reached root start truncate_body s ->code s=Yi ->evaluate(truncate_body,s)=(None,t) ->locals t=locals s/\ exists rv,Yb6Z root start s t rv/\ (rv<>ValWord(n2w 1) ->t=set_clock(clock t)s).
Proof.
intros Site C E;destruct(YvJ _ _ _ _ _ _ _ _ Site E)as(pos&u&_&R1&Tail& ->).
destruct(YvJ _ _ _ _ _ _ _ _ R1 Tail)as(leaf&z&_&R2&Call& ->).
lazymatch type of Call with evaluate(_,?q)=_=>set(arg_state:=q)in*end.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call.
destruct(extra.OPT_MMAP _ _)as[args|]eqn:A in Call;try discriminate Call.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in Call;try discriminate Call.
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
assert(Code:code arg_state=Yi)by exact C.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(clock arg_state=?0)eqn:Clock in Call;try discriminate Call;rewrite fix_clock_evaluate in Call.
lazymatch type of Call with context[evaluate(?p,?st)]=>set(entry:=st)in*;destruct(evaluate(p,entry))as[[r|]last]eqn:B in Call end;try discriminate Call.
destruct r;try discriminate Call;destruct(negb _)in Call;try discriminate Call;injection Call as<-.
lazymatch goal with|- locals ?t=locals s/\ _=>set(finish:=t)end.
assert(Loc:locals finish=locals s).
{ unfold finish;apply YaXu with(v:=pos);apply YaXu with(v:=leaf);reflexivity. }
split;[exact Loc|exists v;split].
- exists args,(locals entry),One,entry,last;split;[eapply reached_child;[exact R2|eapply called_run with(rt:=One);exists args;split;[exact A|split;[exact L|apply N.eqb_neq;exact Clock]]]|];repeat split;try exact B;try reflexivity;try exact L.
intros tab H;cbn[extra.OPT_MMAP]in A.
assert(Ta:FLOOKUP(locals arg_state) (strlit "t")=Some(ValWord tab)).
{ unfold arg_state;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact H. }
change(FLOOKUP(locals arg_state) (strlit "t"))with(eval arg_state(Var Local(strlit "t")))in Ta.
rewrite Ta in A;cbn[option.OPTION_BIND Basics.compose]in A.
lazymatch type of A with context[eval arg_state ?k]=>destruct(eval arg_state k)eqn:Key in A end;[|discriminate A].
cbn[option.OPTION_BIND Basics.compose]in A;injection A as<-;reflexivity.
- intro Miss;apply YaXv;[exact Loc|exact(YaXt entry last v C B Miss)].
Qed.
End QjU.
Module Qa6r.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaN QJ QU QN.
Open Scope N_scope.
Import Qa6 QrZ Qax Qa17 Qa1A Qas QT.
Local Opaque Yi evaluate.
Lemma Yb6b {F} g args tail(s t:state 64 F)out:code s=Yi ->evaluate(Seq(If g(panLang.Call(Some(None,None)) (strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(bool_decide(w=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;subst w;reflexivity.
- cbn[negb]in E;destruct(evaluate(panLang.Call _ _ _,s))as[[r|]u]eqn:R;[injection E as -> ->|];exfalso;exact(Y71 _ _ _ _ C R I).
Qed.
Theorem Yb6c {F} (s t:state 64 F)hp fp sp arr p n np nl flag out:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->evaluate(YaH4,s)=(Some(panSem.Return out),t) ->exists q,out=YtD q/\memory t(q+n2w 64)%w=panSem.Word np/\memory t(q+n2w 72)%w=panSem.Word nl/\0<w2n nl.
Proof.
intros C Ptr Ord A P Narg Cn E.
pose proof(Yb6b _ _ _ s t out C E)as Guard.
cbn[eval]in Guard;rewrite Cn in Guard;cbn[ValWord word_cmp]in Guard.
assert(Pos:0<w2n nl).
{ destruct(N.eq_dec(w2n nl)0)as[Zero|Pos];[|lia].
assert(Z:nl=n2w 0)by(rewrite<-Zero;apply eq_sym,n2w_w2n).
subst nl;cbn in Guard;discriminate. }
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y7w(strlit "rec"),entry)=(Some(panSem.Return out),u) ->out=YtD q/\(memory u(q+n2w 64)%w=panSem.Word np/\memory u(q+n2w 72)%w=panSem.Word nl) /\ (forall a,Yx2 q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Trace:store_trace entry q(YtD q) (YaAW arr p n np nl) (Y7w(strlit "rec"))).
{ apply(YaAY entry q arr p n np nl flag);unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct(YaAU _ _ _ _ _ _ _ _ eq_refl Trace Run)as(Val&_&Mem).
split;[exact Val|split].
- split;[rewrite Mem,YVJ;[reflexivity|vm_compute;reflexivity|repeat constructor]|rewrite Mem,YVJ;[reflexivity|vm_compute;reflexivity|repeat constructor]].
- intros a Away;rewrite Mem;apply YaAZ;[repeat constructor|exact Fit|exact Away]. }
destruct(YaHL(strlit "rec")s t hp fp sp out(fun u q=>memory u(q+n2w 64)%w=panSem.Word np/\ memory u(q+n2w 72)%w=panSem.Word nl)C Ptr Ord Ready E)as(q&u&Val&Mem&Cell&_);exists q;rewrite Mem;tauto.
Qed.
End Qa6r.
Module Qa6s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qas QhC QGo Qax QU.
Open Scope N_scope.
Import Q8U.
Local Opaque Yi evaluate.
Import QtE Qa0a Q0y.
Import Qa0y Qad Q8t QfC QrZ.
Import asm.
Import lemmas.
Import Qgv Qad Q8t.
Import Parameters.
Import QrZ Qa14 QdA Qa16 Qa6 Qa1A Qa15 Qa17 Qa6r.
Definition Yb6d {F} (t:state 64 F)out:=forall q,out=YtD q ->memory t(q+n2w 8)%w=Word(n2w 1) ->exists nib len,memory t(q+n2w 64)%w=Word nib/\ memory t(q+n2w 72)%w=Word len/\ 0<w2n len.
Lemma Yb6e {F} (s t:state 64 F)hp fp sp br arr p n out:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->w2n br+176<=w2n hp ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->YvD s t(w2n sp) /\ Yb6d t out.
Proof.
intros C Ptr O Room B A P Narg E.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y7w(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->out=YtD q/\ memory u(q+n2w 8)%w=Word(n2w 2) /\ (forall a,Yx2 q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q/\ Ya entry(strlit "br")br/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Args as(Q&Br&Arr&Src&Len).
destruct(YaAc entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val&_&Fields&High).
split;[exact Val|split;[exact(proj1(proj2 Fields))|exact High]]. }
destruct(YaHL(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 8)%w=Word(n2w 2))C Ptr O Ready E)as(q&u&Val&Mem&Node&High).
split;[exact High|intros r R Kind];rewrite Val in R;injection R as<-;rewrite Mem,Node in Kind;discriminate.
Qed.
Theorem Yb6f {F} (s t:state 64 F)hp fp sp arr p n out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->YvD s t(w2n sp) /\ Yb6d t out.
Proof.
intros M Ptr O A P Narg E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&br&z&u& [= <-] &L&Run&Frame& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in*end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(YaGo input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaG0 input z hp fp sp 176 _ Ptr O Fresh)as(Pt&Ot).
assert(Floor:w2n Yy<=w2n sp)by(change(w2n Yy)with scratchStart;destruct O as(_&_&Low&Order&_);lia).
destruct Fresh as(-> &Room&Limit&_&Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fields:Ya entry(strlit "br")hp/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Fields as(B&Arr&Src&Len).
assert(C:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
destruct(Yb6e entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame)as(High&Slice).
split;[|exact Slice];intros a Above;change(memory u a=memory s a);rewrite High by exact Above;apply Other;right;clear -Above Room Limit Floor;lia.
Qed.
Lemma Yb6g {F} (s t:state 64 F)hp fp sp arr p n np nl flag out:code s=Yi ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->evaluate(YaH4,s)=(Some(panSem.Return out),t) ->YvD s t(w2n sp) /\ Yb6d t out.
Proof.
intros C Ptr O A P Narg Cn E.
destruct(Yb6c s t hp fp sp arr p n np nl flag out C Ptr O A P Narg Cn E)as(r&V&Nib&Len&Pos).
split;[|intros x X Kind;rewrite V in X;injection X as<-;exists np,nl;auto].
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec") (ValWord q) (set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y7w(strlit "rec"),entry)=(Some(panSem.Return out),u) ->out=YtD q/\ True/\ (forall a,Yx2 q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(R:YaAa entry u q out ExtensionFrame).
{ apply(YaAd entry u q arr p n np nl flag out);try assumption;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct R as(Val&_&_&High);auto. }
destruct(YaHL _ s t hp fp sp out(fun _ _=>True)C Ptr O Ready E)as(q&u&Val&Mem&_&High).
exact High.
Qed.
Theorem Yb6h {F} (s t:state 64 F)hp fp sp arr p n out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->YvD s t(w2n sp) /\ Yb6d t out.
Proof.
intros M Ptr O A P Narg E.
destruct(YaGy s t hp fp sp arr p n out M Ptr O A P Narg E)as(u&final&next&path&len&flag&Mu&Pu&Ou&Rise&High&Au&Src&Size&Cn&G&Mem&Finish).
assert(After:YvD u final(w2n sp) ->Yb6d final out ->YvD s t(w2n sp) /\ Yb6d t out).
{ intros H Slice;split;[intros a Lo;rewrite Mem,H,High by exact Lo;reflexivity|unfold Yb6d in*;rewrite Mem;exact Slice]. }
destruct(YaH5 u final out Finish)as[Leaf|Ext].
- destruct(YaH7 u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf)as(Val&Room&Pt&Ot&Kept).
apply After;[exact Kept|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(Yb6g u final next fp sp arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou Au Src Size Cn Ext)as[H S];auto.
Qed.
Theorem Yb6i {F} (s t:state 64 F)hp fp sp p n out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->YvD s t(w2n sp) /\ Yb6d t out.
Proof.
intros M Ptr O P Narg E.
destruct(YaGw s t hp fp sp out M Ptr O E)as(count&entry&final&Frame&Me&Arr&Local&G&Mem&Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> &Pair)|(-> &Branch)];destruct Frame as(_&Alloc&Ord&_&High).
- destruct(Yb6h entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair)as[Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold Yb6d in*;rewrite Mem;exact Slice].
- destruct(Yb6f entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch)as[Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold Yb6d in*;rewrite Mem;exact Slice].
Qed.
End Qa6s.
Module Qa6t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qas QrZ QGo QtE Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1 Qa6s Qa1C.
Theorem Yb6j {F} (s t:state 64 F)hp fp sp p n out:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->YvD s t(w2n sp) /\ Yb6d t out.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG6 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHW _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
destruct(YaHZ _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- split;[exact High|intros q Eq;rewrite Val in Eq;discriminate].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(Yb6i body_entry v hp fp sp p n out Mz Pz Oz(proj1 Src) (proj2 Src)List)as(Kept&Slice).
split;[intros a Lo;change(memory v a=memory s a);rewrite Kept by exact Lo;apply High,Lo|exact Slice].
Qed.
Corollary Yb6k {F} args pc ls rt(s t:state 64 F)hp fp sp out:lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->YvD s t(w2n sp) /\ Yb6d t out.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(Yb6j _ _ hp fp sp p n out)in E;[exact E|exact M|exact P|exact O| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa6t.
