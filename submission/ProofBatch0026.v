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
Definition Yb5C a j r:=2*r+(a/2^j mod 2).
Lemma Yb5D a j:a/2^j=2*(a/2^(N.succ j))+(a/2^j mod 2).
Proof.
rewrite N.pow_succ_r' by lia.
replace(2*2^j)with(2^j*2)by ring.
rewrite<-N.Div0.div_div by(try apply N.pow_nonzero;discriminate).
exact(N.div_mod(a/2^j)2 ltac:(discriminate)).
Qed.
Lemma division_initial a:a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;reflexivity. Qed.
Lemma division_bit a j q r:prefix_division a(N.succ j)q r ->let v:=Yb5C a j r in if v<? 192 then prefix_division a j q v else prefix_division a j(N.lor q(2^j)) (v-192).
Proof.
intros(hi& -> &Prefix&Small)v.
pose proof(Yb5D a j)as Split;rewrite Prefix in Split.
assert(Next:a/2^j=192*(2*hi)+v)by(unfold v,Yb5C;lia).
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
exists(2*hi+1);repeat split;try assumption;unfold v,Yb5C in*;lia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/192/\r=a mod 192.
Proof.
intros(hi&Q&A&R);change(2^0)with 1 in*;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
Lemma Yb5E a:a<=2^32 ->45000+34000*(a/192)<dimword 64.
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
Import Qjf Qa6j QT QU QBL Qa1b Qa0h QFt.
Open Scope N_scope.
Definition Yb5F:exp 64:=Op And[panLang.Shift ast.Lsr(local_arg "a") (local_arg "i");panLang.Const(n2w 1)].
Definition Yb5G:exp 64:=Op Or[panLang.Shift ast.Lsl(local_arg "r") (panLang.Const(n2w 1));Yb5F].
Definition Yb5H:prog 64:=If(Cmp NotLower(local_arg "r") (local_arg "b")) (Seq(Assign Local(strlit "r")(Op Sub[local_arg "r";local_arg "b"])) (Assign Local(strlit "q")Yb4l))panLang.Skip.
Definition Yb5I:=Seq(YxZ(strlit "i")) (Seq(Assign Local(strlit "r")Yb5G)Yb5H).
Definition Yb5J:=While(Ya2O(strlit "i"))Yb5I.
Lemma Yb5K {F} (s:state 64 F)a i:Ya s(strlit "a")a ->Ya s(strlit "i")i ->w2n i<64 ->eval s Yb5F=Some(ValWord(n2w(w2n a/2^w2n i mod 2))).
Proof.
intros A I Bits;cbn[Yb5F eval local_arg extra.OPT_MMAP];rewrite A,I.
assert(Lt:(dimindex 64<=?w2n i)=false)by(apply N.leb_gt;exact Bits).
cbn[ValWord wordLang.word_sh];unfold wordLang.word_sh;rewrite Lt,Bool.andb_false_r.
change(Some(ValWord(word_and(word_lsr a(w2n i)) (n2w 1)))=Some(ValWord(n2w(w2n a/2^w2n i mod 2)))).
unfold word_and;rewrite w2n_lsr;change(w2n(n2w 1:word 64))with(N.ones 1).
rewrite N.land_ones;reflexivity.
Qed.
Lemma Yb5L {F} (s:state 64 F)a i r:Ya s(strlit "a")a ->Ya s(strlit "i")i ->Ya s(strlit "r")r ->w2n i<64 ->w2n r<192 ->eval s Yb5G=Some(ValWord(n2w(Yb5C(w2n a)(w2n i)(w2n r)))).
Proof.
intros A I R Small Low;pose proof(Yb5K _ _ _ A I Small)as Bit.
unfold Yb5G;cbn[eval extra.OPT_MMAP local_arg];rewrite R,Bit.
set(b:=w2n a/2^w2n i mod 2).
change(Some(ValWord(word_or(word_lsl r 1) (word_or(n2w b)(n2w 0))))=Some(ValWord(n2w(2*w2n r+b)))).
rewrite YaLR;replace r with(n2w(w2n r):word 64)at 1 by apply n2w_w2n.
rewrite word_lsl_n2w;change(dimindex 64-1<?1)with false;unfold word_or.
rewrite !w2n_n2w;assert(B:b<2)by(unfold b;apply N.mod_lt;discriminate).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^1)with 2;lia).
rewrite N.lor_comm,pack_lanes by exact B;change(2^1)with 2;replace(b+w2n r*2)with(2*w2n r+b)by ring;reflexivity.
Qed.
Lemma Yb5M {F} (s:state 64 F)q i:Ya s(strlit "q")q ->Ya s(strlit "i")i ->w2n i<64 ->eval s Yb4l=Some(ValWord(n2w(N.lor(w2n q)(2^w2n i)))).
Proof.
intros Q I Bits;cbn[Yb4l eval QFt.local_arg QaY.local_arg extra.OPT_MMAP];rewrite Q,I.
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
Import Qjf Qa6j QT QU QbB QFt.
Open Scope N_scope.
Import Qa6k QaZ.
Local Opaque evaluate.
Definition division_state {F} (s:state 64 F)a(i:N):=exists iw q r,Ya s(strlit "a")a/\Ya s(strlit "b") (n2w 192) /\ Ya s(strlit "i")iw/\Ya s(strlit "q")q/\Ya s(strlit "r")r/\ w2n iw=i/\ prefix_division(w2n a)i(w2n q) (w2n r).
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals]in*;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F)a j:j<64 ->division_state s a(N.succ j) ->evaluate(Yb5I,s)=(None,t) ->division_state t a j.
Proof.
intros Bits(iw&q&r&A&B&I&Q&R&Index&Inv)Run.
destruct(Ya2 _ _ _ _ Run)as(u&Dec&Tail).
destruct(YcZ _ _ _ _ Dec)as(iv&V& ->).
cbn[eval extra.OPT_MMAP]in V;rewrite I in V;injection V as<-.
set(jw:=(iw-n2w 1)%w);set(u:=set_var(strlit "i")(ValWord jw)s)in*.
assert(J:w2n jw=j)by(unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64))with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(Ya2 _ _ _ _ Tail)as(z&Shift&Branch).
destruct(YcZ _ _ _ _ Shift)as(rv&V& ->).
assert(Low:w2n r<192)by(destruct Inv as(? &_&_&L);exact L).
change(eval u Yb5G=Some rv)in V.
rewrite(Yb5L u a jw r ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(unfold u;slots)ltac:(lia)Low),J in V.
injection V as<-;set(v:=Yb5C(w2n a)j(w2n r))in*.
set(z:=set_var(strlit "r")(ValWord(n2w v))u)in*.
assert(Fit:v<dimword 64)by(unfold v,Yb5C;pose proof(N.mod_lt(w2n a/2^j)2 ltac:(discriminate));change(dimword 64)with 18446744073709551616;lia).
assert(Zr:Ya z(strlit "r")(n2w v))by(unfold z;slots).
assert(Zb:Ya z(strlit "b")(n2w 192))by(unfold z,u;slots).
pose proof(division_bit _ _ _ _ Inv)as Step;cbv zeta in Step;fold v in Step.
change(evaluate(Yb5H,z)=(None,t))in Branch.
rewrite evaluate_eqn in Branch;cbn[Yb5H evaluate_body eval QFt.local_arg]in Branch;rewrite Zr,Zb in Branch.
cbn[ValWord word_cmp]in Branch.
rewrite word_lo_w2n in Branch;change(w2n(n2w 192:word 64))with 192 in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct(v<?192)eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t))in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
exists jw,q,(n2w v);repeat split;try(unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(Ya2 _ _ _ _ Branch)as(y&Sub&Write).
destruct(YcZ _ _ _ _ Sub)as(rv&V& ->).
cbn[eval QFt.local_arg extra.OPT_MMAP]in V;rewrite Zr,Zb in V;injection V as<-.
set(rw:=(n2w v-n2w 192)%w:word 64);set(y:=set_var(strlit "r")(ValWord rw)z)in*.
destruct(YcZ _ _ _ _ Write)as(val&V& ->).
change(eval y Yb4l=Some val)in V.
rewrite(Yb5M y q jw ltac:(unfold y,z,u;slots)ltac:(unfold y,z,u;slots)ltac:(lia)),J in V;injection V as<-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try(unfold y,z,u;slots);try exact J.
assert(High:192<=v)by(apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-192).
{ unfold rw;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;change(192<=w2n(n2w v:word 64));rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply Yb4p;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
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
Import Qjf Qa6j QT QU QBL QFt.
Open Scope N_scope.
Import Qa6k Qa6l QhS Qa1.
Local Opaque evaluate.
Lemma division_loop_exit {F} (s t:state 64 F)a i:i<=64 ->division_state s a i ->evaluate(Yb5J,s)=(None,t) ->division_state t a 0.
Proof.
revert s;induction i using(well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as(iw&q&r&A&B&I&Q&R&Index&D).
rewrite evaluate_eqn in E;cbn[Yb5J evaluate_body]in E;rewrite fix_clock_evaluate in E.
cbn[Ya2O eval]in E;rewrite I in E;cbn[ValWord word_cmp]in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64))with 0%Z in E.
destruct(Z.ltb_spec 0(Z.of_N i))as[Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(Yb5I,dec_clock s))as[res u]eqn:Body.
destruct(Yb4t Yb5I eq_refl _ _ _ Body)as[Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1))by lia.
apply(H(i-1)ltac:(lia)u ltac:(lia));[|exact E].
apply(division_iteration(dec_clock s)u a(i-1)ltac:(lia));[|exact Body].
rewrite<-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0)by lia;rewrite Z in D,Index;injection E as<-;exists iw,q,r;repeat split;assumption||reflexivity.
Qed.
Definition Yb5N:=panLang.Return(panLang.RStruct[local_arg "q";local_arg "r"]):prog 64.
Definition Yb5O:=Dec(strlit "q")One(panLang.Const(n2w 0)) (Dec(strlit "r")One(panLang.Const(n2w 0)) (Dec(strlit "i")One(panLang.Const(n2w 64)) (Seq Yb5J Yb5N))).
Definition quotient_result(a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/192):word 64);ValWord(n2w(w2n a mod 192):word 64)].
Local Ltac slots:=unfold Ya in*;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w 192) ->evaluate(Yb5O,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E)as(q0&t1&Init&B1&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(r0&t2&Init&B2&_);injection Init as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(i0&t3&Init&B3&_);injection Init as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq Yb5J Yb5N,entry)=(Some(panSem.Return val),t3))in B3.
rewrite evaluate_eqn in B3;cbn[evaluate_body]in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(Yb5J,entry))as[[res|]u]eqn:L.
{ injection B3 as -> ->;exfalso;exact(YOc(fun _=>false) (fun _=>False)ltac:(intros e X;discriminate X)Yb5J eq_refl _ _ _ L). }
assert(Init:division_state entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try(unfold entry;slots);apply division_initial;exact(w2n_lt a). }
destruct(division_loop_exit entry u a 64 ltac:(lia)Init L)as(iw&q&r&_&_&_&Q&R&_&D).
destruct(division_answer _ _ _ D)as(Qu&Re).
rewrite evaluate_eqn in B3;cbn[Yb5N evaluate_body eval local_arg extra.OPT_MMAP]in B3;rewrite Q,R in B3.
cbn[option.OPTION_BIND option_map]in B3;destruct(_<=?_)in B3;[injection B3 as<- _|discriminate].
unfold quotient_result;rewrite<-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.
Definition Yb5P:=match Yh guestFn_udivmod with Seq p _=>p|_=>panLang.Skip end.
Definition Yb5Q:=match Yh guestFn_udivmod with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Example division_shape:Yh guestFn_udivmod=Seq Yb5P(Seq Yb5Q Yb5O).
Proof. reflexivity. Qed.
Theorem Yb5R {F} (s t:state 64 F)a val:Ya s(strlit "a")a ->Ya s(strlit "b")(n2w 192) ->evaluate(Yh guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb5P,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5P Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s(Cmp Lower(local_arg "a") (local_arg "b"))=Some(ValWord(if w2n a<?192 then n2w 1 else n2w 0))).
{ cbn[local_arg eval];rewrite A,B;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn Yb5Q s)in E.
change Yb5Q with(If(Cmp Lower(local_arg "a")(local_arg "b")) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]))panLang.Skip)in E.
cbn[evaluate_body]in E;rewrite Cond in E;destruct(N.ltb_spec(w2n a)192)as[Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s)with|(None,u)=>evaluate(Yb5O,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval local_arg extra.OPT_MMAP]in E;rewrite A in E.
cbn[option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(Yb5O,u)|(Some _ as res,u)=>(res,u)end=(Some(panSem.Return val),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;exact(initialized_answer s t a val A B E).
Qed.
End Qa6m.
Module Qn8.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QJ Qa6f Qa6g Qam QN QU QQ.
Open Scope N_scope.
Import Qa6m Qa6j Qrv QU QT QQ.
Import extra.
Definition pairing_div_args:list(exp 64):=[Var Local(strlit "n");panLang.Const(n2w 192)].
Example udivmod_declaration:FLOOKUP Yi(strlit "udivmod")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udivmod,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Import Qaj QcZ.
Lemma division_preserves_frame {F} (s t:state 64 F)r:code s=Yi ->Ya s(strlit "b")(n2w 192) ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb5P,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb5P Yh guestFn_udivmod body evaluate_body eval];rewrite B.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Ygp no_reads YhH(Seq Yb5Q Yb5O)ltac:(reflexivity)s t r C E).
Qed.
Lemma pairing_division_effect {F} (s mid:state 64 F)n pc ls rt v:code s=Yi ->Ya s(strlit "n")n ->entry_call s(strlit "udivmod")pairing_div_args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) ->v=quotient_result n/\Yx mid=Yx s.
Proof.
intros C N(vs&Args&Look&Clock)Run.
cbn[pairing_div_args extra.OPT_MMAP eval]in Args;rewrite N in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?entry)=_=>split;[exact(Yb5R entry mid n v eq_refl eq_refl Run)|exact(division_preserves_frame entry mid _ C eq_refl Run)]end.
Qed.
Definition Yb5S:=match Yl1 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Yb5T:=match Yl1 with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition Yb5U:=Seq Yb4O(Seq length_guard Yv4).
Definition Yb5V:=DecCall(strlit "qr")(Comb[One;One])(strlit "udivmod")pairing_div_args Yb5U.
Example wrapper_reads:Yl1=Dec(strlit "msg")One Yb5S(Dec(strlit "n")One Yb5T Yb5V).
Proof. reflexivity. Qed.
Definition Yb5W {F} (s:state 64 F)n:=exists msg,eval s Yb5S=Some(ValWord msg) /\ eval(set_var(strlit "msg")(ValWord msg)s)Yb5T=Some(ValWord n).
Lemma YTB {F} mark target(u s:state 64 F)key sh e b w:mark(Dec key sh e b)=false ->eval s e=Some(ValWord w) ->caller_path mark target u(Dec key sh e b)s ->caller_path mark target u b(set_var key(ValWord w)s).
Proof. intros Off Val P;inversion P;subst;try congruence;match goal with H:eval s e=Some _|- _=>rewrite Val in H;injection H as<- end;assumption. Qed.
Lemma Yb5X {F} mark target(u s:state 64 F)key sh f args b:mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->exists pc ls rt v mid,entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off P;inversion P;subst;try congruence;eauto 9. Qed.
Theorem Yb5Y {F} (s caller:state 64 F)n:code s=Yi ->Yb5W s n ->caller_path Y7r Yv4 caller Yl1 s ->exists charge paid,Yx charge=Yx s/\code charge=Yi/\ FLOOKUP(locals charge)(strlit "qr")=Some(quotient_result n) /\ reached Yl1 s Yb4O charge/\ evaluate(Yb4O,charge)=(None,paid) /\ evaluate(length_guard,paid)=(None,caller).
Proof.
intros C(msg&M&N)P;rewrite wrapper_reads in P.
pose proof(YTB _ _ _ _ _ _ _ _ _ eq_refl M P)as PM.
pose proof(YTB _ _ _ _ _ _ _ _ _ eq_refl N PM)as PN.
set(s1:=set_var(strlit "msg")(ValWord msg)s)in*.
set(s2:=set_var(strlit "n")(ValWord n)s1)in*.
destruct(Yb5X Y7r _ _ _ _ _(strlit "udivmod")_ _ ltac:(vm_compute;reflexivity)PN)as(pc&ls&rt&v&mid&Entry&Run&Rest).
destruct(pairing_division_effect s2 mid n pc ls rt v C eq_refl Entry Run)as(Val&Frame).
set(charge:=set_var(strlit "qr")v(set_locals(locals s2)mid))in*.
destruct(Yb4j _ _ _ _ _ _ eq_refl Rest)as(paid&Meter&PG).
destruct(Yb4j _ _ _ _ _ _ eq_refl PG)as(here&Guard&PB).
pose proof(Yb4k Y7r Yv4 _ _ ltac:(vm_compute;reflexivity)PB)as Eq;subst here.
exists charge,paid;split;[exact Frame|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
split;[unfold charge;rewrite<-Val;reflexivity|].
split;[|auto].
rewrite wrapper_reads;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact M|reflexivity]]|eapply dec_run;[exact N|reflexivity]]|eapply continuation_run;[exact Entry|exact Run|rewrite Val;reflexivity|]]|apply seq_left_run].
destruct Entry as(vs&Args&Look&Clock);unfold lookup_code in Look;change(code s2)with(code s)in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as _ _<-;rewrite Val;reflexivity|discriminate].
Qed.
Definition Yb5Z {F} (s:state 64 F):=exists ev bal,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ eval s(Ybb(strlit "ev")64)=Some(ValWord bal) /\w2n bal<=200000000.
Import Classical.
Import Qac.
Lemma Yb5a {F} (s t:state 64 F):Yx t=Yx s ->memaddrs t=memaddrs s ->Yb5Z s ->Yb5Z t.
Proof.
intros Frame Domain(ev&bal&Ev&Read&Cap);unfold Yx in Frame;injection Frame as Mem Globals.
exists ev,bal;rewrite Globals;split;[exact Ev|split;[|exact Cap]].
unfold Ybb in Read|-*;cbn[eval]in Read|-*.
rewrite(YdJ s _ _ _ Ev)in Read;rewrite(YdJ t _ ev _ ltac:(rewrite Globals;exact Ev)).
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read|-*;rewrite Domain,Mem;exact Read.
Qed.
Theorem Yb5b {F} (s caller:state 64 F)n:mapped s ->Yb5W s n ->w2n n<=2^32 ->Yb5Z s ->caller_path Y7r Yv4 caller Yl1 s ->exists charge paid,charge_inputs charge/\evaluate(Yb4O,charge)=(None,paid) /\ evaluate(length_guard,paid)=(None,caller).
Proof.
intros M Len Fit Balance Path.
destruct(Yb5Y _ _ _(proj1 M)Len Path)as(charge&paid&Frame&Code&QR&R&Fee&Guard).
pose proof(path_mapped _ _ _ _ M R)as MC.
destruct(Yb5a s charge Frame(eq_trans(proj2 MC)(eq_sym(proj2 M)))Balance)as(ev&bal&Ev&G&Cap).
exists charge,paid;split;[|auto].
exists ev,bal,(n2w(w2n n/192)),(n2w(w2n n mod 192));repeat split;try assumption.
unfold pair_fee;rewrite w2n_n2w,N.mod_small;[apply Yb5E;exact Fit|].
pose proof(N.div_mod(w2n n)192 ltac:(discriminate));pose proof(w2n_lt n);lia.
Qed.
End Qn8.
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
Import QT QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qap Qa6.
Local Opaque evaluate.
Import Qa2P QSV QbZ QbR.
Import Qa2j.
Fixpoint selected_leaf idx p(plan:pre_plan p):option(mlstring*N):=match plan with|Last _=>None|Arm i name tail rest=>if word_cmp Equal idx i then Some(name,5)else option_map(fun '(f,n)=>(f,6+n)) (selected_leaf idx tail rest)end.
Fixpoint route_max leaf fallback p(plan:pre_plan p):option N:=match plan with|Last q=>fallback q|Arm i name tail rest=>YiK 5(Yyi N.max(leaf name) (YiK 1(route_max leaf fallback tail rest)))end.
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
Import Qaz QbZ Qap QT QN QQ Qbt.
Open Scope N_scope.
Import Qb4 Qbf QJ.
Lemma Yb5c {F} key sh f args tail a b(s:state 64 F) :mapped s -> (forall body ls rt,entry_call s f args body ls rt ->Ybr(set_locals ls(dec_clock s))body a) -> @Yb9 F YE tail b ->Ybr s(DecCall key sh f args tail) (YE(DecCall key sh f args tail)+(a+b)).
Proof.
intros M call cont r t k E good W.
rewrite YaS in W;cbn[work_layer]in W;unfold YgT in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as<-;lia].
destruct(lookup_code(code s)f vs)as[[body[ls ret]]|]eqn:Look;[|injection W as<-;lia].
destruct(clock s=?0)eqn:Clock;[injection W as<-;lia|].
assert(Entry:entry_call s f args body ls ret)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq;exact Clock]]).
rewrite ?fix_clock_evaluate in E.
lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaC YE callee_body entry)as[j J];rewrite J in W;pose proof(call body ls ret Entry)as paid;pose proof(paid res u j R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ tail ?entry] =>destruct(YaC YE tail entry)as[z H];rewrite H in W;destruct(evaluate(tail,entry))as[o final]eqn:T;injection E as<- _;pose proof(cont entry o final z mid T good H)end.
injection W as<-;lia.
Qed.
Import Qrv Qa6g Qa6i Qa69 Qbo Qa6h Qa2u QaM QbQ.
Definition Yb5d:=before_mark Y7r Yl1.
Definition YGS:=match Yv4 with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qa6f.
Definition YKa:=2360.
Definition Yb5e:=2590459777903.
Example prefix_price:Ydp(YaN YyS)Yb5d=Some YKa.
Proof. vm_compute;reflexivity. Qed.
Example post_price:Ydp(YaN YyS)YGS=Some Yb5e.
Proof. vm_compute;reflexivity. Qed.
Example checker_cut:normal_tail Y7r(strlit "ev")Yl1=Some Yv4.
Proof. reflexivity. Qed.
Definition wrapper_cost:=YKa+YE Yv4+Yb4f+Yb5e - 1.
Definition Yb5f {F} (s:state 64 F):=forall caller,caller_path Y7r Yv4 caller Yl1 s ->exists charge paid,charge_inputs charge/\evaluate(Yb4O,charge)=(None,paid) /\evaluate(length_guard,paid)=(None,caller).
Import Qa5U Qa2j.
Import Ast.
Local Opaque YOP wrapper_cost YK1 YaN Yi Yb4i.
Import Qa5o Qa5B QU Qa5n.
Import Qn8.
Import Qc2 Qao Qmk QZ MessageFields.
Import Classical.
Definition Yb5g {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ memaddrs s(ev+n2w 112)%w/\Yl s ev 112=panSem.Word msg/\ memaddrs s(msg+n2w 96)%w/\Yl s msg 96=panSem.Word n/\ memaddrs s(ev+n2w 64)%w/\Yl s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=200000000.
Lemma Yb5h {F} (s:state 64 F):mapped s ->Yb5g s ->Yb5f s.
Proof.
intros M(ev&msg&n&gas&Ev&DM&Msg&DN&Len&DG&Gas&Fit&Cap)caller.
apply(Yb5b s caller n M).
- exists msg;split;[exact(Ye4 _ _ _ _ Ev DM Msg)|].
set(st:=set_var(strlit "msg")(ValWord msg)s).
change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybg st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction].
- exact Fit.
- exists ev,gas;split;[exact Ev|split;[exact(Ye4 _ _ _ _ Ev DG Gas)|exact Cap]].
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
Import QN QT QU Qam QZ Qaj QQ Qa6f QaA QaM QfD Qa1 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YQF {F} (s:state 64 F)e addr v:eval s e=Some(ValWord addr) ->eval s(panLang.Load One e)=Some v ->memaddrs s addr.
Proof.
intros A V;cbn[eval]in V;rewrite A in V;cbn[ValWord mem_load mem_load_f is_wf_shape]in V.
destruct(classical_dec _)as[D|];[exact D|discriminate].
Qed.
Lemma Yb5i {F} (s t:state 64 F)ev q rem:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "qr")=Some(panSem.RStruct[ValWord q;ValWord rem]) ->evaluate(Yb4O,s)=(None,t) ->memaddrs s(ev+n2w 64)%w.
Proof.
intros C Ev QR Run;destruct(YbM(strlit "charge_gas") [Yb4N]s t None Run Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Call&_).
change(match eval s Yb4N with Some v=>Some[v]|None=>None end=Some vs)in Args.
rewrite(Yb4Q s q rem QR)in Args;injection Args as<-.
rewrite C,YaTE in Look;injection Look as<- <- <-.
destruct(returned_decl _ _ _ _ _ _ _ Call)as(v&u&Loaded&_).
lazymatch type of Loaded with eval ?entry _=Some _=>exact(YQF entry(YfH(strlit "ev")64)_ v(YdJ entry _ ev 64 Ev)Loaded)end.
Qed.
Import Qa6o Qn8 Qc2 Qac.
Lemma Yb5j {F} mark target(s caller:state 64 F)k sh e p:mark(Dec k sh e p)=false ->caller_path mark target caller(Dec k sh e p)s ->exists v,eval s e=Some v.
Proof. intros B P;inversion P;subst;try congruence;eauto. Qed.
Definition frame_values {F} (s:state 64 F):=exists ev msg n gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yl s ev 112=panSem.Word msg/\ Yl s msg 96=panSem.Word n/\Yl s ev 64=panSem.Word gas/\w2n n<=2^32/\w2n gas<=200000000.
Theorem Yb5k {F} (s:state 64 F):mapped s ->frame_values s ->Yb5f s.
Proof.
intros Map(ev&msg&n&gas&Ev&Msg&Len&Gas&Fit&Cap)caller Path.
pose proof Path as P;rewrite wrapper_reads in P.
destruct(Yb5j _ _ _ _ _ _ _ _ eq_refl P)as(v&Read).
assert(DM:memaddrs s(ev+n2w 112)%w)by exact(YQF s(YfH(strlit "ev")112)_ v(YdJ s _ ev _ Ev)Read).
pose proof(Ye4 s ev 112 msg Ev DM Msg)as M.
pose proof(YTB _ _ _ _ _ _ _ _ _ eq_refl M P)as NPath.
destruct(Yb5j _ _ _ _ _ _ _ _ eq_refl NPath)as(v' &ReadN).
set(st:=set_var(strlit "msg")(ValWord msg)s).
assert(DN:memaddrs s(msg+n2w 96)%w)by exact(YQF st(QU.increment(strlit "msg")(n2w 96))_ v' (Ybg st(strlit "msg")msg(n2w 96)eq_refl)ReadN).
assert(L:Yb5W s n).
{ exists msg;split;[exact M|];change(eval st(panLang.Load One(QU.increment(strlit "msg")(n2w 96)))=Some(ValWord n)).
cbn[eval];rewrite(Ybg st(strlit "msg")msg(n2w 96)eq_refl).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[change(Some(Val(memory s(msg+n2w 96)%w))=Some(ValWord n));unfold Yl in Len;rewrite Len;reflexivity|contradiction]. }
destruct(Yb5Y _ _ _(proj1 Map)L Path)as(charge&paid&Frame&C&QR&R&Fee&Guard).
unfold Yx in Frame;injection Frame as Mem Gl.
assert(EvC:FLOOKUP(globals charge)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact Ev).
pose proof(Yb5i charge paid ev _ _ C EvC QR Fee)as DG.
assert(MapC:=path_mapped _ _ _ _ Map R).
refine(Yb5h s Map _ caller Path);exists ev,msg,n,gas;repeat first[assumption|split].
rewrite(proj2 Map),<-(proj2 MapC);exact DG.
Qed.
End Qa6p.
Module Qtw.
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
Import Qtb QPa QBV QZ Qa6p.
Lemma Yb5l {F} (s:state 64 F)e w:eval s(panLang.Load One e)=Some(ValWord w) ->exists addr,eval s e=Some(ValWord addr) /\memaddrs s addr/\memory s addr=panSem.Word w.
Proof.
intro E;pose proof E as V;cbn[eval]in V;destruct(eval s e)as[[[addr]| |]|]eqn:A;try discriminate V.
exists addr;split;[reflexivity|split;[exact(YQF s e addr _ A E)|exact(YmE s e addr w A E)]].
Qed.
Lemma release_lookup a:FLOOKUP Yi(Yb34 a)=Some([(strlit "m",One)], (match a with ScratchMark=>Yh guestFn_scratch_release|FrameMark=>Yh guestFn_frame_mem_release end,One)).
Proof. destruct a;vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
End Qtw.
Module QAr.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import Qbw Qlk Qaz Qap QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yb5m key:prog 64:=Seq(Assign Global key(Var Local(strlit "m")))(panLang.Return(Const(n2w 0))).
Definition Y4A f(x:exp 64):=Call(Some(None,None))f[x].
Lemma Yb5n {F} key(s t:state 64 F)mark value:Ya s(strlit "m")mark ->evaluate(Yb5m key,s)=(Some(panSem.Return value),t) ->globals t=globals s|+ (key,ValWord mark) /\ memory t=memory s.
Proof.
intros arg E;unfold Yb5m in E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(Assign _ _ _))in E;cbn[evaluate_body eval]in E;rewrite arg in E.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;[injection E as _<-;split;reflexivity|discriminate E].
Qed.
Theorem Yb5o {F} f key x(s t:state 64 F):FLOOKUP Yi f=Some([(strlit "m",One)],(Yb5m key,One)) ->code s=Yi ->evaluate(Y4A f x,s)=(None,t) ->exists mark,eval s x=Some(ValWord mark) /\globals t=globals s|+ (key,ValWord mark) /\ memory t=memory s/\locals t=locals s.
Proof.
intros Decl C E;destruct(YaC YE(Y4A f x)s)as[j J].
destruct(YBE _ _ _ _ _ E J)as(vs&b&ls&sh&rv&z&n&Args&L&Body&_& -> &_).
rewrite C in L;destruct(Yeb _ _ _ _ _ _ _ _ Decl L)as(m& -> &Arg& ->).
cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:V;[injection Args as ->|discriminate Args].
destruct(Yb5n _(set_locals ls(dec_clock s))z m rv Arg Body)as[G M];exists m;repeat split;auto.
Qed.
Definition Yb5p f key:=FLOOKUP Yi f=Some([(strlit "m",One)],(Yb5m key,One)).
Example scratch_release_decl:Yb5p(strlit "scratch_release")(strlit "scratch_ptr").
Proof. vm_compute;reflexivity. Qed.
Example frame_release_decl:Yb5p(strlit "frame_mem_release")(strlit "frame_mem_ptr").
Proof. vm_compute;reflexivity. Qed.
End QAr.
Module QPO.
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
Import QT QN QU Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QG5.
Import Parameters.
Inductive mark_source:=local_mark(key:mlstring)|Yb36(key:mlstring)(offset:N).
Definition Yb5q a:exp 64:=match a with local_mark k=>Var Local k|Yb36 k off=>panLang.Load One(increment k(n2w off))end.
Definition saved_mark {F} (s:state 64 F)a(w:word 64):=match a with|local_mark k=>Ya s k w|Yb36 k off=>exists base,Ya s k base/\memory s(base+n2w off)%w=panSem.Word w end.
End QPO.
Module Qoz.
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
Import Qtb QPa QAr QPO.
Inductive release_pair:=system_pair|Yb5r|continuation_pair|child_pair.
Definition Yb5s pair:=match pair with|system_pair=>Var Local(strlit "system_mark")|Yb5r=>Var Local(strlit "tx_frame_mark") |continuation_pair=>Var Local(strlit "child_mark") |child_pair=>panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w 208)])end:exp 64.
Definition Yb5t pair:=match pair with|system_pair|Yb5r=>panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 88)]) |continuation_pair=>Var Local(strlit "child_mem_mark") |child_pair=>panLang.Load One(Op Add[Var Local(strlit "child");panLang.Const(n2w 224)])end:exp 64.
Definition Yb5u(x y:exp 64):=match x,y with|Var Local a,Var Local b=>bool_decide(a=b) |panLang.Load One(Op Add[Var Local a;panLang.Const i]),panLang.Load One(Op Add[Var Local b;panLang.Const j])=>bool_decide(a=b) &&bool_decide(i=j) |_,_=>false end.
Lemma Yb5v x y:Yb5u x y=true ->x=y.
Proof.
unfold Yb5u;repeat match goal with|- context[match ?z with _=>_ end]=>destruct z;try discriminate end;intros Q;first[apply bool_decide_spec in Q;congruence|apply andb_true_iff in Q as[A B];apply bool_decide_spec in A,B;congruence].
Qed.
Definition Yb5w:=[system_pair;Yb5r;continuation_pair;child_pair].
Definition Yb5x(p:prog 64):=match p with|panLang.Call(Some(None,None))f[x]=>if bool_decide(f=strlit "scratch_release")then List.find(fun pair=>Yb5u x(Yb5s pair))Yb5w else None|_=>None end.
Lemma Yb5y p pair:Yb5x p=Some pair ->p=Y4A(strlit "scratch_release")(Yb5s pair).
Proof.
destruct p;cbn[Yb5x];try discriminate;destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
destruct l as[|e[|more tail]];try discriminate;destruct(bool_decide(m=strlit "scratch_release"))eqn:F;[|discriminate];apply bool_decide_spec in F;subst m.
intro Found;apply List.find_some in Found as[_ Same];apply Yb5v in Same;subst;reflexivity.
Qed.
Definition Yb5z prior f(args:list(exp 64)):=if bool_decide(f=strlit "frame_mem_release")then match prior,args with Some pairing,[x]=>Yb5u x(Yb5t pairing)|_,_=>false end else true.
Fixpoint check_release_pair prior(p:prog 64):bool:=match p with|Seq a b=>check_release_pair prior a&&check_release_pair(Yb5x a)b|While _ b|Dec _ _ _ b=>check_release_pair None b|If _ l r=>check_release_pair None l&&check_release_pair None r|DecCall _ _ f _ b=>negb(bool_decide(f=strlit "frame_mem_release")) &&check_release_pair None b|panLang.Call(Some(_,Some(_,(_,h))))f args=>Yb5z prior f args&&check_release_pair None h|panLang.Call _ f args=>Yb5z prior f args|_=>true end.
End Qoz.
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
Import QPa QG QPO Qoz Qtb.
Local Opaque guestAst.
Local Opaque Yi evaluate.
Section Pairs.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
End Pairs.
End Qa6q.
Module QlA.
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
Import QPa Qtw QPO Qoz Qtb Qa6q QZ.
Lemma Yb60 {F} tag(s t:state 64 F):locals t=locals s ->memory t=memory s ->memaddrs t=memaddrs s ->structs t=structs s ->eval t(Yb5t tag)=eval s(Yb5t tag).
Proof. intros L M D S;destruct tag;cbn[Yb5t eval lookup_kvar OPT_MMAP];rewrite L,?M,?D,?S;reflexivity. Qed.
Definition pair_words {F} tag(s:state 64 F)scratch frame:Prop:=match tag with|system_pair=>Ya s(strlit "system_mark")scratch/\exists p,Ya s(strlit "out")p/\Yl s p 88=panSem.Word frame|Yb5r=>Ya s(strlit "tx_frame_mark")scratch/\exists p,Ya s(strlit "out")p/\Yl s p 88=panSem.Word frame|continuation_pair=>Ya s(strlit "child_mark")scratch/\Ya s(strlit "child_mem_mark")frame|child_pair=>exists p,Ya s(strlit "child")p/\Yl s p 208=panSem.Word scratch/\Yl s p 224=panSem.Word frame end.
Lemma YJV {F} (s:state 64 F)k off w:eval s(panLang.Load One(Op Add[Var Local k;panLang.Const(n2w off)]))=Some(ValWord w) ->exists p,Ya s k p/\Yl s p off=panSem.Word w.
Proof.
intro E;destruct(Yb5l _ _ _ E)as(addr&A&_&Cell).
destruct(QeR.YBt s _ _ _ A)as(p&delta&P&D&Sum).
change(Some(ValWord(n2w off))=Some(ValWord delta))in D;injection D as<-;injection Sum as ->.
exists p;exact(conj P Cell).
Qed.
Lemma Yb61 {F} tag(s:state 64 F)scratch frame:eval s(Yb5s tag)=Some(ValWord scratch) ->eval s(Yb5t tag)=Some(ValWord frame) ->pair_words tag s scratch frame.
Proof.
destruct tag;intros S Fm.
- split;[exact S|exact(YJV s _ _ _ Fm)].
- split;[exact S|exact(YJV s _ _ _ Fm)].
- exact(conj S Fm).
- destruct(YJV s _ _ _ S)as(p&P&S0);destruct(YJV s _ _ _ Fm)as(q&Q&F0).
unfold Ya in P,Q;rewrite P in Q;injection Q as<-;exists p;auto.
Qed.
Local Opaque Yi guestAst evaluate.
End QlA.
Module Q8v.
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
Import Qsy QPa QG QAr QPO Qoz Qtb QlA QbL QZ.
Definition Yb62:=strlit "child_mark".
Definition Yb63:=strlit "child_mem_mark".
Definition Yb64 i:=panLang.Load One(Op Add[Var Local(strlit "rec");panLang.Const(n2w i)]):exp 64.
Inductive phase:=unseen|first_read|pair_read.
Definition read_step(key:mlstring)sh e name offset:=match sh with One=>bool_decide(key=name) &&Yb5u e(Yb64 offset)|_=>false end.
Definition Yb65 k:=bool_decide(k<>Yb62/\ k<>Yb63).
Definition Yb66 phase k sh e:=if read_step k sh e Yb62 48 then first_read else match phase with|first_read=>if read_step k sh e Yb63 56 then pair_read else unseen|pair_read=>if Yb65 k then pair_read else unseen|unseen=>unseen end.
Definition Yb67 phase p:=match phase with pair_read=>if YgZ Yb62 p&&YgZ Yb63 p then pair_read else unseen|_=>unseen end.
Definition legal phase f(args:list(exp 64)):=match args with[Var Local k]=>if bool_decide(f=strlit "scratch_release" /\k=Yb62)then match phase with pair_read=>true|_=>false end else true|_=>true end.
Fixpoint checked phase(p:prog 64):=match p with|Dec k sh e q=>checked(Yb66 phase k sh e)q|If _ a b=>checked unseen a&&checked unseen b|Seq a b=>checked phase a&&checked(Yb67 phase a)b|While _ q=>checked unseen q|DecCall _ _ f args q=>legal phase f args&&checked unseen q|panLang.Call(Some(_,Some(_,(_,q))))f args=>legal phase f args&&checked unseen q|panLang.Call _ f args=>legal phase f args|_=>true end.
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
Definition observed phase(s:state 64 F):=match phase with|unseen=>True|first_read=>exists rec w,Ya s(strlit "rec")rec/\Ya s Yb62 w/\Yl s rec 48=panSem.Word w|pair_read=>exists rec w v capture sh q,reached root start(Dec Yb63 sh(Yb64 56)q)capture/\ Ya capture(strlit "rec")rec/\Yl capture rec 48=panSem.Word w/\Yl capture rec 56=panSem.Word v/\clock s<=clock capture/\ Ya s Yb62 w/\Ya s Yb63 v end.
Lemma Yb68(s u:state 64 F):clock u<=clock s ->FLOOKUP(locals u)Yb62=FLOOKUP(locals s)Yb62 ->FLOOKUP(locals u)Yb63=FLOOKUP(locals s)Yb63 ->observed pair_read s ->observed pair_read u.
Proof. intros Time A B(r&w&v&c&sh&q&R&K&X&Y&Earlier&W&V);exists r,w,v,c,sh,q;unfold Ya in*;rewrite A,B;repeat split;try assumption;lia. Qed.
Lemma Yb69 k sh e name off:read_step k sh e name off=true ->k=name/\sh=One/\e=Yb64 off.
Proof. destruct sh;try discriminate;intros H;apply andb_true_iff in H as(K&E);apply bool_decide_spec in K;apply Yb5v in E;auto. Qed.
Lemma Yb6A mode k sh e q(s:state 64 F)v:reached root start(Dec k sh e q)s ->eval s e=Some v ->sh=shape_of v ->observed mode s ->observed(Yb66 mode k sh e)(set_var k v s).
Proof.
intros R V Sh Old;unfold Yb66;destruct(read_step k sh e Yb62 48)eqn:A.
- destruct(Yb69 _ _ _ _ _ A)as(-> & -> & ->);destruct(YfD v(eq_sym Sh))as(w& ->).
destruct(YJV _ _ _ _ V)as(rec&K&Cell);exists rec,w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
- destruct mode;[exact I| |].
+destruct(read_step k sh e Yb63 56)eqn:B;[|exact I];destruct(Yb69 _ _ _ _ _ B)as(-> & -> & ->).
destruct(YfD v(eq_sym Sh))as(w& ->);destruct(YJV _ _ _ _ V)as(rec&K&Cell).
destruct Old as(r&sm&K2&M&S);unfold Ya in K2;rewrite K in K2;injection K2 as<-.
exists rec,sm,w,s,One,q;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;reflexivity.
+destruct(Yb65 k)eqn:N;[unfold Yb65 in N;apply bool_decide_spec in N|exact I].
apply(Yb68 s _);try exact Old;try apply N.le_refl;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);intuition congruence.
Qed.
Theorem reached_phase p s:code start=Yi ->reached root start p s ->exists phase,checked phase p=true/\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(mode&Q&Seen);pose proof(YJ _ _ C _ _ Site)as Code;destruct H;cbn[checked]in Q.
+exists(Yb66 mode x sh e);split;[exact Q|eapply Yb6A;eassumption].
+exists mode;apply andb_true_iff in Q;tauto.
+exists(Yb67 mode p);apply andb_true_iff in Q;split;[tauto|].
destruct mode;try exact I;unfold Yb67;destruct(_&&_)%bool eqn:Keep;[apply andb_true_iff in Keep as(K&Fm)|exact I].
apply(Yb68 s u);[exact(evaluate_clock _ _ _ _ H)|exact(Ymy _ _ K _ _ _ H I)|exact(Ymy _ _ Fm _ _ _ H I)|exact Seen].
+exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+exists unseen;exact(conj(check_callee s _ _ _ _ _ Code H)I).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
Qed.
End Observed.
Theorem Yb6B {F} (start s:state 64 F)scratch frame:code start=Yi ->reached QG.entry_call start(Y4A(strlit "scratch_release")(Yb5s continuation_pair))s ->pair_words continuation_pair s scratch frame ->exists rec capture sh q,reached QG.entry_call start(Dec Yb63 sh(Yb64 56)q)capture/\ clock s<=clock capture/\Ya capture(strlit "rec")rec/\Yl capture rec 48=panSem.Word scratch/\Yl capture rec 56=panSem.Word frame.
Proof.
intros C Site(M&Fm);destruct(reached_phase start _ s C Site)as(phase&Q&Ob);destruct phase;try discriminate Q.
destruct Ob as(rec&a&b&u&sh&q&At&K&X&Y&Time&Ma&Fb);unfold Ya in M,Fm,Ma,Fb.
change(FLOOKUP(locals s)Yb62=Some(ValWord scratch))in M;change(FLOOKUP(locals s)Yb63=Some(ValWord frame))in Fm.
rewrite M in Ma;injection Ma as<-;rewrite Fm in Fb;injection Fb as<-;exists rec,u,sh,q;auto 7.
Qed.
End Q8v.
Module Qcu.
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
Import QPa QG QAr QPO Qoz Qtb QlA QZ Q8v QbL Qak.
Definition finish_body:=Yh guestFn_finish_child.
Inductive phase:=unseen|finish_entry|record_bound.
Definition Yb6C f:=if bool_decide(f=strlit "finish_child")then finish_entry else unseen.
Definition Yb6D k sh(e:exp 64):=match sh,e with One,Var Global g=>bool_decide(k=strlit "rec" /\g=strlit "cur_cont")|_,_=>false end.
Definition advance phase k sh e:=match phase with|finish_entry=>if Yb6D k sh e then record_bound else unseen|record_bound=>if bool_decide(k<>strlit "rec")then record_bound else unseen|unseen=>unseen end.
Definition inspected k(_:shape)e:=read_step k One e Yb63 56.
Fixpoint checked_at phase(p:prog 64):=match p with|Dec k sh e q=>(if inspected k sh e then match phase with record_bound=>true|_=>false end else true) &&checked_at(advance phase k sh e)q|Seq a b|If _ a b=>checked_at unseen a&&checked_at unseen b|While _ q|DecCall _ _ _ _ q|panLang.Call(Some(_,Some(_,(_,q))))_ _=>checked_at unseen q|_=>true end.
Definition Yb6E(d:funname*(list(varname*shape)*(prog 64*shape))):=checked_at(Yb6C(fst d))(fst(snd(snd d))).
Example finish_only_source:forallb Yb6E(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example finish_decl:FLOOKUP Yi(strlit "finish_child")=Some([],(finish_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi evaluate finish_body.
Lemma Yb6F rows f ps b rt:FLOOKUP(FUPDATE_LIST FEMPTY rows)f=Some(ps,(b,rt)) ->forallb Yb6E rows=true ->checked_at(Yb6C f)b=true.
Proof.
intros D Check;rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;exact((proj1(forallb_forall _ _))Check _ Found).
Qed.
Local Transparent Yi.
Lemma Yb6G {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->checked_at(Yb6C f)b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yb6F(functions guestAst)f ps q rt D finish_only_source).
Qed.
Local Opaque Yi.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition observed phase(s:state 64 F):=match phase with|unseen=>True|finish_entry=>reached root start finish_body s|record_bound=>exists entry rec,reached root start finish_body entry/\memory s=memory entry/\clock s=clock entry/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\Ya s(strlit "rec")rec end.
Lemma Yb6H(s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->reached root start b(set_locals ls(dec_clock s)) ->observed(Yb6C f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs&_&L&_)Site;unfold Yb6C;destruct(bool_decide _)eqn:Is;[apply bool_decide_spec in Is;subst f|exact I].
pose proof(Yak _ _ _ _ _ _ _ _ _ C finish_decl L)as ->;exact Site.
Qed.
Lemma Yb6I k sh e:Yb6D k sh e=true ->k=strlit "rec" /\sh=One/\e=Var Global(strlit "cur_cont").
Proof. unfold Yb6D;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x;try discriminate end;intro H;apply bool_decide_spec in H;intuition congruence. Qed.
Lemma Yb6J phase k sh e(s:state 64 F)v:eval s e=Some v ->sh=shape_of v ->observed phase s ->observed(advance phase k sh e)(set_var k v s).
Proof.
intros V Sh Old;destruct phase;[exact I| |].
- cbn[advance];destruct(Yb6D k sh e)eqn:R;[|exact I];destruct(Yb6I _ _ _ R)as(-> & -> & ->);destruct(YfD v(eq_sym Sh))as(w& ->).
exists s,w;split;[exact Old|split;[reflexivity|split;[reflexivity|split;[exact V|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- cbn[advance];destruct(bool_decide _)eqn:K;[apply bool_decide_spec in K|exact I];destruct Old as(entry&rec&At&Mem&Time&Cur&W).
exists entry,rec;split;[exact At|split;[exact Mem|split;[exact Time|split;[exact Cur|]]]];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact W.
Qed.
Theorem reached_phase p s:code start=Yi ->reached root start p s ->exists phase,checked_at phase p=true/\observed phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(mode&Q&Obs);pose proof(YJ _ _ C _ _ Site)as Code;pose proof(reached_child _ _ _ _ _ _ Site H)as At;destruct H;cbn[checked_at]in Q.
+exists(advance mode x sh e);apply andb_true_iff in Q;split;[tauto|eapply Yb6J;eassumption].
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Q;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Q;destruct(negb _);split;try tauto;exact I.
+exists(Yb6C f);exact(conj(Yb6G _ _ _ _ _ _ Code H)(Yb6H _ _ _ _ _ _ Code H At)).
+exists(Yb6C f);exact(conj(Yb6G _ _ _ _ _ _ Code H)(Yb6H _ _ _ _ _ _ Code H At)).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
+exists unseen;exact(conj Q I).
Qed.
End Reach.
Theorem Yb6K {F} (start capture:state 64 F)rec sh q:code start=Yi ->reached QG.entry_call start(Dec Yb63 sh(Yb64 56)q)capture ->Ya capture(strlit "rec")rec ->exists entry,reached QG.entry_call start finish_body entry/\ clock capture=clock entry/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\memory capture=memory entry.
Proof.
intros C At K;destruct(reached_phase start _ _ C At)as(mode&Q&Obs);cbn[checked_at]in Q;apply andb_true_iff in Q as(OK&_).
destruct mode;try discriminate OK;destruct Obs as(entry&r&R&Mem&Time&Cur&W).
unfold Ya in W,K;rewrite K in W;injection W as<-;exists entry;auto.
Qed.
Theorem Yb6L {F} (start s:state 64 F)scratch frame:code start=Yi ->reached QG.entry_call start(Y4A(strlit "scratch_release")(Yb5s continuation_pair))s ->pair_words continuation_pair s scratch frame ->exists entry rec,reached QG.entry_call start finish_body entry/\clock s<=clock entry/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) /\ Yl entry rec 48=panSem.Word scratch/\Yl entry rec 56=panSem.Word frame.
Proof.
intros C Site Values;destruct(Yb6B _ _ _ _ C Site Values)as(rec&cap&sh&q&At&Before&K&X&Y).
destruct(Yb6K _ _ _ _ _ C At K)as(entry&R&Time&Cur&Mem).
exists entry,rec;split;[exact R|split;[lia|split;[exact Cur|unfold Yl in*;rewrite<-Mem;auto]]].
Qed.
End Qcu.
Module QdI.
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
Import QPa QPO Qoz Qtb Q8v QbL Qcu Qav.
Definition finish_header(p:prog 64):=match p with Dec k sh e _=>Yb6D k sh e|_=>false end.
Definition Yb6M f:=negb(bool_decide(f=strlit "finish_child")).
Definition outside_driver:=excludes_site finish_header Yb6M.
Definition Yb6N:=Yh guestFn_run_frames.
Local Opaque guestAst.
End QdI.
Module Qc9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QcC Qcd QaH.
Open Scope N_scope.
Definition Yb6O(p:prog 64):=match p with|Dec k _ _(Seq(While _(Dec d _ _ _))_)=>bool_decide(k=strlit "go") &&bool_decide(d=strlit "done") |_=>false end.
Definition Yb6P(f:funname):=bool_decide(f=strlit "run_frames").
Definition Yb6Q(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>Yb6P f|_=>false end.
Definition Yb6R(f:funname)(p:prog 64):=match p with Call(Some(None,None))name[]=>bool_decide(name=f)|_=>false end.
Definition Yb6S(p:prog 64):=match p with panLang.Return(Var Local k)=>bool_decide(k=strlit "child")|_=>false end.
Definition Yb6T(p:prog 64):=match p with Seq a b=>Yb6R(strlit "run_frames")a&&Yb6S b|_=>false end.
Definition Yb6U(p:prog 64):=match p with Seq a b=>Yb6R(strlit "frame_start")a&&Yb6T b|_=>false end.
Definition Ymt {A:Type}(_:A):=false.
Definition YAU mark parent call:=forallb(Yrn mark call)(functions guestAst)=true/\ forallb(YaF(Yip mark parent)(fun _=>true))(functions guestAst)=true.
Example driver_origins_checked:YAU Yb6O Ymt Yb6P/\ YAU Yb6Q Yb6T Ymt/\ YAU Yb6T Yb6U Ymt.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yb6V f p:Yb6R f p=true ->p=Call(Some(None,None))f[].
Proof.
unfold Yb6R;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma Yb6W p:Yb6S p=true ->p=panLang.Return(Var Local(strlit "child")).
Proof.
unfold Yb6S;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;apply bool_decide_spec in B;subst;reflexivity.
Qed.
Lemma Yb6X p:Yb6T p=true ->p=YpL.
Proof. destruct p;try discriminate;cbn[Yb6T];rewrite andb_true_iff;intros(A&B);rewrite(Yb6V _ _ A),(Yb6W _ B);reflexivity. Qed.
Lemma Yb6Y p:Yb6U p=true ->p=Yce.
Proof. destruct p;try discriminate;cbn[Yb6U];rewrite andb_true_iff;intros(A&B);rewrite(Yb6V _ _ A),(Yb6X _ B);reflexivity. Qed.
Local Opaque guestAst Yi evaluate.
End Qc9.
Module QuL.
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
Import Qd5 QZ QN QT QU.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal Qf3.
Import Qhy QbN Qbm QQ QbK QL2 QCj QAb QdC Qf6 Qaj Qab QbJ Qxn.
Local Opaque evaluate Yi.
Definition root_credit {F}(s:state 64 F)ev rec bound:=YaH s ev rec[] /\spendable s ev<=bound.
Lemma Yz2 {F}(s t:state 64 F)ev rec bound:Yx t=Yx s ->root_credit s ev rec bound ->root_credit t ev rec bound.
Proof.
intros Eq(Ch&Gas);split;[exact(proj1(Ytd _ _ _ _ _ Eq Ch))|].
pose proof(f_equal fst Eq)as Mem;change(memory t=memory s)in Mem;unfold spendable,Ybn,Yl in*;rewrite Mem;exact Gas.
Qed.
Lemma Yb6Z {F}(s t:state 64 F)ev rec err rv bound:mapped s ->empty_word s ->root_credit s ev rec bound ->YjY ev rec[] ->Ya s(strlit "err")err ->evaluate(Yns,s)=(Some(panSem.Return rv),t) ->root_credit t ev rec bound.
Proof.
intros M Em(Ch&Gas)Place Err E.
destruct(Yaz8 s t ev rec[]err rv M Em Ch Place Err E)as(Ct&Paid).
split;[exact Ct|];change(spendable t ev+1+Ygv t ev rec+0+Ygv s ev rec<=spendable s ev+1+Ygv s ev rec+0)in Paid;lia.
Qed.
Lemma Yb6a {F}(s t:state 64 F)ev rec rv bound:root_credit s ev rec bound ->YjY ev rec[] ->evaluate(Y6O,s)=(Some(panSem.Return rv),t) ->root_credit t ev rec bound.
Proof.
intros(Ch&Gas)Place Run;split;[exact(proj1(YazI _ _ _ _ _ _ Ch Place Run))|].
destruct(YLn _ _ _ _(proj1(proj2 Ch))Run)as(_& [Mem|(_&Keep)]).
- unfold spendable,Ybn,Yl;rewrite Mem;exact Gas.
- pose proof(proj1(Yaz6 _ _ _ Place))as Room;pose proof(proj1(proj2 Place))as Gap.
unfold spendable,Ybn,Yl;rewrite !Keep;[exact Gas| |];intros Eq;apply(f_equal w2n)in Eq;rewrite !YwQ in Eq by lia;lia.
Qed.
Definition Yb6b(r:option(panSem.result 64)):=match r with Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Theorem Yb6c {F}(s t:state 64 F)ev rec ret bound:mapped s ->empty_word s ->YjY ev rec[] -> (forall entry z r,Yj entry=Yj s ->Yb6b r ->evaluate(prologue,entry)=(r,z) ->root_credit z ev rec bound) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->root_credit t ev rec bound.
Proof.
intros M Em Geo Pro Run;destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
apply(Yz2 last t _ _ _ End), (Yb6a before last _ _ ret _);try assumption.
destruct Path as[(value&Body&Eq)|(exn&handler&Body&Err&Eq&Hcode&Catch)].
- exact(Yz2 z before _ _ _ Eq(Pro en z(Some(panSem.Return value))Entry Logic.I Body)).
- pose proof(Pro en z(Some(Exception(strlit "EvmErr")exn))Entry eq_refl Body)as Credit.
destruct(Yie handler before exn Hcode Err Catch)as(err&ls&u&rv&_&Local&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand;assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(split;[exact C|change(memaddrs(Yj en)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Entry;exact(proj2 M)]).
assert(Mz:mapped z)by exact(YI _ _ _ _ Body Men).
assert(Mst:mapped st)by(split;[exact Hcode|change(memaddrs(Yj st)=InitE.InitE.SourceSemantics.ordinaryDomain);rewrite Hst;exact(proj2 Mz)]).
assert(Een:empty_word en)by(change(empty_word(Yj en));rewrite Entry;exact Em).
assert(Ez:empty_word z)by exact(YtR _ _ _ _(strlit "evm_empty")Een Body).
assert(Est:empty_word st)by(change(empty_word(Yj st));rewrite Hst;exact Ez).
apply(Yz2 u before _ _ _(f_equal(@Yx F)Res)).
exact(Yb6Z st u ev rec err rv bound Mst Est(Yz2 z st _ _ _(f_equal(@Yx F)Hst)Credit)Geo Local Hand).
Qed.
End QuL.
Module QkZ.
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
Import Qtb QPa Qag.
Definition YZK:=strlit "frame_mem_ptr".
Definition Yb6d:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"charge_with_memory";"copy_from_buffer";"execute_block";"extend_memory";"finish_child";"frame_mem_alloc";"frame_mem_release";"frame_new";"frame_open";"generic_call";"generic_create";"main";"mem_init";"op_call";"op_callcode";"op_calldatacopy";"op_codecopy";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_keccak";"op_log";"op_mcopy";"op_mload";"op_mstore";"op_mstore8";"op_return";"op_returndatacopy";"op_revert";"op_staticcall";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"start_child";"verify_stateless_new_payload"].
Definition Yb6e f:=negb(existsb(fun k=>bool_decide(f=k))Yb6d).
Example closed_frame_ptr:forallb(entry_ok YZK Yb6e)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yb6f {F} p(s t:state 64 F)r:code s=Yi ->keeps_key YZK Yb6e p=true ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)YZK=FLOOKUP(globals s)YZK.
Proof. intros C Q E;exact(Yap _ _ closed_frame_ptr(p,s)C Q r t E). Qed.
End QkZ.
Module Qck.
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
Import Qtb QPa Qag QsL.
Definition Yb6g:=map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"finish_child";"frame_open";"generic_call";"generic_create";"main";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_staticcall";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"start_child";"verify_stateless_new_payload"].
Definition Ynj f:=negb(existsb(fun k=>bool_decide(f=k))Yb6g).
Example active_writer_table:forallb(entry_ok(strlit "ev")Ynj)(functions guestAst)=true/\forallb(entry_ok(strlit "cur_cont")Ynj)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example finish_dispatch_check:keeps_key(strlit "ev")Ynj Yeo=true/\keeps_key(strlit "cur_cont")Ynj Yeo=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yb6h {F} (s t:state 64 F)r:code s=Yi ->evaluate(Yeo,s)=(r,t) ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(Yap _ _(proj1 active_writer_table)(Yeo,s)C(proj1 finish_dispatch_check)r t E)|exact(Yap _ _(proj2 active_writer_table)(Yeo,s)C(proj2 finish_dispatch_check)r t E)].
Qed.
End Qck.
Module QxG.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qhh.
Import list.
Import QaM QJ.
Definition Yb6i:=List.map(fun k=>(strlit k,One))["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Example Yb6j:FLOOKUP Yi(strlit "start_child")=Some(Yb6i,(Yh guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yb6k {F} (s:state 64 F)vals pc ls rt:code s=Yi ->lookup_code(code s)(strlit "start_child")vals=Some(pc,(ls,rt)) ->YiW(set_locals ls(dec_clock s))YfT.
Proof.
intros C L;unfold lookup_code in L;rewrite C,Yb6j in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
cbv[Yb6i List.map]in Shapes.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
repeat match goal with H:snd(_,One)=shape_of ?v|- _=>destruct(YfD v(eq_sym H))as(? & ->);clear H end.
intros key Inside;cbn[YfT List.map List.In]in Inside;repeat destruct Inside as[<-|Inside];try contradiction;eexists;reflexivity.
Qed.
End QxG.
Module QBF.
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
Import QPa QG QPO Qoz Qtb QbL Qao.
Definition sk:=strlit "child_mark".
Definition fk:=strlit "child_mem_mark".
Inductive phase:=unseen|scratch_read|both_read.
Definition is_mark(k:mlstring)sh(f:mlstring) (args:list(exp 64))key name:=match sh,args with One,[]=>bool_decide(k=key/\ f=name)|_,_=>false end.
Definition Yb6l phase k sh f args:=if is_mark k sh f args sk(strlit "scratch_mark")then scratch_read else match phase with|scratch_read=>if is_mark k sh f args fk(strlit "frame_mem_mark")then both_read else unseen|both_read=>if bool_decide(k<>sk/\k<>fk)then both_read else unseen|unseen=>unseen end.
Definition admissible phase f(args:list(exp 64)):=if bool_decide(f=strlit "start_child")then match phase,args with|both_read,[a;b;Var Local x;Var Local y;c;d;e;z]=>bool_decide(x=sk/\y=fk)|_,_=>false end else true.
Fixpoint checked phase(p:prog 64):=match p with|Dec _ _ _ q|While _ q=>checked unseen q|If _ a b=>checked unseen a&&checked unseen b|Seq a b=>checked phase a&&checked unseen b|DecCall k sh f args q=>admissible phase f args&&checked(Yb6l phase k sh f args)q|panLang.Call(Some(_,Some(_,(_,q))))f args=>admissible phase f args&&checked unseen q|panLang.Call _ f args=>admissible phase f args|_=>true end.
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
Definition Yb6m name key:=FLOOKUP Yi name=Some([],(panLang.Return(Var Global key),One)) .
Example scratch_decl:Yb6m(strlit "scratch_mark")(strlit "scratch_ptr").
Proof. vm_compute;reflexivity. Qed.
Example frame_decl:Yb6m(strlit "frame_mem_mark")(strlit "frame_mem_ptr").
Proof. vm_compute;reflexivity. Qed.
Lemma Yb6n {F} (s t:state 64 F)name key pc ls sh ret:code s=Yi ->Yb6m name key ->QJ.entry_call s name[]pc ls sh ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->globals t=globals s/\FLOOKUP(globals s)key=Some ret.
Proof.
intros C D(vs&A&L&_)B;injection A as<-;unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in B.
destruct(FLOOKUP(globals s)key)eqn:Ptr;[|discriminate];destruct(_<=?_)in B;[injection B as -> <-;auto|discriminate].
Qed.
Lemma Yb6o k sh f args key name:is_mark k sh f args key name=true ->k=key/\sh=One/\f=name/\ args=[].
Proof. destruct sh,args;try discriminate;cbn[is_mark];intro H;apply bool_decide_spec in H;intuition. Qed.
Section Reach.
Context {F:Type} (start:state 64 F).
Let root:=QG.entry_call.
Definition Yb6p(s:state 64 F):=exists tail,reached root start(DecCall sk One(strlit "scratch_mark")[]tail)s.
Lemma Yb6q(s t:state 64 F)f args b ls rt r:QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->clock t<clock s.
Proof. intros(_&_&_&T)E;pose proof(evaluate_clock _ _ _ _ E)as L;change(clock t<=clock s-1)in L;lia. Qed.
Definition observed phase(s:state 64 F):=match phase with|unseen=>True|scratch_read=>exists old w,Yb6p old/\clock s<clock old/\globals s=globals old/\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord w) /\Ya s sk w|both_read=>exists old w v,Yb6p old/\clock s<clock old/\FLOOKUP(globals old)(strlit "scratch_ptr")=Some(ValWord w) /\FLOOKUP(globals old)(strlit "frame_mem_ptr")=Some(ValWord v) /\Ya s sk w/\Ya s fk v end.
Lemma Yb6r mode k sh f args q(s mid:state 64 F)body ls rt val:code s=Yi ->reached root start(DecCall k sh f args q)s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->shape_of val=sh ->observed mode s ->observed(Yb6l mode k sh f args)(set_var k val(set_locals(locals s)mid)).
Proof.
intros C Site Call B Shape Old;pose proof(Yb6q _ _ _ _ _ _ _ _ Call B)as Time;unfold Yb6l;destruct(is_mark k sh f args sk(strlit "scratch_mark"))eqn:A.
- destruct(Yb6o _ _ _ _ _ _ A)as(-> & -> & -> & ->);destruct(YfD val Shape)as(w& ->).
destruct(Yb6n _ _ _ _ _ _ _ _ C scratch_decl Call B)as(G&V).
exists s,w;split;[exists q;exact Site|split;[exact Time|split;[exact G|split;[exact V|]]]]. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct mode;[exact I| |].
+destruct(is_mark k sh f args fk(strlit "frame_mem_mark"))eqn:A2;[|exact I].
destruct(Yb6o _ _ _ _ _ _ A2)as(-> & -> & -> & ->);destruct(YfD val Shape)as(v& ->).
destruct(Yb6n _ _ _ _ _ _ _ _ C frame_decl Call B)as(_&V).
destruct Old as(prev&w&P&Earlier&G&S&W);rewrite G in V;exists prev,w,v;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact P|split;[exact(N.lt_trans _ _ _ Time Earlier)|auto 7]].
+destruct(bool_decide _)eqn:K;[apply bool_decide_spec in K|exact I].
destruct Old as(prev&w&v&R&Earlier&S&V&W&Vm);exists prev,w,v;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try solve[exfalso;intuition congruence];split;[exact R|split;[exact(N.lt_trans _ _ _ Time Earlier)|auto 7]].
Qed.
Theorem Yb6s p s:code start=Yi ->reached root start p s ->exists phase,checked phase p=true/\observed phase s.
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
+exists(Yb6l mode key sh f args);apply andb_true_iff in Q;split;[tauto|eapply Yb6r;eassumption].
Qed.
End Reach.
End QBF.
Module QGG.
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
Import QPa QPO Qoz Qtb QbL Qao QxG QBF.
Import list.
Lemma Yb6t phase args:admissible phase(strlit "start_child")args=true ->phase=both_read/\exists a b c d e z,args=[a;b;Var Local sk;Var Local fk;c;d;e;z].
Proof.
unfold admissible;rewrite(proj2(bool_decide_spec _)eq_refl);destruct phase;try discriminate.
destruct args as[|a[|b[|x rest]]];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
destruct rest as[|y rest];try discriminate;destruct y;try discriminate;destruct v;try discriminate.
destruct rest as[|c[|d[|e[|z[|more rem]]]]];try discriminate.
intros H;apply bool_decide_spec in H as(-> & ->);split;[reflexivity|exists a,b,c,d,e,z;reflexivity].
Qed.
Lemma Yb6u {F} (s:state 64 F)a b c d e z args pc ls sh scratch frame:code s=Yi ->Ya s sk scratch ->Ya s fk frame ->OPT_MMAP(eval s)[a;b;Var Local sk;Var Local fk;c;d;e;z]=Some args ->lookup_code(code s)(strlit "start_child")args=Some(pc,(ls,sh)) ->Ya(set_locals ls(dec_clock s))sk scratch/\Ya(set_locals ls(dec_clock s))fk frame.
Proof.
intros C S Fm A L;cbn[OPT_MMAP eval]in A;rewrite S,Fm in A.
repeat match type of A with context[eval s ?x]=>destruct(eval s x)eqn:? in A;[|discriminate A]end;injection A as<-.
unfold lookup_code in L;rewrite C,Yb6j in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
split;reflexivity.
Qed.
End QGG.
Module Qew.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qax QN.
Open Scope N_scope.
Definition Yo8(gs:fmap mlstring(panSem.v 64)) :=match FLOOKUP gs(strlit "heap_ptr")with|Some(Val(Word p))=>if w2n p<=?w2n Yy then w2n Yy-w2n p else 1+w2n Yy|_=>1+w2n Yy end.
Lemma Yb6v gs:Yo8 gs<=2952790017.
Proof.
unfold Yo8;change(w2n Yy)with 2952790016;destruct(FLOOKUP gs _)as[[[p]| |]|];try reflexivity;destruct(_<=?_);lia.
Qed.
Lemma Yb6w {F} bytes pc ls rt(s t:state 64 F)val:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord bytes]=Some(pc,(ls,rt)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) ->Yo8(globals t)<=Yo8(globals s) /\ (w2n bytes<>0 ->Yo8(globals t)<Yo8(globals s)).
Proof.
intros C L E;unfold lookup_code in L;rewrite Yez in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
apply(YdX _ _ bytes val)in E;[|exact C|reflexivity].
destruct E as(p&Old&Room&Cap&_&_&Writes).
unfold Yo8;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yab p bytes))(w2n Yy));[|lia].
destruct(N.leb_spec(w2n p)(w2n Yy))as[Within|Outside];[specialize(Room Within)|];split;intros;lia.
Qed.
End Qew.
Module Qda.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qhz.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbr.
Import finite_map.
Import string.
Section Invariant.
Variable holds:fmap mlstring(panSem.v 64)->Prop.
Hypothesis unrelated:forall gs key v,YaD4 Global key=true ->holds gs ->holds(gs|+ (key,v)).
Definition Y7D {F} p:=forall(s t:state 64 F)r,mapped s ->holds(globals s) ->evaluate(p,s)=(r,t) ->successful r ->holds(globals t).
Definition Yb6x {F} f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->forall(s t:state 64 F)v,mapped s ->holds(globals s) ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->holds(globals t).
Definition YsZ {F} allow:=forall f,allow f=true -> @Yb6x F f.
Lemma Yb6y {F} k key v(s:state 64 F) :YaD4 k key=true ->holds(globals s) ->holds(globals(set_kvar k key v s)).
Proof. destruct k;[auto|apply unrelated]. Qed.
Lemma Yb6z {F} p:inert_primitive p=true -> @Y7D F p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold sh_mem_load in E;repeat first[solve[injection E as<- <-;exact A]|solve[injection E as<- <-;exact(Yb6y _ _ _ s H A)]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
Qed.
Lemma Yb70 {F} g b: @Y7D F b -> @Y7D F(While g b).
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
Lemma Ypr {F} allow: @YsZ F allow ->forall p,arena_check allow p=true -> @Y7D F p.
Proof.
intros Env p;induction p;cbn[arena_check];try apply Yb6z;try apply IHp;try(intros Check;apply Yb70,IHp,Check).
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
all:pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;first[exact Post|exact(Yb6y _ _ _(set_locals(locals st)u)Safe Post)].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YI _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.
Lemma YDq {F} allow f: @YsZ F allow -> @YsZ F(YqW allow f).
Proof.
intros Env;unfold YqW;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(arena_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Ypr allow Env body Check st t _ M A Run I)end.
Qed.
End Invariant.
End Qda.
Module Qfx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import Qbr QT.
Definition YNk f:=bool_decide(f=strlit "alloc").
Definition Yb71:=map strlit["_node_needs_rlp";"nibble_list_to_compact";"rlp_be_len";"rlp_header_len";
"rlp_bytes_encoded_len";"rlp_value_encoded_len";"_node_rlp_begin";"mpt_fail";"node_ref_len";"rlp_list_header_len";
"rlp_put_be";"rlp_write_header";"rlp_encode_list_header";"memcpy";"rlp_encode_bytes";"memzero";"keccak_f1600";
"keccak_absorb_block";"keccak256";"node_hash_cached";"node_write_ref";"_node_rlp_finish"].
Definition Yb72:=fold_left YqW Yb71 YNk.
End Qfx.
Module Qph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QlK.
Definition YKR:=match YhA with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(If _ p _)))))=>p|_=>panLang.Skip end.
Definition YVp:=match YhA with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(If _ _ p)))))=>p|_=>panLang.Skip end.
Definition Yb73:=match YhA with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _(If e _ _)))))=>e|_=>Const(n2w 0)end.
Definition Yb74:=match YKR with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Example fill_push_code:YKR=DecCall(strlit "cf")One(strlit "scratch_alloc")[Const(n2w 48)]Yb74.
Proof. reflexivity. Qed.
End Qph.
Module Qkd.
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
Import Qsz QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Lemma YvR {F} root(start:state 64 F)k sh e p(s t:state 64 F):reached root start(Dec k sh e p)s ->evaluate(Dec k sh e p,s)=(None,t) ->exists v last,eval s e=Some v/\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(None,last) /\t=YcU s last k.
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|]eqn:V in E;[|discriminate E].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|discriminate E].
destruct(evaluate(p,_))as[r last]eqn:R in E;injection E as -> <-.
exists v,last;split;[exact V|split;[eapply reached_child;[exact Site|apply dec_run;assumption]|auto]].
Qed.
Definition Yb75 {F} root(start s t:state 64 F)rv:=exists(args:list(panSem.v 64))ls sh(entry last:state 64 F),reached root start(Yh guestFn_htab_del)entry/\ lookup_code(code s) (strlit "htab_del")args=Some(Yh guestFn_htab_del,(ls,sh)) /\ Yj entry=Yj s/\ locals entry=ls/\ evaluate(Yh guestFn_htab_del,entry)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\ (forall tab,Ya s(strlit "t")tab ->Ya entry(strlit "t")tab).
Lemma Yb76 {F} root(start s t:state 64 F):reached root start truncate_body s ->code s=Yi ->evaluate(truncate_body,s)=(None,t) ->locals t=locals s/\ exists rv,Yb75 root start s t rv/\ (rv<>ValWord(n2w 1) ->t=set_clock(clock t)s).
Proof.
intros Site C E;destruct(YvR _ _ _ _ _ _ _ _ Site E)as(pos&u&_&R1&Tail& ->).
destruct(YvR _ _ _ _ _ _ _ _ R1 Tail)as(leaf&z&_&R2&Call& ->).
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
End Qkd.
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
Import QaM QJ QU QN.
Open Scope N_scope.
Import Qa6 QrZ Qax Qa17 Qa1A Qar QT.
Local Opaque Yi evaluate.
Lemma Yb77 {F} g args tail(s t:state 64 F)out:code s=Yi ->evaluate(Seq(If g(panLang.Call(Some(None,None)) (strlit "mpt_fail")args)panLang.Skip)tail,s)=(Some(panSem.Return out),t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(bool_decide(w=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;subst w;reflexivity.
- cbn[negb]in E;destruct(evaluate(panLang.Call _ _ _,s))as[[r|]u]eqn:R;[injection E as -> ->|];exfalso;exact(Y8o _ _ _ _ C R I).
Qed.
Theorem Yb78 {F} (s t:state 64 F)hp fp sp arr p n np nl flag out:code s=Yi ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->evaluate(YaH3,s)=(Some(panSem.Return out),t) ->exists q,out=YtN q/\memory t(q+n2w 64)%w=panSem.Word np/\memory t(q+n2w 72)%w=panSem.Word nl/\0<w2n nl.
Proof.
intros C Ptr Ord A P Narg Cn E.
pose proof(Yb77 _ _ _ s t out C E)as Guard.
cbn[eval]in Guard;rewrite Cn in Guard;cbn[ValWord word_cmp]in Guard.
assert(Pos:0<w2n nl).
{ destruct(N.eq_dec(w2n nl)0)as[Zero|Pos];[|lia].
assert(Z:nl=n2w 0)by(rewrite<-Zero;apply eq_sym,n2w_w2n).
subst nl;cbn in Guard;discriminate. }
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y7S(strlit "rec"),entry)=(Some(panSem.Return out),u) ->out=YtN q/\(memory u(q+n2w 64)%w=panSem.Word np/\memory u(q+n2w 72)%w=panSem.Word nl) /\ (forall a,Yye q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Trace:store_trace entry q(YtN q) (YaAV arr p n np nl) (Y7S(strlit "rec"))).
{ apply(YaAX entry q arr p n np nl flag);unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct(YaAT _ _ _ _ _ _ _ _ eq_refl Trace Run)as(Val&_&Mem).
split;[exact Val|split].
- split;[rewrite Mem,YV0;[reflexivity|vm_compute;reflexivity|repeat constructor]|rewrite Mem,YV0;[reflexivity|vm_compute;reflexivity|repeat constructor]].
- intros a Away;rewrite Mem;apply YaAY;[repeat constructor|exact Fit|exact Away]. }
destruct(YaHK(strlit "rec")s t hp fp sp out(fun u q=>memory u(q+n2w 64)%w=panSem.Word np/\ memory u(q+n2w 72)%w=panSem.Word nl)C Ptr Ord Ready E)as(q&u&Val&Mem&Cell&_);exists q;rewrite Mem;tauto.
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
Import QN QT QQ Qar Qhz QGO Qax QU.
Open Scope N_scope.
Import Q9h.
Local Opaque Yi evaluate.
Import QtJ Qa0a Q1e.
Import Qa0y Qad Q8u QfR QrZ.
Import asm.
Import lemmas.
Import Qgn Qad Q8u.
Import Parameters.
Import QrZ Qa14 QdF Qa16 Qa6 Qa1A Qa15 Qa17 Qa6r.
Definition Yb79 {F} (t:state 64 F)out:=forall q,out=YtN q ->memory t(q+n2w 8)%w=Word(n2w 1) ->exists nib len,memory t(q+n2w 64)%w=Word nib/\ memory t(q+n2w 72)%w=Word len/\ 0<w2n len.
Lemma Yb7A {F} (s t:state 64 F)hp fp sp br arr p n out:code s=Yi ->YaI s hp fp sp ->YbA hp fp sp ->w2n br+176<=w2n hp ->Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->YvJ s t(w2n sp) /\ Yb79 t out.
Proof.
intros C Ptr O Room B A P Narg E.
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec2") (ValWord q) (set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y7S(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->out=YtN q/\ memory u(q+n2w 8)%w=Word(n2w 2) /\ (forall a,Yye q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(Args:Ya entry(strlit "rec2")q/\ Ya entry(strlit "br")br/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Args as(Q&Br&Arr&Src&Len).
destruct(YaAb entry u q br arr p n out Q Br Arr Src Len Fit Run)as(Val&_&Fields&High).
split;[exact Val|split;[exact(proj1(proj2 Fields))|exact High]]. }
destruct(YaHK(strlit "rec2")s t hp fp sp out(fun u q=>memory u(q+n2w 8)%w=Word(n2w 2))C Ptr O Ready E)as(q&u&Val&Mem&Node&High).
split;[exact High|intros r R Kind];rewrite Val in R;injection R as<-;rewrite Mem,Node in Kind;discriminate.
Qed.
Theorem Yb7B {F} (s t:state 64 F)hp fp sp arr p n out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->YvJ s t(w2n sp) /\ Yb79 t out.
Proof.
intros M Ptr O A P Narg E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&br&z&u& [= <-] &L&Run&Frame& ->).
assert(D:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>set(input:=st)in*end.
assert(Al:alignment.aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(YaGn input z hp _(proj1 M) (proj1 Ptr) (proj1(proj2 O))Al Run)as Fresh.
destruct(YaFz input z hp fp sp 176 _ Ptr O Fresh)as(Pt&Ot).
assert(Floor:w2n Yy<=w2n sp)by(change(w2n Yy)with scratchStart;destruct O as(_&_&Low&Order&_);lia).
destruct Fresh as(-> &Room&Limit&_&Other).
match type of Frame with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fields:Ya entry(strlit "br")hp/\ Ya entry(strlit "arr")arr/\ Ya entry(strlit "p")p/\ Ya entry(strlit "n")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity. }
destruct Fields as(B&Arr&Src&Len).
assert(C:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
destruct(Yb7A entry u _ fp sp hp arr p n out C Pt Ot Room B Arr Src Len Frame)as(High&Slice).
split;[|exact Slice];intros a Above;change(memory u a=memory s a);rewrite High by exact Above;apply Other;right;clear -Above Room Limit Floor;lia.
Qed.
Lemma Yb7C {F} (s t:state 64 F)hp fp sp arr p n np nl flag out:code s=Yi ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->FLOOKUP(locals s) (strlit "cn")=Some(panSem.RStruct[ValWord np;ValWord nl;flag]) ->evaluate(YaH3,s)=(Some(panSem.Return out),t) ->YvJ s t(w2n sp) /\ Yb79 t out.
Proof.
intros C Ptr O A P Narg Cn E.
destruct(Yb78 s t hp fp sp arr p n np nl flag out C Ptr O A P Narg Cn E)as(r&V&Nib&Len&Pos).
split;[|intros x X Kind;rewrite V in X;injection X as<-;exists np,nl;auto].
apply after_mpt_guard in E;[|exact C].
assert(Ready:forall(z u:state 64 F)q,let entry:=set_var(strlit "rec") (ValWord q) (set_locals(locals s)z)in w2n q+88<=dimword 64 ->evaluate(Y7S(strlit "rec"),entry)=(Some(panSem.Return out),u) ->out=YtN q/\ True/\ (forall a,Yye q 88 a ->memory u a=memory entry a)).
{ intros z u q entry Fit Run.
assert(R:YaAZ entry u q out ExtensionFrame).
{ apply(YaAc entry u q arr p n np nl flag out);try assumption;unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity. }
destruct R as(Val&_&_&High);auto. }
destruct(YaHK _ s t hp fp sp out(fun _ _=>True)C Ptr O Ready E)as(q&u&Val&Mem&_&High).
exact High.
Qed.
Theorem Yb7D {F} (s t:state 64 F)hp fp sp arr p n out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->YvJ s t(w2n sp) /\ Yb79 t out.
Proof.
intros M Ptr O A P Narg E.
destruct(YaGx s t hp fp sp arr p n out M Ptr O A P Narg E)as(u&final&next&path&len&flag&Mu&Pu&Ou&Rise&High&Au&Src&Size&Cn&G&Mem&Finish).
assert(After:YvJ u final(w2n sp) ->Yb79 final out ->YvJ s t(w2n sp) /\ Yb79 t out).
{ intros H Slice;split;[intros a Lo;rewrite Mem,H,High by exact Lo;reflexivity|unfold Yb79 in*;rewrite Mem;exact Slice]. }
destruct(YaH4 u final out Finish)as[Leaf|Ext].
- destruct(YaH6 u final next fp sp path len flag p n out Mu Pu Ou Cn Src Size Leaf)as(Val&Room&Pt&Ot&Kept).
apply After;[exact Kept|intros q Eq;rewrite Val in Eq;discriminate].
- destruct(Yb7C u final next fp sp arr p n path len(ValWord flag)out(proj1 Mu)Pu Ou Au Src Size Cn Ext)as[H S];auto.
Qed.
Theorem Yb7E {F} (s t:state 64 F)hp fp sp p n out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(list_site,s)=(Some(panSem.Return out),t) ->YvJ s t(w2n sp) /\ Yb79 t out.
Proof.
intros M Ptr O P Narg E.
destruct(YaGv s t hp fp sp out M Ptr O E)as(count&entry&final&Frame&Me&Arr&Local&G&Mem&Paths).
assert(Pe:Ya entry(strlit "p")p)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Ne:Ya entry(strlit "n")n)by(unfold Ya;rewrite Local by discriminate;exact Narg).
destruct Paths as[(-> &Pair)|(-> &Branch)];destruct Frame as(_&Alloc&Ord&_&High).
- destruct(Yb7D entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Pair)as[Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold Yb79 in*;rewrite Mem;exact Slice].
- destruct(Yb7B entry final _ fp sp hp p n out Me Alloc Ord Arr Pe Ne Branch)as[Kept Slice].
split;[intros a Lo;rewrite Mem,Kept,High by exact Lo;reflexivity|unfold Yb79 in*;rewrite Mem;exact Slice].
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
Import QN QU QQ Qar QrZ QGO QtJ Qa13.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QT Q9h.
Import Ast.
Import Parameters.
Import Qa1 Qa6s Qa1C.
Theorem Yb7F {F} (s t:state 64 F)hp fp sp p n out:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->YvJ s t(w2n sp) /\ Yb79 t out.
Proof.
intros M Ptr O P Narg E;unfold Yh in E;cbn[guestFn__decode_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it0&u&It&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(e0&v&Ev&R2& ->).
match type of R2 with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YaG5 _ _ _ _ entry v _(proj1 M)R2)as(args&block&ls&rt&val&z&Args&L&Run&Tail).
assert(Fr:framed s(set_locals ls(dec_clock entry))hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct(YaHV _ _ _ _ L _ _ _ _ _ _ _ Fr Run)as(Mz&Oz&Pz&Low&High).
match type of Tail with evaluate(_,?st)=_=>set(body_entry:=st)in*end.
destruct(YaHY _ _ body_entry v out(proj1 Mz)Tail)as[(Val& ->)|List].
- split;[exact High|intros q Eq;rewrite Val in Eq;discriminate].
- assert(Src:Ya body_entry(strlit "p")p/\ Ya body_entry(strlit "n")n).
{ unfold body_entry,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(Yb7E body_entry v hp fp sp p n out Mz Pz Oz(proj1 Src) (proj2 Src)List)as(Kept&Slice).
split;[intros a Lo;change(memory v a=memory s a);rewrite Kept by exact Lo;apply High,Lo|exact Slice].
Qed.
Corollary Yb7G {F} args pc ls rt(s t:state 64 F)hp fp sp out:lookup_code Yi(strlit "_decode_step")args=Some(pc,(ls,rt)) ->mapped s ->YaI s hp fp sp ->YbA hp fp sp ->evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->YvJ s t(w2n sp) /\ Yb79 t out.
Proof.
assert(D:FLOOKUP Yi(strlit "_decode_step")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(Yh guestFn__decode_step,Comb[One;One])))by(vm_compute;reflexivity).
intros L M P O E;unfold lookup_code in L;rewrite D in L;destruct(_&&_)%bool eqn:B;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in B as[_ R];apply bool_decide_spec in R.
inversion R as[|? db ? rest DB R1];subst;clear R.
inversion R1 as[|? p ? rem Pshape R2];subst;clear R1.
inversion R2 as[|? n ? tail Nshape R3];subst;clear R2.
inversion R3;subst;clear R3.
destruct p as[[p]| | ],n as[[n]| | ];try discriminate Pshape;try discriminate Nshape.
eapply(Yb7F _ _ hp fp sp p n out)in E;[exact E|exact M|exact P|exact O| |].
all:match goal with|- Ya _ ?key ?w=>change(FLOOKUP(FEMPTY|+ (strlit "db",db) |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n))key=Some(ValWord w))end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qa6t.
