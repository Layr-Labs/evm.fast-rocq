From Candidate Require Import ProofBatch0058 ProofBatch0057 ProofBatch0035 ProofBatch0014 ProofBatch0095 ProofBatch0096 ProofBatch0086 ProofBatch0097 ProofBatch0084 ProofBatch0083 ProofBatch0006 ProofBatch0000 ProofBatch0059 ProofBatch0022 ProofBatch0054 ProofBatch0002 ProofBatch0007 ProofBatch0018 ProofBatch0089 ProofBatch0046 ProofBatch0045 ProofBatch0024 ProofBatch0036 ProofBatch0025 ProofBatch0043 ProofBatch0013 ProofBatch0003 ProofBatch0085 ProofBatch0090 ProofBatch0012 ProofBatch0004 ProofBatch0062 ProofBatch0075 ProofBatch0092 ProofBatch0034 ProofBatch0023 ProofBatch0001 ProofBatch0026 ProofBatch0021 ProofBatch0010 ProofBatch0091 ProofBatch0063 ProofBatch0077 ProofBatch0080 ProofBatch0067 ProofBatch0040 ProofBatch0011 ProofBatch0055 ProofBatch0039 ProofBatch0047 ProofBatch0070 ProofBatch0038 ProofBatch0041 ProofBatch0028 ProofBatch0032 ProofBatch0052 ProofBatch0056 ProofBatch0053 ProofBatch0074 ProofBatch0094 ProofBatch0076 ProofBatch0069 ProofBatch0065 ProofBatch0044 ProofBatch0073 ProofBatch0093 ProofBatch0082 ProofBatch0081 ProofBatch0019 ProofBatch0051 ProofBatch0049 ProofBatch0066 ProofBatch0078 ProofBatch0005 ProofBatch0042 ProofBatch0029 ProofBatch0037 ProofBatch0064 ProofBatch0068 ProofBatch0009.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
Module Q0H.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QbXv QOZ QIy QbbF QbYI QPD QSP QbXu Qx7 QyR QY QT Qot Qd2 Qcx QZ Qap QbU Qbp QbK Qgv QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab Q4s Qao QJ Qbu Qah Qby Qkx QN Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Theorem YgZZ(e y:state 64 F)stmt bnd extra special r:Yj9 special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->YwA f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e ->
(forall site f args,bnd f=true ->(Ydx Yh4 f=true \/extra f=true) ->YN site f args ->YcF stmt e Inv site f args) ->
(forall q,special q=true ->YpH q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yd0 stmt e Inv q) ->Inv e ->evaluate(stmt,e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yln x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YVx o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypo;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact(W i I). }
refine(YAp _ e Inv T0 _(Yo1 _ _ Inv T0 bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:YcH f=true ->record_words o z rec).
{ intros Test i I.
exact(proj2(YgYx _ e ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))site f args Test Here x p ls rt r0 z At(conj Sx(W i I))Enter Body Fl)). }
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;rewrite Chg;reflexivity].
*exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;rewrite Pop;reflexivity].
*exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ intros i I;rewrite<- (W i I);unfold Yj.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;pose proof(YgZY ev rec Gap i I);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNt o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args Boundary(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(YpH q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix&W0);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split.
2:{ intros i I;rewrite<- (W0 i I).
exact(record_store ev rec Fr Gap x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl i I). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfyz x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Theorem YgZa(e y:state 64 F)stmt bnd extra special r:Yj9 special(effect_function bnd 5)stmt=true ->
(forall f,bnd f=true ->YwA f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e ->
(forall site f args,(Ydx Yh4 f=true \/extra f=true) ->YN site f args ->YcF stmt e Inv site f args) ->
(forall q,special q=true ->YpH q=false ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->Yd0 stmt e Inv q) ->Inv e ->evaluate(stmt,e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Check Class M Writers.
exact(YgZZ e y stmt bnd extra special r Check Class M(fun site f args _=>Writers site f args)).
Qed.
Theorem YgZb(e y:state 64 F)f0 r:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->
(forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->YcF(before_mark Yb0(Yi f0))e Inv site f args) ->Inv e ->evaluate(before_mark Yb0(Yi f0),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgZa e y _ YgTa extra YgTZ r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold YgTa in B;apply andb_true_iff in B as[B Ne].
unfold YNy,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&W)En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)QUH.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YGH(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(YgZY ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No T;refine(sender_leaf _ e Inv q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End Q0H.
Module QHs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QbXv QOZ QIy QbbF QbYI QPD QSP QbXu Qx7 QyR QY QT Qot Qd2 Qcx QZ Qap QbU Qbp QbK Qgv QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab Q4s Qao QJ Qbu Qah Qby Qkx QN Qam Qau Q0H QYH QbEX QbEZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Definition YgZc(second:bool)f:=if second then Yfa4 f else YfZu f||bool_decide(f=strlit "get_account").
Definition creation_writers(second:bool)f:=bool_decide(f=strlit "extend_memory") ||YgZc second f.
Definition creation_prefix(second:bool):=before_mark Yjk(Yi(if second then guestFn_op_create2 else guestFn_op_create)).
Definition creation_boundary second f:=
(YwA f&&negb(Ydx Yh4 f)) ||YfZt f||creation_writers second f.
End Prefix.
End QHs.
Module QbbQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbNi QbW1 QbNh Qx7 QY QT QU QZ Qap QaF Qm5 QaN QQ Qbk QN QdC Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbW2 QbbP Qxo QPD Q7E Qao Qab Q8h QJ Qbu Qf1 Q6h.
Import extra.
Fixpoint binding_args(mark:prog 64->bool) (q:prog 64):option(list(exp 64)):=if mark q then match q with DecCall _ _ _ args _=>Some args|_=>None end
else match q with|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>binding_args mark b|_=>None end.
Lemma YgZd {F} mark site(x h:state 64 F)q:caller_path mark site x q h ->binding_args mark q=binding_args mark site.
Proof.
intros Path;induction Path;[reflexivity|..];cbn[binding_args];rewrite H;assumption.
Qed.
Lemma YgZe op(h x:S)ev bs site args p ls rt:
(op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeC op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\YcL bs addr.
Proof.
intros Op M Fr Ev At Site Here(vs&Av&Look&_) (pm&addr&Ptr&Safe&Old&Now&Key).
pose proof(binding_spine_path sender_site YgTY sender_closed _(proj1(sender_check op Op))h x site(proj1 M)At Site)as Path.
destruct(YgZX h x ev op site Op M Fr Ev Path)as(pm' &to&Ptr' &Msg&To&Mode).
rewrite Ptr in Ptr';injection Ptr' as<-.
assert(Args:binding_args sender_site(YeC op)=Some args).
{ rewrite(YgZd _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_& <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[YTF]=Some args)in Args;injection Args as<-.
cbn[extra.OPT_MMAP]in Av;unfold YTF in Av;cbn[eval]in Av;rewrite(Ybe _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yj in Now;rewrite Now in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as<-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as<-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QbbQ.
Module QbbR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbNi QbW1 QbNh Qx7 QY QT QU QZ Qap QaF Qm5 QaN QQ Qbk QN QdC Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbW2 QbbP Qxo QPD Q7E Qao Qab Q8h QJ Qbu Qf1 Q6h.
Import extra.
Import QHs QbbQ QhO QbU QbRO Qbj Qax Qah Qak Qbl.
Definition account_mark(q:prog 64):bool:=match q with|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "get_account")
|_=>false end.
Definition YgZf:=Eval vm_compute in grow_bad account_mark[]20.
Definition YgZg f:=negb(Ydx YgZf f).
Example YXn:forallb(YaG account_mark YgZg)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint preceding(q:prog 64):option(prog 64):=if account_mark q then None else
match q with|Dec _ _ _ b|DecCall _ _ _ _ b|Seq _ b=>if account_mark b then Some q else preceding b|_=>None end.
Definition account_site:=match preceding(creation_prefix false)with|Some(Dec _ _ _ b)=>b|_=>panLang.Skip end.
Lemma YgZh:checked_binding_spine account_mark YgZg(creation_prefix false)=true/\
preceding(creation_prefix false)=Some(Dec(strlit "msg")One(Ygp 112)account_site) /\
account_mark account_site=true/\binding_args account_mark(creation_prefix false)=Some[YTF].
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbbR.
Module QbbS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbR QjF Qkd Qbp QaN QQ Qbk QJ Qac Qkx QN QaeH QR9.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgZi:=match YbF with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Definition size_guard:=If YgZi(Raise(strlit "EvmErr")(panLang.Const(n2w 4)))panLang.Skip.
Definition YgZj:=match before_mark account_mark YbF with Seq _ b=>b|_=>panLang.Skip end.
Definition sender_site:=match prefix_target account_mark[]YbF with Some q=>q|_=>panLang.Skip end.
Lemma YgZk:prefix_target account_mark[]YbF=Some sender_site/\
before_mark account_mark YbF=Seq size_guard YgZj.
Proof. split;reflexivity. Qed.
Lemma YgZl(s t:S)ex:code s=Yh ->evaluate(before_mark account_mark YbF,s)=(Some(Exception(strlit "EvmErr")ex),t) ->Yl t=Yl s.
Proof.
intros C Run;rewrite(proj2 YgZk),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(size_guard,s))as[[o|]u]eqn:Guard.
2:{ pose proof(YdJb _ _ _ _ _ Guard)as ->.
exact(False_rect _(YAt _(@Ynd HostMemory.HostMemory 8)YgZj ltac:(vm_compute;reflexivity)s t ex C Run)). }
injection Run as -> ->.
unfold size_guard in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s YgZi)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;try discriminate Guard.
destruct(FLOOKUP _ _)in Guard;try discriminate Guard.
cbn[eval]in Guard;destruct(andb _ _)in Guard;try discriminate Guard;injection Guard as<- <-;reflexivity.
Qed.
Definition YgZm(en mid:S)r:Prop:=exists x last,caller_path account_mark sender_site x YbF en/\
reached YbF en sender_site x/\evaluate(sender_site,x)=(r,last) /\Yl mid=Yl last.
Lemma YgZn(en mid:S)r:mapped en ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YbF,en)=(r,mid) ->
(Yl mid=Yl en/\exists ex,r=Some(Exception(strlit "EvmErr")ex)) \/YgZm en mid r.
Proof.
intros M Shape Run.
enough((exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark account_mark YbF,en)=(r,mid)) \/exists x last,caller_path account_mark sender_site x YbF en/\
reached YbF en sender_site x/\evaluate(sender_site,x)=(r,last))as[(ex& -> &Early)|(x&last&Path&Site&Bind)].
- left;split;[exact(YgZl _ _ _(proj1 M)Early)|now exists ex].
- right;exists x,last;destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit).
rewrite Run in Back;injection Back as<-;auto.
- destruct Shape as[(v& ->)|(ex& ->)].
+destruct(YgK _ _ _ _(proj1 YgZk)_ _ _ _ _(reached_root _ en)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
+destruct(YDJ _ _ _(proj1 YgZk)_ _ _ _ _ _(reached_root _ en)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End QbbS.
Module QbbT.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QdU Qap QxW Qam Qx5 Qgw Qah QbG.
Import list.
Import QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QCO QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qah Qac QaC.
Import QaU Qcc Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QbV.
Import lemmas.
Import QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Definition YIH:=match Yzs with Seq _ q=>q|_=>panLang.Skip end.
Example create_success_structure:Yzs=Seq Ydb YIH.
Proof. reflexivity. Qed.
End QbbT.
Module QbbU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import extra.
Import QT Qom QU Q2W QBr QaF QaZ QQ Qac Qkx QN QbbT Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition push_address:=discard "stack_push"[Var Local(strlit "av")].
Definition address_tail:=DecCall(strlit "av") (Comb[One;One;One;One]) (strlit "address_to_u256")
[Var Local(strlit "contract_address")]push_address.
Lemma YgZo {F}(s t:state 64 F)r:code s=Yh ->evaluate(address_tail,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists x z,memory x=memory s/\globals x=globals s/\memaddrs x=memaddrs s/\be x=be s/\code x=code s/\evaluate(push_address,x)=(r,z) /\Yl t=Yl z.
Proof.
intros C E Flow;unfold address_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try solve[injection E as<- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;try solve[injection E as<- <-;destruct Flow as[Bad|[v Bad]];discriminate].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;destruct Flow as[Bad|[v Bad]];discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|].
1-4,7-8:injection E as<- <-;destruct Flow as[Bad|[w Bad]];discriminate.
- destruct(_&&_)%bool in E;[|injection E as<- <-;destruct Flow as[Bad|[w Bad]];discriminate].
destruct(evaluate(push_address,_))as[o z]eqn:Z in E;injection E as<- <-.
destruct(Yg80 s u[Var Local(strlit "contract_address")]b ls rt v C ltac:(exists vs;auto)B)as(M&G).
destruct(evaluate_invariants _ _ _ _ B)as(D&_&By&_).
eexists;exists z;refine(conj _(conj _(conj _(conj _(conj _(conj Z eq_refl)))))).
all:first[exact M|exact G|exact D|exact By|exact(evaluate_code_invariant _ _ _ _ B)].
- injection E as<- <-;destruct Flow as[Bad|(w&Eq)];[discriminate|injection Eq as -> ->].
rewrite C in L;exfalso.
exact(Ynd 6(strlit "address_to_u256")ltac:(vm_compute;reflexivity)vs b ls rt L(set_locals ls(dec_clock s))u w C B).
Qed.
Lemma YgZp {F}(s t:state 64 F)ev empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Yg7v,s)=(None,t) ->globals t=globals s/\forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros C Ev Empty Run;rewrite creation_set_retdata_shape in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&out&z&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "empty"))as[ptr|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(Y65 entry z ev empty out)end;try assumption.
unfold Ya;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
Lemma YgZq {F}(s t:state 64 F)r ev empty:code s=Yh ->YF s ev ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(YIH,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->mapped s ->exists x z,mapped x/\globals x=globals s/\memaddrs x=memaddrs s/\be x=be s/\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory s a) /\
evaluate(push_address,x)=(r,z) /\Yl t=Yl z.
Proof.
intros C Ev Emp Run Flow.
change(evaluate(Seq Yg7v address_tail,s)=(r,t))in Run.
destruct(YpG Yg7v address_tail s t r
ltac:(apply(YAt _(@Ynd F 16));vm_compute;reflexivity)C Run Flow)as(y&Clear&Tail).
destruct(YgZp s y ev empty C Ev Emp Clear)as(G&W).
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_).
destruct(YgZo y t r(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)Tail Flow)as(x&z&Mem&Gl&Dx&Bx&Cx&Push&End).
intros M;exists x,z.
assert(Mx:mapped x)by(split;[rewrite Cx;exact(proj1(YQ _ _ _ _ Clear M))|rewrite Dx;exact(proj2(YQ _ _ _ _ Clear M))]).
refine(conj Mx(conj _(conj _(conj _(conj _(conj Push End)))))).
- exact(eq_trans Gl G).
- exact(eq_trans Dx D).
- exact(eq_trans Bx B).
- intros a I;rewrite Mem;exact(W a I).
Qed.
End QbbU.
Module QbbV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbS QbbR QbbU Q7E QbW5 QY Q6h QU Qkd Q2W Qb3D QZ QbD Qap Qak QaF Qm5 Qb8t QaN Qbk QN QaeH QhO Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Definition call_data_exp:exp 64:=match YbF with Seq _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition sender_read:=Dec(strlit "msg")One(Ygp 112)
(Dec(strlit "sender_address")One YTF sender_site).
Lemma YgZr:YbF=Seq size_guard(Dec(strlit "call_data")One call_data_exp(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq Yg7v sender_read))).
Proof. reflexivity. Qed.
Definition YIF(en x:S)ev:Prop:=globals x=globals en/\memaddrs x=memaddrs en/\be x=be en/\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory x a=memory en a).
Lemma sender_path(en x:S)ev bs msg:code en=Yh ->YH ev ->YF en ev ->Ybh en ->Yyi en ev msg bs ->w2n msg+176<=scratchStart ->caller_path account_mark sender_site x YbF en ->YIF en x ev/\exists addr,Ya x(strlit "sender_address")addr/\YcL bs addr.
Proof.
intros C Fr Ev(w&Empty) (pm&addr&Ptr&Field&Key&Loc)Bound Path.
rewrite YgZr in Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
pose proof(YdJb _ _ _ _ _ Guard)as ->.
destruct(YUS _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&_&P1).
destruct(YUS _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&Emp&P2).
destruct(Qb3D.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
unfold sender_read in P3.
destruct(YUS _ _ _ _ _ _ _ _ P3 eq_refl)as(m&Read&P4).
destruct(YUS _ _ _ _ _ _ _ _ P4 eq_refl)as(v&ReadAddr&Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_).
destruct(YgZp(set_var(strlit "empty")empty(set_var(strlit "call_data")cd en))y ev w C Ev Empty Clear)as(G&W).
change(globals y=globals en)in G.
change(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory y a=memory en a)in W.
split;[exact(conj G(conj D(conj B W)))|].
assert(Ey:YF y ev)by(unfold YF;rewrite G;exact Ev).
assert(P:Yj y ev 112=panSem.Word pm).
{ unfold Yj;rewrite W;[exact Ptr|].
intros i I Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
assert(A:Yj y pm 32=panSem.Word addr).
{ unfold Yj;rewrite W;[exact Field|].
intros i I Eq;apply(f_equal(@w2n 64))in Eq.
destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;cbn in I.
rewrite(Yq ev i)in Eq by(change(dimword 64)with 18446744073709551616;lia).
destruct Loc as[->|Top];[rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;change(scratchStart)with 2952790016 in Bound;lia)|];lia. }
pose proof(Qb8t.loaded_word y _ _ pm m(YdC y _ _ 112 Ey)P Read)as ->.
set(z:=set_var(strlit "msg")(ValWord pm)y)in*.
assert(M:Ya z(strlit "msg")pm)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Qb8t.loaded_word z _ _ addr v(Ybe z _ _(n2w 32)M)A ReadAddr)as ->.
exists addr;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Key].
Qed.
End QbbV.
Module QZc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbR QaN Qbp QbbS QbbV QbW5 QT QU Qkd QWN QbD Qap QaF Qm5 QQ Qfb Qbk Qab QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition after_sender:=match sender_site with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition sender_args:=[Var Local(strlit "sender_address"):exp 64].
Lemma sender_binding:sender_site=DecCall(strlit "sender")One(strlit "get_account")sender_args after_sender.
Proof. reflexivity. Qed.
Definition YgZs(en mid:S)ev bs r:Prop:=exists x ls rt z val last addr,caller_path account_mark sender_site x YbF en/\reached YbF en sender_site x/\YIF en x ev/\
QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt/\
reached YbF en(Yi guestFn_get_account)(set_locals ls(dec_clock x)) /\
Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\YcL bs addr/\
evaluate(Yi guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
reached YbF en after_sender(set_var(strlit "sender")val(set_locals(locals x)z)) /\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
Yl mid=Yl last.
Lemma YgZt(en mid:S)ev msg bs r:mapped en ->YH ev ->YF en ev ->Ybh en ->Yyi en ev msg bs ->w2n msg+176<=scratchStart ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YgZm en mid r ->YgZs en mid ev bs r.
Proof.
intros M Fr Ev Emp Target Bound Flow(x&y&Path&Site&Bind&Exit).
destruct(sender_path en x ev bs msg(proj1 M)Fr Ev Emp Target Bound Path)as(Clear&addr&A&Key).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
rewrite sender_binding in Bind.
enough(exists b ls rt z val last,QJ.entry_call x(strlit "get_account")sender_args b ls rt/\
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
shape_of val=One/\shape_of val=rt/\
evaluate(after_sender,set_var(strlit "sender")val(set_locals(locals x)z))=(r,last) /\
Yl y=Yl last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ pose proof Entry as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exists x,ls,rt,z,val,last,addr.
refine(conj Path(conj Site(conj Clear(conj Entry(conj _(conj _(conj Key(conj Run(conj _(conj Tail(eq_trans Exit End))))))))))).
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ x _ _ _ Entry)).
- cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
- rewrite sender_binding in Site;exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Run Shape Ty)). }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QWN.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWN.YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeH(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjE(b,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ sender_args b ls rt(proj1 Mx)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
End QZc.
Module QbbW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbR QaN Qbp QbbS QbbV QbW5 QT QU Qkd QWN QbD Qap QaF Qm5 QQ Qfb Qbk Qab QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import QZc Qfb QCF.
Definition YgZu:=match after_sender with DecCall _ _ _ a _=>a|_=>[]end.
Lemma YgZv:after_sender=DecCall(strlit "insufficient")One(strlit "u256_lt")YgZu gc_t1.
Proof. reflexivity. Qed.
Lemma YgZw(s z:S)b ls rt r:code s=Yh ->QJ.entry_call s(strlit "u256_lt")YgZu b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->Yl z=Yl s.
Proof.
intros C(vs&A&Look&_)Run.
assert(Fn:FLOOKUP Yh(strlit "u256_lt")=Some(
[(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],
(Yi guestFn_u256_lt,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(YCt(fun x:S=>x) (fun _=>false)ltac:(intros f B;discriminate B)
(Yi guestFn_u256_lt)eq_refl(set_locals ls(dec_clock s))z r C Run).
Qed.
Lemma YgZx(s t:S)r:mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->exists u last,reached after_sender s gc_t1 u/\Yl u=Yl s/\
(forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(gc_t1,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Flow Bind;rewrite YgZv in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "u256_lt")YgZu b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One/\shape_of val=rt/\
evaluate(gc_t1,set_var(strlit "insufficient")val(set_locals(locals s)z))=(r,last) /\
Yl t=Yl last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ exists(set_var(strlit "insufficient")val(set_locals(locals s)z)),last.
refine(conj _(conj(YgZw _ _ _ _ _ _(proj1 M)Entry Run)(conj _(conj Tail End)))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QWN.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWN.YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeH(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(YjE(b,set_locals ls(dec_clock s))(proj1 M)(Yr4 s _ YgZu b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
Import QbNL.
Lemma YgZy:YfZy=Seq YfzH(panLang.Return(panLang.Const(n2w 0))).
Proof. reflexivity. Qed.
Lemma YgZz(s t:S):evaluate(YfZy,s)<>(None,t).
Proof.
rewrite YgZy;intro E.
destruct(seq_split _ _ _ _ _ E)as[(m&_&Run)|(Bad&_)];[|contradiction].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
Qed.
Definition Yga0(s t:S)r:Prop:=exists u last,reached after_sender s YgO u/\Yl u=Yl s/\
(forall key,key<>strlit "insufficient" ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\
evaluate(YgO,u)=(r,last) /\Yl t=Yl last.
Lemma Yga1(s t:S)r:mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->
(exists u last,Yl u=Yl s/\evaluate(YfZy,u)=(r,last) /\Yl t=Yl last) \/Yga0 s t r.
Proof.
intros M F E;destruct(YgZx s t r M F E)as(u&last&Visit&Eq&Keys&Run&Exit).
rewrite(proj2 gc_cut1)in Visit,Run.
destruct(seq_split _ _ _ _ _ Run)as[(m&Guard&Tail)|(_&Guard)].
- pose proof(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(YgZz u m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-.
right;exists u,last;exact(conj R(conj Eq(conj Keys(conj Tail Exit)))).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct F as[(v& ->)|(v& ->)];destruct(eval u gc_c1)as[[[w]| |]|]in Guard;try discriminate Guard;destruct(negb _)in Guard;try solve[rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;discriminate Guard];left;exists u,last;exact(conj Eq(conj Guard Exit)).
Qed.
End QbbW.
Module QbbX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYD Qx7 QbRQ QT Qpg QYF Qax Qap Qbp Qf1 QQ QjI QXY QE1 QbRP Qab ReachKey Qao QJ QN QAs QbRO.
Import QbU QU Qad Qxo QEB Q1z QZ.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Definition cost_call(q:prog 64):bool:=match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost")
|_=>false end.
Definition Yga2:=Eval vm_compute in grow_bad cost_call[]20.
Definition Yga3 f:=negb(Ydx Yga2 f).
Definition Yga4 op q:=cost_call q&&match q with|panLang.DecCall _ _ _[Var Local name]_=>negb(bool_decide(name=YgV op))
|_=>true end.
Example cost_closed:forallb(YaG cost_call Yga3)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example funds_cost_scan op:(op=241 \/op=242) ->donly cost_call Yga3 8(YeC op)=true/\
rrk_check cost_call Yga3(fun _=>true)(fun _=>true)(YgV op)(YKQ op)=true/\
forallb(YaG(Yga4 op)Yga3)(functions guestAst)=true/\
excludes_site(Yga4 op)Yga3(YeC op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Lemma Yga5 {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YH ev ->YfV e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->forall site x args p ls rt,reached(YeC op)e site x ->YN site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(YgTM op Op)as(Cut&_&Scan&_).
destruct(funds_cost_scan op Op)as(Only&Check&Closed&No).
assert(Mk:cost_call site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(YgBk cost_call Yga3(YgV op)cost_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&Kz).
pose proof(proj2(YgBc cost_call Yga3(fun _=>true)(fun _=>true)(YgV op)(YKQ op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdGT;intros;exact I)cost_closed(YKQ op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)No At)as E.
unfold Yga4 in E;rewrite Mk in E.
assert(Args:args=[Var Local(YgV op)]).
{ destruct site;try discriminate E;destruct Here as(_& <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs&Av&Look&_).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
Lemma Yga6(e:state 64 HostMemory.HostMemory)ev bs tx p ls rt:mapped e ->YH ev ->Ya e(strlit "addr")(ev+n2w 240)%w ->QJ.entry_call e(strlit "ext_code_of")[Var Local(strlit "addr")]p ls rt ->YE4 bs tx(set_locals ls(dec_clock e)).
Proof.
intros M(Floor&Roof&_)Key(vs&Av&Look&_).
exists(ev+n2w 240)%w;split.
- cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
- left;change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbbX.
Module QbbY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QcI QCV Q55 QTS QbYB QDN Qar QT QYF QEB Qd2 Qfa QZ Qap Qadp QaF Qf1 QaD Qgv Qd6 QQ Qxn Qab Qao QJ Qac Qah Qk7 QN Qaq QG Qd3 Qae Qam QbbX QU Qk3 Qau Qx7 Qbp Q1z QbYH QbXs QbXr QRi QbW5 Qbh QakL Qfq Qyh Qby QajJ QPD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yga7 ev rec a(x y:S):YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->fresh_step x y ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After Step((Wa&Lx& (((Rt&Cache&Idx) &Handles) &O&L) &Saved) &Bg).
destruct(YgTS s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y
Fr Gap Clear Before After Step(conj(conj Wa Lx)Bg))as((Wy&Ly) &By).
destruct Step as(hp&stop&Frame&Keys&Hi).
pose proof(YIn x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt Frame)as Ry.
destruct Frame as[H P Al Bounds _ _ D B Keep].
destruct(proj2(YgSN bs pl rows n bo arr tx log builder msg fence first x y hp Rt Ry H D B(fun q _=>Keep q))O L)as(Low&Rest).
refine(conj(conj Wy(conj Ly(conj(conj(conj(conj Ry _)_)Rest) (Yql s x y ev msg Saved(conj Low _)))))By).
- exact(YdgD x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop Rt H P(proj1 Bounds)Cache Idx D B(fun q End _=>Keep q End)).
- pose proof Rt as(h&_&_&_&Ptr&_&_&_&_&_&Top&End&_).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Slots:forall j,j+8<=176 ->Yaa(memory y)msg j=Yaa(memory x)msg j).
{ intros j Off;unfold Yaa;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Handles.
- intros q High;apply Hi;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
Qed.
Lemma YkT ev rec a(x y:S):YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Live ev rec a x ->Live ev rec a y.
Proof.
intros Fr Gap Clear Before After E D B((Wa&Lx& (Ix&Rest) &Saved) &Bg).
destruct(YgTT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Fr Gap Clear Before After x y E D B(conj(conj Wa Lx)Bg))as((Wy&Ly) &By).
destruct(YgSK x x y tx msg(conj eq_refl Rest)E D B)as(Low&More).
refine(conj(conj Wy(conj Ly(conj(conj(lookup_handles_data x y _ _ _ _ _ _ _ _ _ _ _ _ Ix E D B)More)
(Yql s x y ev msg Saved(conj Low _)))))By).
intros q _;exact(f_equal(fun m=>m q)(f_equal fst E)).
Qed.
Definition Yga8(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\
Yex ev u a/\YeF ev u a/\cellP s ev u a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive") /\YN site f args/\
reached(before_mark Yb0(Yi f0))h site x/\Live ev u a x/\
QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YFh(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->~YE4 bs tx(set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\
~Live ev u a z.
Theorem Yga9 h op ev:
(op=241 \/op=242) ->let f0:=YaA op in
Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->mapped h ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgTd s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Yga8 h f0 ev.
Proof.
intros Op f0 E Ga Root Mh Before After Safe(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Cold&Site&Ext&Sender&Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive")by tauto.
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb0(Yi f0))h YiW en).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Addr:Ya en(strlit "addr")(ev+n2w 240)%w).
{ exact(Yga5 op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args _ ls rt At Here Enter). }
exfalso;apply Lost.
refine(Y13 en z val(Live ev rec a)Mx Run(fun u v=>YkT ev rec a u v Fr Gap Clear Before After) (fun u I=>proj2(proj2 I))
(fun u v=>Yga7 ev rec a u v Fr Gap Clear Before After)_).
intros b l ty v y Ent Body.
assert(AtEn:Live ev rec a en)by exact(YkT ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX).
assert(Call:YN YiW(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
exact(Safe rec a _ _ en b l ty v y Fr Gap Clear Call Path AtEn Ent Body(Yga6 en ev bs tx b l ty Mx Fr Addr Ent)).
Qed.
End Loss.
End QbbY.
Module Q37.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV QfM QTS QbYF QbYB Qyq Qar QT Qag QU Qfa QajE QRg Qan Qap Qaj QaD QgB QQ Qa6 Qfq Qab Qai QJ QaV Qaa QN QbGP QbGU QG Qaz QbXr Qty Qea QmH Qyh QaU Qao Qam QIy Qo3 Qh7 Qye Qi2 QZ Qb0 Qkh Qk7 QbK Qau QY Qbn Qfb Q1z Qbp.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YRr(s t:S)ev rec:Yaz s ev rec ->w2n rec+104<=w2n ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->record_words s t rec.
Proof.
intros St Gap Keep i I;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt ev);lia);pose proof(YcE s ev rec St);lia.
Qed.
Lemma Yqt(s x t:S)rec:record_words s x rec ->record_words x t rec ->record_words s t rec.
Proof. intros A B i H;exact(eq_trans(B i H)(A i H)). Qed.
Lemma Y3Y(start x z:S)site ev rec args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->record_words x z rec.
Proof.
intros Cs Root Here Mx Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
intros i I;unfold Yj;apply Hz.
all:pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;try(intro Eq;apply(f_equal w2n)in Eq);rewrite ?Yq in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgaA input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcE x ev rec St)as Low.
intros i I;unfold Yj.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(Yfep input ctxt s0 k sys sys en z target v(rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Q37.
Module QU7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbbW QZc QbbE QbW5 Q1z QbbY Q7T QIy Q37 QTS Qar QY QT QU Qkd Qb0 Qap QaD QaZ QCF QQ Qfb Qab QJ Qac Qah Qby Qadl QN Qa5 QkL QSw QaR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YnY:=[Var Local(strlit "contract_address"):exp 64].
Definition YtS:=panLang.Call(Some(None,None))(strlit "warm_address")YnY.
Definition YgaB:=match YgO with Seq _ rest=>rest|_=>panLang.Skip end.
Lemma YgaC:YgO=Seq YtS YgaB.
Proof. reflexivity. Qed.
Theorem YgaD(x t:S)ev rec a ca:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya x(strlit "contract_address")ca ->Yw7 x(Yaa(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YtS,x)=(None,t) ->YeT x t bs tx msg fence first/\Live ev rec a t/\record_words x t rec/\
(forall q,scratchStart<=w2n q ->memory t q=memory x q).
Proof.
intros M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write.
unfold YtS in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YnY p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YnY extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a YnY p l sh _
M Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body I(ex_intro _ ca(conj Arg Safe)))as((Wz&Dz&Lz) &Bg).
destruct(YgTK x z ev YnY p l sh val bs pl rows n bo arr tx log buf msg fence first ca
M Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split.
{ assert(Self:YuH x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split|split]|exact(conj Bf Ga)].
- intros owns R;exists owns;auto.
- exact(conj(proj1(proj2 Wa))(conj(proj1(proj2(proj2 Wa)))eq_refl)).
- split;intros;assumption.
- exact Lx. }
pose proof(Y4q x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a YnY p l sh _
M Fr Gap Cls Before After Self Enter Body I(ex_intro _ ca(conj Arg Safe)))as Back.
intros owns R;destruct(proj1(proj1(proj1 Back))owns R)as(more&Rz&Ext).
exists more;exact(conj(Yhg z(set_locals(locals x)z)bs tx msg fence first more eq_refl Rz)Ext). }
split;[|exact(conj(YRr x z ev rec(proj1(proj2 Wa))Gap High)High)].
refine(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z(set_locals(locals x)z)Fr Gap Cls Before After eq_refl eq_refl eq_refl _).
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
Qed.
Definition YgaE(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post YgO u/\Yl u=Yl post/\
evaluate(YtS,u)=(None,w) /\reached after_sender post YgaB w/\
Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\
record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\
evaluate(YgaB,w)=(o,final) /\Yl last=Yl final.
Theorem YgaF(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya post(strlit "contract_address")ca ->Yw7 post(Yaa(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->Yga0 post last o ->YgaE post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow(owns&R&Own) (u&final&At&Eq&Loc&Run&Exit).
pose proof(path_mapped _ _ _ _ M At)as Mu.
rewrite YgaC in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w&Warm&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold YtS in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(YjE(YtS,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya;rewrite Loc by discriminate;exact Key).
assert(SafeU:Yw7 u(Yaa(memory u)ev 168)ca).
{ change(Yw7(Yl u)(Yaa(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
destruct(YgaD u w ev rec _ ca Mu Fr Gap Cls Before After KeyU SafeU Lu Warm)as(Pres&Lw&Rec&High).
destruct(Pres owns(Yhg post u bs tx msg fence first owns Eq R))as(more&Rw&Ext).
exists u,w,final;refine(conj At(conj Eq(conj Warm(conj _(conj _(conj Lw(conj _(conj _(conj(ex_intro _ more(conj Rw(Ext ca 24 Own)))(conj Tail Exit)))))))))).
- rewrite YgaC in At;exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm)).
- unfold Ya;rewrite(YhL _ _ _ _ Warm);exact KeyU.
- intros i I;unfold Yj;rewrite<-(f_equal memory Eq:memory u=memory post);exact(Rec i I).
- intros q Q;rewrite<-(f_equal memory Eq:memory u=memory post);exact(High q Q).
Qed.
End Loss.
End QU7.
Module QbbZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QU7 QT QU QWN QQ Qfb Qbk QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition YTd:=match YgaB with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YgaG:YgaB=DecCall(strlit "alive")One(strlit "is_account_alive")YnY YTd.
Proof. reflexivity. Qed.
Theorem YgaH(s t:S)r ca:mapped s ->Ya s(strlit "contract_address")ca ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YgaB,s)=(r,t) ->exists ls z val last,let en:=set_locals ls(dec_clock s)in
let post:=set_var(strlit "alive")val(set_locals(locals s)z)in
reached YgaB s(Yi guestFn_is_account_alive)en/\
Ya en(strlit "addr")ca/\
evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return val),z) /\
reached YgaB s YTd post/\Ya post(strlit "contract_address")ca/\
evaluate(YTd,post)=(r,last) /\Yl t=Yl last.
Proof.
intros M Key Flow Bind;rewrite YgaG in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "is_account_alive")YnY b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One/\shape_of val=rt/\
evaluate(YTd,set_var(strlit "alive")val(set_locals(locals s)z))=(r,last) /\
Yl t=Yl last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ pose proof Entry as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[YnY extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QWN.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWN.YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeH(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(YjE(b,set_locals ls(dec_clock s))(proj1 M)(Yr4 s _ YnY b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
End QbbZ.
Module Qbba.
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
Import QbH QT Qa2 Qax QRg Qdk Qco QbL QQ Qfl QfE Qg2 QaS Qcn QJe QN.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Example paid_opt_frame_globals:call_global_check(strlit "ev")(enabled(YFr(strlit "ev")))(Yi guestFn_get_account_optional)=true/\
call_global_check(strlit "cur_cont")(enabled(YFr(strlit "cur_cont")))(Yi guestFn_get_account_optional)=true/\
call_global_check(strlit "evm_empty")(enabled(YFr(strlit "evm_empty")))(Yi guestFn_get_account_optional)=true/\
call_global_check(strlit "frame_mem_ptr")(enabled(YFr(strlit "frame_mem_ptr")))(Yi guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example paid_opt_scratch_check:arena_check Yde6(Yi guestFn_get_account_optional)=true.
Proof. vm_compute;reflexivity. Qed.
Example paid_opt_heap_checks:YjY[] (Yi guestFn_get_account_optional)=true/\Yhm(Yi guestFn_get_account_optional)=true/\
excludes_site Yl1 Ymb(Yi guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgaI {F}(s t:state 64 F)sp v:mapped s ->YlP sp(globals s) ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return v),t) ->YlP sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoE Yqn(@YsC(YlP sp)F) (@YCP(YlP sp)(YUm sp)F)Yde5 Yde3(Yde4 sp))as Env.
exact(YpQ _(YUm sp)_ Env _ paid_opt_scratch_check s t _ M Sp Run Logic.I).
Qed.
Theorem YgaJ {F}(s t:state 64 F)r:code s=Yh ->evaluate(Yi guestFn_get_account_optional,s)=(r,t) ->forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros C Run k K;destruct paid_opt_frame_globals as(G1&G2&G3&G4).
destruct K as[->|[->|[->| ->]]].
- exact(YbI _ _(@YmU F _)_ G1 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G2 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G3 s t r C Run).
- exact(YbI _ _(@YmU F _)_ G4 s t r C Run).
Qed.
Theorem YgaK {F}(s t:state 64 F)low ret:code s=Yh ->YaJ low(globals s) ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run;destruct paid_opt_heap_checks as(A&B&Cc).
exact(Yhw _ s t low ret C A B Cc Init Run).
Qed.
End Qbba.
Module Qbbb.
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
Import Qeb QaB Qcy Qar QT QU QQ Qn5 QML Qab QiQ QJ Qgl Qac QnS QaI QN QaQ QbZZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation S:=(state 64 F).
Local Abbreviation TK:=(fun x:S=>Ye6 x tx 8 20).
Local Abbreviation BK:=(fun x:S=>Ye6 x bs 72 20).
Variables(root:prog 64)(start:S).
Hypothesis Map:mapped start.
Variable P:S->Prop.
Hypothesis Frame:forall x y,RM x ->Yl y=Yl x ->P x ->P y.
Hypothesis Tx:forall x y key,RM x ->RM y ->mapped x ->TK x key ->Ya x(strlit "addr")key ->evaluate(YdZ 8 "addr",x)=(None,y) ->P x ->P y.
Hypothesis Block:forall x y key v,RM x ->RM y ->mapped x ->BK x key ->Ya x(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,x)=(Some(panSem.Return v),y) ->P x ->P y.
Hypothesis Witness:forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->P x ->RM y/\P y.
Lemma YgaL(s t:S):RM s ->Yl t=Yl s ->P s ->RM t/\P t.
Proof.
intros R E I;exact(conj(Ycm s t _ _ _ _ _ _ _ _ _ _ _ _ E R)(Frame s t R E I)).
Qed.
Lemma YgaM(s t:S)key:RM s ->mapped s ->TK s key ->BK s key ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->P s ->RM t/\TK t key/\BK t key/\P t.
Proof.
intros R M K B A Run I.
destruct(Yg9Q s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 key(or_introl eq_refl)ltac:(cbn;lia)M R K A Run)as(T&Kt).
exact(conj T(conj Kt(conj(YgVl s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R B(or_introl eq_refl)M A Run)(Tx s t key R T M K A Run I)))).
Qed.
Lemma YgaN(s t:S)key ret:reached root start block_lookup_tail s ->RM s ->BK s key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->P s ->RM t/\P t.
Proof.
intros Visit Tables Phase Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Same|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(YgaL s t Tables Same I).
- destruct(YgaL s mark Tables Entry I)as(Rm&Im).
pose proof(path_mapped _ _ _ _ Map AtMark)as Mm.
pose proof(YnK s mark bs 72 20 key Entry Phase)as Bm.
destruct(Yg9R mark marked bs pl rows n bo arr tx log builder msg fence first
key value Mm Rm Bm Key Write)as(Rz&_).
destruct(YgaL marked before Rz Next(Block mark marked key value Rm Rz Mm Bm Key Write Im))as(Rb&Ib).
destruct(Witness before done_ ret AtWitness Rb Read Ib)as(Rd&Id).
exact(YgaL done_ t Rd Exit Id).
Qed.
Theorem Y8w(s t:S)key ret:reached root start(Yi guestFn_get_account_optional)s ->RM s ->TK s key ->BK s key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->P s ->RM t/\P t.
Proof.
intros Visit Tables Phase B Addr Run I.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmT(Yi guestFn_get_account_optional)).
destruct(YaD(YdZ 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgaM s u key Tables Ms Phase B Addr Mark I)as(Ru&Ku&Bu&Iu).
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(YgaL u t Ru Same Iu).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
destruct(YgaL u mark Ru Entry Iu)as(Rm&Im).
destruct(YgaM mark marked key Rm Mm(YnK u mark tx 8 20 key Entry Ku)
(YnK u mark bs 72 20 key Entry Bu)AddrM MarkM Im)as(Rz&_&Bz&Iz).
destruct(YgaN marked last key value AtBlock Rz Bz(YDM mark marked key AddrM MarkM)Read Iz)as(Rl&Il).
exact(YgaL last t Rl Exit Il).
Qed.
End Account.
End Qbbb.
Module Qbbc.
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
Import Qeb QbMa QbMb QbMc Qbbb Qcy Qar QY QT QU QnK QaH QQ QJ Qac QnS QaI QaR QN Qaq Qas QK9 QaQ Qae Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YB b len a ->memory y a=memory x a) ->P x ->P y.
Lemma YgaO(s t en fin:S)base off key ret:mapped s ->Yl en=Yl s ->Yl t=Yl fin ->Ye6 s base off 20 key ->
(forall tab,Yan s base off tab ->YfxP en bs tx tab/\Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Own s/\P s ->Own t/\P t.
Proof.
intros M Entry Exit(hp&r&H&Slot&R&W&Q)Pick Key V Body(Tables&I).
destruct(Pick _ Slot)as(A&T).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Target:mark_key en(Yx r)key).
{ exists hp,r;split;[change(Yo(Yl en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(Yib s en hp r Entry R)(or_intror Q))). }
destruct(YfxR en fin bs tx msg fence first _ key(n2w 1)ret O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables)A(YfxL en O _ key Target)T Key V Body)as(Final&Protected&_).
split;[exact(YuU fin t bs tx msg fence first O Exit Final)|].
refine(Carry s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
Theorem YgaP root(start s t:S)key ret:mapped start ->reached root start(Yi guestFn_get_account_optional)s ->RM s ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x/\P x ->RM y/\Own y/\P y) ->Own s/\P s ->RM t/\Own t/\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(Y8w bs pl rows n bo arr tx log builder msg fence first root start Map(fun x=>Own x/\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0&I0);split;[exact(YuU x y bs tx msg fence first O E O0)|].
exact(Carry x y(fun b len a _ _=>f_equal(fun st:S=>memory st a)E)I0).
- intros x y addr(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(Ylk x y 8 "addr" tx(Yx row)addr(proj1 M)Ts Slot A Mark)as(en&fin&rv&T&Arg&V&Entry&Body&Exit).
refine(YgaO x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yj(Yl en)tx 8=Word(Yx row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(YoV x y bs(Yx row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(YgaO x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
End Qbbc.
Module Qbbd.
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
Import Qbbc QT QU QQ Qs4 QJ QnS QaI QaR QN QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem resident_frozen {F} root(start s t s0:state 64 F)base key ret bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start(Yi guestFn_get_account_optional)s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->YGF root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
refine(YgaP bs pl rows n bo arr tx log builder msg fence first owns BsR TxR MsgR(frozen owns base s0) (frozen_owned owns base s0)root start s t key ret Map Visit Tables Phase Block Addr Run _(conj TablesO Fz)).
intros x y v Hit Rx Read Own;exact(Witness x y v Hit(conj Rx Own)Read).
Qed.
End Qbbd.
Module Qbbe.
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
Import QbMW Qij QlS QcI Qjp QbTj Qbbd Qcy QT Qag QU Qan Qaj QlU QOL QQ QbS Qs4 QWq Qab Qai QmQ Qaf QJ Qb8 QnS Qaa QNq QaI QaR QNe QN QG Qae QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgaQ input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Ykk input ctxt initial k sys after_block_read en D Sys(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(q' &oo&ff&ww&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Hh,Hq;rewrite Hq in Hh;injection Hh as<-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
destruct(QOL.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nb&B&Nb&Prior).
rewrite Bs in B;injection B as<-.
destruct(Yxk input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)as(other&Hother&_&_&_&_&_&_&BK).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf5z en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfx2 ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen(Yi guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgJg s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ Dom B _).
- exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtY s hp item Ready b len Seg);lia.
Qed.
End Qbbe.
Module Qbbf.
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
Import Qeb QaB QT QU QbEa Qaj QQ QbS QML Qab Qai QJ Qgl Qac Qbm QnS Qaa QaI QN QnQ QG QaQ Qaid Qaj7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Definition optional_tail_h:=YmT(Yi guestFn_get_account_optional).
Theorem YgaR input ctxt s0 k en result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account_optional)en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Ye6 en tx 8 20 target ->Ya en(strlit "addr")target ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->memory result addr=memory en addr.
Proof.
intros D start Visit R Phase Key Sp Cap Floor U P Run Low.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Visit)as M.
pose proof Run as Run0.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")optional_tail_h en result rv eq_refl Run)as(after&Mark&Tail).
destruct(Yg9Q en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M R Phase Key Mark)as(Ra&Next).
pose proof(Ydc0 en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark addr Floor)as H1.
pose proof(Yddn en after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target R(or_introl eq_refl)M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")Yw1)by(unfold Yw1;cbn[List.map List.In];tauto).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 en after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Key).
assert(AtTail:reached(Yi guestFn_get_account_optional)en optional_tail_h after).
{ rewrite(proj1 installed_account_marks);exact(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Mark)). }
assert(Ma:mapped after)by exact(path_mapped _ _ _ _ M AtTail).
destruct(Yya _ _ after result target rv AtTail(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- rewrite<-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycm after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yg9Q m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 target(or_introl eq_refl)ltac:(cbn;lia)M2 Rm(YnK after m tx 8 20 target Fm Next)K2 Write)as(Rz&_).
pose proof(Ydc0 m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write addr Floor)as H2.
pose proof(Yddn m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(or_introl eq_refl)M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(Yl m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ya6 _ _ _ _ _ _ _ _ Where Run0 Read)as Tl.
pose proof(YfaA input ctxt s0 k z last target v addr sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Visit Where)Rz K3 Sz Cap Floor U P Read ltac:(lia))as Hb.
rewrite<-H1;change(memory(Yl result)addr=memory(Yl after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qbbf.
Module Qbbg.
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
Import Qeb QbXs Qbbb QT QU Qan Qaj QOL QQ QbS Qab Qai QJ QnS Qaa QaI QNe QN Qas QG QaQ Qbq QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgaS input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YgSM bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YgSM bs pl rows n bo arr tx log builder msg fence first).
pose proof(@paid_trans HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(paid_frame bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
pose proof R as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybn x tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Ylk x y 8 "addr" tx(Yx item)addr(proj1 Mx)TG Slot A Mark)as(en&fin&ret0&Tab&Key&V&Entry&Body&Exit).
exact(YgSO bs pl rows n bo arr tx log builder msg fence first x y en fin _ _ _ R T Mx Entry Exit(or_intror(or_introl(proj2 Slot)))Tab Key V Body).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(YgSQ bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YgSN bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qbbg.
Module Qbbh.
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
Import QwN Qbbb Qaiy QT QU Qan Qaj QgB Qr1 QQ Qab Qai QJ QaV QeI QnS QN QG Qaz QaQ QXJ Qaj1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgaT input ctxt s0 k sys s t rv key lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->YdR t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor Low(R&C&Idx)Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
set(buf:=YE bs).
refine(Y8w bs pl rows n bo arr tx log builder msg fence first main sys Ms(fun x=>YfR x tx buf/\YbZ x bs tx)_ _ _ _ s t key rv Site R Tk Bk Addr Run(conj C Idx)).
- intros x y _ E(A&B);exact(conj(Yi9 x y _ _ E A)(YdO x y _ _ E B)).
- intros x y a Rm _ Mx Q A Mark(Cache&_&Bl).
pose proof(Y2E x y bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" a Rm Cache(or_introl eq_refl)eq_refl Mx A Mark)as Cy.
pose proof(Y6K x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" a Rm Bl(or_introl eq_refl)Mx A Mark)as By.
destruct(Yg9Q x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 a(or_introl eq_refl)ltac:(cbn;lia)Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Cy|split;[exists hp,r;auto|exact By]].
- intros x y a v Rm _ Mx Q A Mark(Cache&Ac&_).
pose proof(YddV x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
pose proof(Ydbs x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mark)as Cy.
destruct(Yg9R x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Cy|split;[exact Ay|exists hp,r;auto]].
- intros x y v Hit Rx Read(Cache&Index).
pose proof(YaO _ _ _ _ Hit)as End;rewrite Read in End;cbn[snd]in End.
exact(YddZ input ctxt s0 k sys x y lower bs pl rows n bo arr tx log builder msg fence first buf v
D Sys Hit U P Rx Index Cache Low Floor Read ltac:(lia)).
Qed.
End Qbbh.
Module QZl.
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
Import QaA Qb6 Qbbd QT QU Qan Qaj QOL QQ QbS Qs4 QWq Qab Qai QJ QiI QnS Qaa QNq QaI QaR QNe QN QG QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->forall O:word 64->N->Prop,Y7 s bs tx msg fence first O ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5z en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
exact(resident_frozen(Yi guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
Qed.
Theorem YgaU input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yb8 s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
apply(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
exact(proj1(proj2(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88))).
Qed.
End QZl.
Module Qbbi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA Qbbf Qbbh QZl Qb5 QT QU Qan QZ Qap QajJ QdE Qa6 Qfq QbZa Qai QJ QaV Qby QnS Qaa QN Qaq QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import alignment.
Local Opaque guestAst Yh evaluate.
Theorem YgaV input ctxt s0 k sys en t target rv child sp lower bs pl rows n bo arr tx log builder msg fence first rowA rowB:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let opt:=Yi guestFn_get_account_optional in
reached QG.entry_call start main sys ->reached main sys opt en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yet en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Ye6 en tx 8 20 target ->Ye6 en bs 72 20 target ->YH child ->Ydc en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(opt,en)=(Some(panSem.Return rv),t) ->Yet t bs pl rows n bo arr tx log builder msg fence first/\
exists a b,Ydc t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros D start main opt Sys Site U P Time Floor Order(Ix&Handles)Key Tk Bk Fr(_& (floor&Rows) &Links)Sp Cap Run.
pose proof(proj1 Ix)as R.
pose proof(YgaT input ctxt s0 k sys en t rv target lower bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Time Floor ltac:(pose proof(proj1 Order);lia)Ix Tk Bk Key Run)as It.
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
pose proof(YaO _ _ _ _ Site)as End;rewrite Run in End;cbn[snd]in End.
assert(Low:lower<=clock t)by lia.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Low Floor target Tk Bk Key R O R BsR TxR MsgR P88)as(_&_&Keep).
pose proof R as(hp&_&_&_&Hp&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
assert(W:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory en)msg off).
{ intros off Fit;unfold Yaa;apply f_equal;apply Keep;split.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold QajJ.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F&B&Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YgVn input ctxt s0 k en t rv lower bs pl rows n bo arr tx log builder msg fence first child target sp
D At U P Low(conj F(conj B Align)) (conj R(conj Links(ex_intro _ floor(ex_intro _ rowA(ex_intro _ rowB(conj Fit Rows))))))
(or_intror Tk)Key(or_intror Bk)Sp Cap Run)as(_&stop&a&b&_&New).
exists a,b;split;[exact(proj1 It)|split;[exists stop;exact New|]].
assert(High:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory en)child off).
{ intros off Bound;unfold Yaa;apply f_equal.
apply(YgaR input ctxt s0 k en t target rv(child+n2w off)%w sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Tk Key Sp);try assumption;rewrite Yq by lia;lia. }
unfold Ybg;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qbbi.
Module Qbbj.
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
Import QaA Qb8m QbTj QZl QT QU Qb8r QBg QsD Qan Qai Qaf QJ QnS QaI QN Qaq QG QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgaW input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yum s bs pl rows n bo arr tx log builder msg fence first L ->Yao t bs pl rows n bo arr tx log builder msg fence first/\
Yum t bs pl rows n bo arr tx log builder msg fence first L/\
frozen(YGq(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(Yf46 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YGq(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post&Own&Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(YgJg s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf47 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
End Qbbj.
Module Qbbk.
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
Import QaA Qb91 QbMg Qbbb QT QU Qan Qaj QOL QQ QbS Qab Qai QJ QnS Qaa QaI QNe QN QG QaQ QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgaX input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yfxa bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=Yfxa bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Yfxb HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(Yfxc bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(Yfxc bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
refine(Join s x y I _).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Be&_).
refine(Yfxd bs pl rows n bo arr tx log builder msg fence first x y R T Dom Be _ _).
+intro a;exact(Yfa8 x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark tx 72 a(or_introl(or_intror(conj eq_refl eq_refl)))).
+intros hp;exact(Yf5C x y bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)hp(Build_record_table 8 20 24 32)"addr" addr R(or_introl eq_refl)Mx A Mark(or_introl eq_refl)).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(Yfxg bs pl rows n bo arr tx log builder msg fence first x y v R T Mx Mark)).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(Yfxe bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qbbk.
Module Qbbl.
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
Import QbTj QbTk Qb8q Qbbj Qbbk QT QU Qb8r Qsq Qan Qr8 QaD Qai Qaf QJ QnS QN Qaq QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgaY input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yo s hp ->Yf4O s t tx hp ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
destruct(YgaW input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(YgJg s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&Ptr&Grow&_).
pose proof(Yc3 t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf4P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YgJj s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists log,YJ;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
Theorem YgaZ input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YgaX input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_&_&_&_&Keep).
destruct RM as(hp&_&_&_&H&_).
exact(YgaY input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H(Keep hp H)).
Qed.
End Qbbl.
Module Qbbm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV QfM Qbba QbW5 Q1z Qb6 Qbbe Qbbf Qbbg Qbbi QZl Qbbl QbYB Qyq Qar QY QT QU Qan QZ Qap Qaj QaD QQ Qa6 Qab Qai QJ QaV QnS Qaa QN QkC QG Qd3 Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem Ygaa input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account_optional)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->Ye6 en tx 8 20 target ->Ye6 en bs 72 20 target ->C en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->Yb8 en z bs tx msg fence first/\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Kp Kb(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(YgaV input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Kp Kb Fr Linked Sp ltac:(lia)Run)as(Iz&aa' &ak' &Lz).
pose proof(YgaU input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)as Own.
assert(R:YeT en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YgaR input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
destruct(proj2(YgaS input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W&Rest).
split;[exact Own|split;[exact High|]].
pose proof(YgaJ en z _(proj1 M)Run)as Keys.
pose proof(YgaI en z sp ret M Sp Run)as Sz.
split.
- split.
+split;[exact(Yqf o en z _ _ _ _ _ Reg R)|].
refine(YgT9 en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+split.
2:{ refine(conj(conj Iz Rest)(Yql o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
*intros L I;exact(YgaZ input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
*intros ws item key I.
destruct Layout as(w&row&L&Work&_&_&_&Original&_).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(YgaQ input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+refine(YiV en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yj;apply High;pose proof Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold YmO in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ga as(hp&fp&top& (H&Fp&St) &Base&Hi&L&Le&Up&_&Af&As).
rewrite Sp in St;injection St as<-.
destruct(proj1(proj1 Iz))as(stop&_&_&_&Hz&Al&Lim&_).
destruct(YgaK en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(next&Ptr&Grow&_).
unfold Yo in Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists stop,fp,sp;split.
*split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
*exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qbbm.
Module Qbbn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbe QCV QbZc Q1z QbbY Qbbm Qyq Qar QT QU Qan Qap Qaj QaD QQ Qa6 QSw Qab Qai QJ Qah Qaa Qm3 QaR QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Theorem Ygab input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
Held en ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Held z/\C z/\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 x bs tx msg fence first owns)by(exact(Yi0 en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YUH x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
destruct(Ygaa input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Tk Bk Lx B)as(Res&High&Mid).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
{ exists owns;split;[|exact Own].
refine(Yhg last _ bs tx msg fence first owns _ _);[reflexivity|].
refine(Yi0 y last bs tx msg fence first owns(Res owns Rx)Dom Byte _ _).
- intros key _;rewrite(f_equal snd Data:globals last=globals u);reflexivity.
- intros q _;exact(f_equal(fun m=>m q)(f_equal fst Data)). }
split;[apply(Move y);assumption|].
intros q Small;transitivity(memory y q);[exact(f_equal(fun m=>m q)(f_equal fst Data))|exact(High q Small)].
Qed.
End Qbbn.
Module Qbbo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QCV QbbZ QZc QU7 QbbE Q1z QbbY Qbbn Qyq Qar QT QU Qfa Qb0 Qan Qap QaD QQ Qa6 QSw Qab Qai QJ Qac Qaa QaR QN QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygac(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YTd v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YTd,v)=(o,final) /\Yl last=Yl final.
Theorem Ygad input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgaE s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->Ygac post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&_&High& (owns&R&Own) &Run&Exit).
destruct(YgaH w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj Eval(eq_trans Exit End))))))).
- exact(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcE s ev rec St)Q))).
- exists more;exact(conj(Yhg z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qbbo.
Module QMK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH QbW5 Q1z QRi QNO QbXy QbXz QTS Qar QY QT Qap QaL QaG QbU QaF QbK Q0E QaD QUH QdE Qhy Q4s Qby Qm3 QaR QN Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition gas_step(x z:S)ev:Prop:=globals z=globals x/\memaddrs z=memaddrs x/\be z=be x/\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory z a=memory x a).
Lemma Ygae(x z:S)ev r:code x=Yh ->YF x ev ->evaluate(Yi guestFn_charge_state_gas,x)=(r,z) ->gas_step x z ev.
Proof.
intros M A Run;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(conj(YfZe x z r M Run)(conj D(conj B(YGH x z ev _ YbNz r M A(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run)))).
Qed.
Lemma gas_store(x z:S)ev dst val:Yvv[64;72;192]dst val=true ->YF x ev ->evaluate(panLang.Store dst val,x)=(None,z) ->gas_step x z ev.
Proof.
intros Safe Ev Run.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAq _ _ _ x ev ptr v Safe Ev A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(conj(proj2(Ybl _ _ _ _ Run))(conj D(conj B(fun addr Far=>proj2(proj2(YbK _ _ _ _ _ _ A V Run))addr(Far i In))))).
Qed.
Lemma Ygaf ev rec(x z:S):YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->gas_step x z ev ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w z/\
(forall q,w2n rec<=w2n q ->(forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w) ->memory z q=memory x q) /\
(forall owns,Y7 x bs tx msg fence first owns ->Y7 z bs tx msg fence first owns).
Proof.
intros Fr Gap Before After(G&D&B&W) ((Wa& ((Rows&Cache) &aa&ak&Linked) &Tx&Saved) &Bf&Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>64 ->i<>72 ->i<>192 ->Yj z ev i=Yj x ev i).
{ intros i Bound N1 N2 N3;unfold Yj;apply W;intros j J Eq.
apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
assert(High:Ypo x z ev).
{ intros a A;apply W;intros i I;apply YdFG;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->Yj z ev i=Yj x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ split;[intros q _;exact(W q)|].
intros owns R;exact(Yi0 x z bs tx msg fence first owns R D B ltac:(intros;now rewrite G)Low). }
split.
2:{ split.
- unfold Yad,Yaa in Bf|-*;unfold Yj in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold Y8,YaK;rewrite G;exact Ga. }
split.
- refine(proj1(YgSc s x bs tx msg fence first ev rec(ev+n2w 112)%w Fr Gap _ x z G D B _(conj Wa(YBX x x eq_refl)))).
+intros i I Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn[YjD List.In]in I;lia.
+intros a Away;apply W;intros i I;apply Away;cbn[YjD List.In]in*;tauto.
- split.
+split.
*split.
-- intros L Seed;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
*exists aa,ak;exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)D B Low Handles).
+split;[exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)D B Low)|].
exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End QMK.
Module QNP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbZ QMK QU7 QT Qkd QaL QbU QaF QaZ QCF QUH QQ Qbk Qab QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition YGc:=DecCall(strlit "deployable")One(strlit "account_deployable")YnY gc_t2.
Definition Ygag k:=k=strlit "contract_address" \/k=strlit "sender_address".
Definition YZz(s t:S):=forall k,Ygag k ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Definition Ygah(s t:S)ev r:=gas_step s t ev \/exists u last,reached YTd s YGc u/\gas_step s u ev/\YZz s u/\
evaluate(YGc,u)=(r,last) /\Yl t=Yl last.
Lemma Ygai(s u t:S)ev:gas_step s u ev ->gas_step u t ev ->gas_step s t ev.
Proof.
intros(G&D&B&W)(G' &D' &B' &W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun q I=>eq_trans(W' q I)(W q I))))).
Qed.
Definition Ygaj ev(p:prog 64):=forall(s t:S)r,mapped s ->YF s ev ->
(r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(p,s)=(r,t) ->gas_step s t ev/\(r=None ->YZz s t).
Lemma Ygak ev args:Ygaj ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Act F E;split.
2:{ intro Eq;subst r;intros k _;now rewrite(YhL _ _ _ _ E). }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
destruct(clock s=?0)in E;[(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 M)charge_lookup L)as ->.
destruct(evaluate(Yi guestFn_charge_state_gas,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(Ygae(set_locals ls(dec_clock s))z ev o(proj1 M)Act Body)as Step.
destruct o as[[| | | |v|tag ex|evt]|];try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)|];injection E as _<-;exact Step.
- injection E as _<-;exact Step.
Qed.
Lemma Ygal ev k e:~Ygag k ->Ygaj ev(Assign Local k e).
Proof.
intros Ne s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)end.
injection E as<- <-;split;[repeat split;intros;reflexivity|].
intros _ name H;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.
Lemma Ygam ev dst val:Yvv[64;72;192]dst val=true ->Ygaj ev(panLang.Store dst val).
Proof.
intros Safe s t r M Act F E.
assert(r=None).
{ pose proof E as B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval s dst)as[[[ptr]| |]|],(eval s val)as[v|];try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate B).
destruct(mem_stores _ _ _ _)in B;[injection B as<- <-;reflexivity|destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate B]. }
subst r;split;[exact(gas_store s t ev dst val Safe Act E)|].
intros _ k _;now rewrite(proj1(Ybl _ _ _ _ E)).
Qed.
Lemma Ygan ev p q:Ygaj ev p ->Ygaj ev q ->Ygaj ev(Seq p q).
Proof.
intros P Q s t r M Act F E.
destruct(seq_split _ _ _ _ _ E)as[(u&A&B)|(N&A)].
- destruct(P s u _ M Act(or_introl eq_refl)A)as(U&L).
assert(Au:YF u ev)by(unfold YF;rewrite(proj1 U);exact Act).
destruct(Q u t r(YQ _ _ _ _ A M)Au F B)as(V&K).
split;[exact(Ygai _ _ _ ev U V)|].
intros Eq k H;exact(eq_trans(K Eq k H)(L eq_refl k H)).
- exact(P s t r M Act F A).
Qed.
Lemma gas_if ev c p:Ygaj ev p ->Ygaj ev(If c p panLang.Skip).
Proof.
intros P s t r M Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E).
destruct(negb _)in E;[exact(P s t r M Act F E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;repeat split;intros;reflexivity.
Qed.
Definition Ygao ev(p:prog 64):=forall(s x t:S)r,mapped s ->YF s ev ->reached YTd s p x ->gas_step s x ev ->YZz s x ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(p,x)=(r,t) ->Ygah s t ev r.
Lemma Ygap ev p q:Ygaj ev p ->Ygao ev q ->Ygao ev(Seq p q).
Proof.
intros P Q s x t r M Act Site X K F E.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ax:YF x ev)by(unfold YF;rewrite(proj1 X);exact Act).
destruct(seq_split _ _ _ _ _ E)as[(u&A&B)|(N&A)].
- destruct(P x u _ Mx Ax(or_introl eq_refl)A)as(U&L).
exact(Q s u t r M Act(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ A))
(Ygai _ _ _ ev X U)(fun k H=>eq_trans(L eq_refl k H)(K k H))F B).
- left;exact(Ygai _ _ _ ev X(proj1(P x t r Mx Ax(or_intror F)A))).
Qed.
Lemma Ygaq ev k sh e q:~Ygag k ->Ygao ev q ->Ygao ev(Dec k sh e q).
Proof.
intros Ne Q s x t r M Act Site X K F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|]eqn:A in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
destruct(bool_decide _)eqn:H in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(u:=st)in E end.
destruct(evaluate(q,u))as[o z]eqn:Run in E;injection E as -> <-.
assert(Loc:YZz s u).
{ intros name I;unfold u;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|exact(K name I)]. }
destruct(Q s u z r M Act(reached_child _ _ _ _ _ _ Site(dec_run _ _ _ _ _ _ A(proj1(bool_decide_spec _)H)))X Loc F Run)as[G|(m&last&Visit&V&L&R&End)].
- left;exact G.
- right;exists m,last;exact(conj Visit(conj V(conj L(conj R End)))).
Qed.
Theorem Ygar ev:Ygao ev YTd.
Proof.
apply Ygaq;[unfold Ygag;intros[H|H];discriminate H|].
apply Ygap.
- apply gas_if,Ygan;[apply Ygal;unfold Ygag;intros[H|H];discriminate H|apply Ygak].
- apply Ygaq;[unfold Ygag;intros[H|H];discriminate H|].
apply Ygaq;[unfold Ygag;intros[H|H];discriminate H|].
apply Ygap;[apply Ygam;vm_compute;reflexivity|].
change(Ygao ev YGc).
intros s x t r M Act Site X K F E;right;exists x,t;exact(conj Site(conj X(conj K(conj E eq_refl)))).
Qed.
End QNP.
Module Qbbp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbbo QMK QZc QNP QbbG Q1z QIy Qar QY QU QZ Qap Q0E QaD QQ Qab QJ Qac Qaa QaR QN Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygas(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YGc v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
evaluate(YGc,v)=(o,final) /\Yl last=Yl final.
Lemma YQP(post v t:S)ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev ->
(forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev ->
(forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj t ev i=Yj post ev i).
Proof.
intros(_&End&_)Gap High(_&_&_&Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+apply High;lia.
+intros j J Eq;subst q;cbn in J;rewrite Yq in I by lia;lia.
- intros i I;unfold Yj;rewrite Keep.
+apply High;rewrite Yq by lia;lia.
+intros j J Eq;apply Qa5.Yds in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Theorem Ygat post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygac s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yv3 ev rec v last) \/Ygas post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ygar ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YQP post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:Yv3 ev rec v final).
{ refine(YgZ0 ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[YjD List.In]in*;tauto. }
exact(YwF ev rec v final last Back(YJO ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YQP post v u ev rec Fr Gap High Move)as(Rec&Fields).
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qbbp.
Module QSa.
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
Import QaA QbSB QbSC QHf QY QBg QMj Qsq Qr8 Qn9 QbAa QfQ QaD QkZ Qd6 Qbh QaI QN Qaq Qas QbSD QCV QRi QbW5 QkL QIy Qb6 QbXz QcI Qjp Qty Qar Qap QaU QaF Qan Qae QFy Qb0 Qt2 Qgv QkJ QbK Qau Qmj QRV QakO QaQ QaW Qea QlH Qbq Qa9 Qk3 QbbE Qad Qce QZ Qby.
Open Scope N_scope.
Local Opaque Yh evaluate.
Record fresh_output {F}(x z:state 64 F)(hp stop:word 64):Prop:={
fresh_old:Yo x hp;fresh_new:Yo z stop;fresh_aligned:aligned 3 stop;fresh_span:w2n hp<=w2n stop<=w2n Yz;fresh_globals:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;fresh_domain:memaddrs z=memaddrs x;fresh_byte:be z=be x;fresh_low:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;fresh_high:forall a,scratchStart<=w2n a ->memory z a=memory x a
}.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma Ygau i:i<=232 ->Yj z ev i=Yj x ev i.
Proof.
intros Bound;unfold Yj;apply(fresh_high _ _ _ _ Out).
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ygav(s:state 64 F):forall a,w2n rec<=w2n a ->cellP x ev rec a(memory s a) ->Yad x ev ->Y8 x ->cellP z ev rec a(memory s a) /\Yad z ev/\Y8 z/\record_words x z rec.
Proof.
intros a LevelA(Stack&Bank&Cell)Buffer(h&fp&sp& (H&Fp&Sp) &L&_&A&B&C&_&Al&Als).
pose proof(Yc3 x hp h(fresh_old _ _ _ _ Out)H)as Eq;subst h.
pose proof(fresh_globals _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V&R&_) &_&e&r&E&T&_&Low&_).
unfold YF in V,E;rewrite R in T;now injection T as<-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply(fresh_high _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;intro Bad;subst k;destruct I as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];discriminate Eq. }
split.
- split;[exact(YJy x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !Ygau by lia;exact(Bank b cap)|].
rewrite<-Cell;exact(High a LevelA).
- split.
+unfold Yad,Yaa in Buffer|-*;pose proof Ygau as Slots;unfold Yj in Slots;rewrite !Slots by lia.
rewrite G by discriminate;exact Buffer.
+split.
*exists stop,fp,sp;split.
-- unfold YaK;rewrite(G(strlit "frame_mem_ptr")ltac:(discriminate)),(G(strlit "scratch_ptr")ltac:(discriminate)).
exact(conj(fresh_new _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(fresh_span _ _ _ _ Out)as Span;change(w2n Yz)with scratchStart in Span.
exact(conj(N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(fresh_aligned _ _ _ _ Out)(conj Al Als))))))).
*intros i I;unfold Yj;apply High;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
End QSa.
Module Q1O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QaB QSa Qa2 Qb21 Qan QQ Qab QbJ QJ Qac QgG Qaa QN Qqq QG Qae Qbo Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygaw(s t:S):mapped s ->evaluate(Ygj,s)=(None,t) ->forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Run k Ne.
refine(YbI k _(Ybx k 5)Ygj _ s t None(proj1 M)Run).
assert(E:bool_decide(strlit "heap_ptr"<>k)=true)by(apply bool_decide_spec;congruence).
vm_compute in E|-*;rewrite E;reflexivity.
Qed.
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Lemma Ygax(start sys z b last t:S)main hp rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys(Seq empty_test final_account)b ->Yo z hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n hp ->Yl b=Yl z ->evaluate(Seq empty_test final_account,b)=(Some(panSem.Return rv),last) ->Yl t=Yl last ->
(forall q,scratchStart<=w2n q ->memory t q=memory z q) ->exists top,fresh_output z t hp top.
Proof.
intros Map Base Sys Post Ptr Al Lim Front Init Tail Frame High.
destruct(YaD empty_test final_account b last rv eq_refl Tail)as(u&Test&End).
assert(Eq:Yl t=Yl u)by exact(eq_trans Frame(YjL _ _ _ _ End)).
assert(Heap:exists top,table_heap_frame b u hp top/\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals u)key=FLOOKUP(globals b)key)).
{ assert(Pb:Yo b hp)by(change(Yo(Yl b)hp);rewrite Init;exact Ptr).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->].
2:{ exists hp;split;[constructor;try assumption;try reflexivity;try(split;[lia|exact Lim])|];intros;reflexivity. }
assert(At:reached main sys Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(returning_empty_account_heap_frame start b u hp Map Base Root Pb Al Lim Front Empty)as(next&H&_).
exists next;exact(conj H(Ygaw b u(path_mapped _ _ _ _ Map Root)Empty)). }
destruct Heap as(top&Hframe&Keys);destruct Hframe as[H Ht Align Span BG TG Dom Byte Older].
exists top;constructor;try assumption.
- change(Yo(Yl t)top);rewrite Eq;exact Ht.
- intros key Ne;change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals(Yl z))key).
rewrite Eq,<-Init;exact(Keys key Ne).
- change(memaddrs(Yl t)=memaddrs(Yl z));rewrite Eq,<-Init;exact Dom.
- change(be(Yl t)=be(Yl z));rewrite Eq,<-Init;exact Byte.
- intros q _ Bound;change(memory(Yl t)q=memory(Yl z)q);rewrite Eq,<-Init;exact(Older q Bound).
Qed.
End Q1O.
Module Qbbq.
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
Import QaA QbSB QbSC QHf QY QBg QMj Qsq Qr8 Qn9 QbAa QfQ QaD QkZ Qd6 Qbh QaI QN Qaq Qas QbSD QCV QRi QbW5 QkL QIy Qb6 QbXz QcI Qjp Qty Qar Qap QaU QaF Qan Qae QFy Qb0 Qt2 Qgv QkJ QbK Qau Qmj QRV QakO QaQ QaW Qea QlH Qbq Qa9 Qk3 QbbE Qad Qce QZ Qby QSa.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(St:Ya5 z ev rec)
(Floor:w2n YG<=w2n bs).
Lemma Ygay(Q:word 64->Prop):
(forall a,Q a ->memory z a=memory x a) ->YgEk x z ev rec hp Q.
Proof.
intros Keep.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(conj St(conj(G(strlit "bs")ltac:(discriminate))(conj(G(strlit "ts")ltac:(discriminate))(conj Keep(conj _ _))))).
- intros i I;apply(Ygau x z hp stop ev rec Out Fr Gap);lia.
- exists stop;exact(conj(fresh_new _ _ _ _ Out)(conj(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out))).
Qed.
Lemma fresh_layout old fresh warm:Ygq x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Floor(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
Lemma fresh_rows address lo L:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->Ybw z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(Yc3 x hp h(fresh_old _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(YgEw x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_(Ygay _ _)).
- intros k I;apply(fresh_globals _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];discriminate.
- pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J];apply(fresh_low _ _ _ _ Out);try solve[unfold YB in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(Ycw x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YB in Cell;unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
End Qbbq.
Module Qbbr.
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
Import QaA QbSB QbSC QHf QY QBg QMj Qsq Qr8 Qn9 QbAa QfQ QaD QkZ Qd6 Qbh QaI QN Qaq Qas QbSD QCV QRi QbW5 QkL QIy Qb6 QbXz QcI Qjp Qty Qar Qap QaU QaF Qan Qae QFy Qb0 Qt2 Qgv QkJ QbK Qau Qmj QRV QakO QaQ QaW Qea QlH Qbq Qa9 Qk3 QbbE Qad Qce QZ Qby QSa Qbbq QmQ QfM Qb8.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YH ev)(St:Ya5 z ev rec)
(Floor:w2n YG<=w2n bs).
Lemma Ygaz ws item kb:w2n YG<=w2n ws ->YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low((h&H&_&_&Base&Ready) &Clear&Buf&q&old&fresh&warm&L&Sep).
pose proof(Yc3 x hp h(fresh_old _ _ _ _ Out)H)as E;subst h.
pose proof(Yc3 x hp q(fresh_old _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yiz x z hp stop ws item Ready(proj1 Span) (G(strlit "ws")ltac:(discriminate))D B _).
intros b len a R C.
destruct(Yk3 x hp ws item Base Ready b len R)as(_&_&End).
unfold YB in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtY x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(YqZ x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span(G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))D B _).
intros a A;exact(Mem a(N.le_trans _ _ _ Floor(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A))
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.
Lemma Ygb0(s start:state 64 F)ws item kb:Yba start ws ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall w q key,YbG s w q key bs pl rows n bo arr tx log builder msg fence first ->YbG x w q key bs pl rows n bo arr tx log builder msg fence first ->YbG z w q key bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Work C w q key K.
destruct(live_cache_unique s ws item w q(proj1 C)(proj1 K))as(-> & ->).
exact(Ygaz ws item key(proj1 Work)).
Qed.
End Fresh.
End Qbbr.
Module Qbbs.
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
Import QaA QbSB QbSC QHf QY QBg QMj Qsq Qr8 Qn9 QbAa QfQ QaD QkZ Qd6 Qbh QaI QN Qaq Qas QbSD QCV QRi QbW5 QkL QIy Qb6 QbXz QcI Qjp Qty Qar Qap QaU QaF Qan Qae QFy Qb0 Qt2 Qgv QkJ QbK Qau Qmj QRV QakO QaQ QaW Qea QlH Qbq Qa9 Qk3 QbbE Qad Qce QZ Qby QSa Qbbq Qfq QmH.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Fresh.
Context(x z:state 64 HostMemory.HostMemory)(hp stop ev rec:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:fresh_output x z hp stop)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(St:Ya5 z ev rec)
(Floor:w2n YG<=w2n bs).
Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>Yj4 bs pl rows n bo arr tx log buf msg fence first y).
Lemma Ygb1:Tables x ->YjS x bs pl rows n bo arr tx log builder msg fence first ev ->Tables z/\YjS z bs pl rows n bo arr tx log builder msg fence first ev/\
Yb8 x z bs tx msg fence first/\Ylw x z ev msg.
Proof.
intros(Ix&Order&Stg&Cr) (a&b&Linked).
destruct(YAV x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h&old&fresh&warm&L&_).
pose proof(Yc3 x hp h(fresh_old _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(fresh_layout x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(fresh_domain _ _ _ _ Out)as D;pose proof(fresh_byte _ _ _ _ Out)as B.
pose proof(fresh_globals _ _ _ _ Out)as G.
pose proof(fresh_span _ _ _ _ Out)as Span.
pose proof(fresh_new _ _ _ _ Out)as P.
assert(Foot:YgEk x z ev rec hp(Yh8 bs tx msg((old++fresh)++warm))).
{ eapply Ygay;eassumption. }
destruct(YgEs x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm(conj L Ix)Linked D B Foot)as((_&It) &Link).
pose proof L as(H&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+apply(YhK x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+assert(Post:forall spec,List.In spec tx_rows ->Yf1 x tx spec ->Yf1 z tx spec).
{ intros spec I(q&row&Q&Slot&Row).
pose proof(Yc3 x hp q H Q)as E;subst q.
destruct(Ybn x tx _ _ spec Tx I)as(_&item&_&_& ((Dom&_) &_)).
destruct(YdgJ x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B(fun c C=>Keep c(YdgL bs tx msg old fresh warm c C)))as((_&Slt) &R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+exact(YZM x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P(fresh_aligned _ _ _ _ Out)Span(G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))D B Keep).
+split.
*apply Keep;right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros c High;apply(fresh_high _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qbbs.
Module Qbbt.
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
Import QkL Qbbr QSa Qbbq Qbbs QbW5 Q1z Qb6 Qyq Qan Qap QaD Qce QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YJ<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem Ygb2 x z hp stop:fresh_output x z hp stop ->Live x ->Yb8 x z bs tx msg fence first/\Live z.
Proof.
intros Out(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga).
destruct(Ygav x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ&Bz&Az&Wz).
assert(St:Ya5 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(Ygb1 x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)as(Tz&Lz&Res&Fields).
split;[exact Res|].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(Yqf s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(Yql s x z ev msg Target Fields))).
split.
+intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor
address lo L Before After(Rows L Seed)).
+destruct Layout as(ws&item&L&Work&_&_&_&C&_).
intros w q key K.
exact(Ygb0 x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb
Work C w q key K(Cache w q key K)).
Qed.
End Prefix.
End Qbbt.
Module Qbbu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbI QCV QbZc Q1O Qbbt Q1z QbbY Qbbm Qyq Qar QT QU Qav Qan Qap Qaj QaD QQ Qa6 Qc5 Qab Qai QOQ QJ Qah Qfc Qaa Qm3 QaR QN QkC Qqq QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Local Example optional_decl:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ygb3 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
Held en ->C en ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Held z/\C z/\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
destruct(Yd9T input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qc5.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 e bs tx msg fence first owns)by(exact(Yi0 en e _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YUH e bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
destruct(Ygaa input ctxt s0 k sys e y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys ReadSite U P Time Sponge Before After Fr Fit Clear Layout Order K Tk Bk Lx Get0)as(Res&High&Mid).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(hp&old&fresh&warm&Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(Ygax start sys y(set_var(strlit "a")result(set_locals(locals en)y))last z main hp ret
M0(Qav.Yae _ _ _ D)Sys Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
destruct(Ygb2 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a(proj1(proj2(proj2 Clear)))Fr Fit Sponge Before After start kb Layout y z hp stop Out Mid)as(Keep&End).
split;[exists owns;exact(conj(Keep owns(Res owns Rx))Own)|].
split;[exact End|].
pose proof Live as(((_&Cell) &_) &_).
destruct(YeX en ev rec(proj1 Cell))as(sp&_&Low&Cap).
intros q Bound;rewrite HighK by lia;exact(High q Bound).
Qed.
End Qbbu.
Module Qbbv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QCV Q1z QbbY Qbbu Qyq Qar QT QU Qan Qap Qaj QaD QQ Qa6 QSw Qab Qai QJ Qac Qah Qfc Qaa QaR QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yi guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yi guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem Ygb4 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_account_deployable)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in
Held en ->C en ->evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->exists x last,reached(Yi guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\
Held x/\C x/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(Ygb3 input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys(Yn _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(Yhg en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj High(conj Tail Frame)))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(Yhg mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
Qed.
End Qbbv.
Module Qbbw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QU7 QNP QT QU Qkd QWN QQ Qfb Qbk QJ Qac QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Lemma Ygb5:YGc=DecCall(strlit "deployable")One(strlit "account_deployable")YnY gc_t2.
Proof. reflexivity. Qed.
Theorem Ygb6(s t:S)r ca:mapped s ->Ya s(strlit "contract_address")ca ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YGc,s)=(r,t) ->exists ls z val last,let en:=set_locals ls(dec_clock s)in
let post:=set_var(strlit "deployable")val(set_locals(locals s)z)in
reached YGc s(Yi guestFn_account_deployable)en/\
Ya en(strlit "addr")ca/\
evaluate(Yi guestFn_account_deployable,en)=(Some(panSem.Return val),z) /\
reached YGc s gc_t2 post/\Ya post(strlit "contract_address")ca/\
evaluate(gc_t2,post)=(r,last) /\Yl t=Yl last.
Proof.
intros M Key Flow Bind;rewrite Ygb5 in Bind|-*.
enough(exists b ls rt z val last,QJ.entry_call s(strlit "account_deployable")YnY b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=One/\shape_of val=rt/\
evaluate(gc_t2,set_var(strlit "deployable")val(set_locals(locals s)z))=(r,last) /\
Yl t=Yl last)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
{ pose proof Entry as(vs&Args&Look&_).
assert(Fn:FLOOKUP Yh(strlit "account_deployable")=Some([(strlit "addr",One)],(Yi guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exists ls,z,val,last.
refine(conj _(conj _(conj Run(conj _(conj _(conj Tail End)))))).
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(bound_run _ _ _ _ _ s _ _ _ Entry)).
- cbn[YnY extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-;reflexivity|discriminate Look].
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key. }
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(QWN.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&val&last&Entry&Run&Shape&Ty&Tail&End).
exists b,ls,rt,z,val,last;auto 8.
- destruct(QWN.YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;assert(Free:YeH(strlit "account_deployable")=true)by(vm_compute;reflexivity).
exact(YjE(b,set_locals ls(dec_clock s))(proj1 M)(Yr4 s _ YnY b ls rt(proj1 M)Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
End Qbbw.
Module Qbbx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QCV Qbbp QMK QZc Qbbv Qbbw QbbE Q1z QbbY QIy Qyq Qar QY QT QU Qkd Qb0 Qan Qap QaD QQ Qa6 QSw Qab Qai QJ Qac Qaa QaR QN QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygb7(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\
Live ev rec(ev+n2w 112)%w x/\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit/\reached after_sender post gc_t2 z/\
Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem Ygb8 input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygas s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->Ygb7 post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(Ygb6 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygb4 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YQP w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qbbx.
Module Qbby.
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
Import Qbbc Qar QY QT QU QnK QQ Qac QnS QaI QaR QN Qaq Qas QxJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Section Owner.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>Y7 x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Variable P:S->Prop.
Hypothesis Carry:forall(x y:S), (forall b len a,O b len ->YB b len a ->memory y a=memory x a) ->P x ->P y.
Theorem Ygb9(x y:S)addr val:RM x ->mapped x ->Ye6 x bs 72 20 addr ->Ya x(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->Own x/\P x ->Own y/\P y.
Proof.
intros(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(YoV x y bs(Yx row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(YgaO bs tx msg fence first O BsR TxR MsgR P Carry x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem YgbA {F}(s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->forall O:word 64->N->Prop,Y7 s bs tx msg fence first O ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->Y7 t bs tx msg fence first O/\forall base,frozen O base s t.
Proof.
intros M R Q A Run O T BsR TxR MsgR.
refine(Ygb9 bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR(fun y=>forall base,frozen O base s y)_ s t key ret R M Q A Run(conj T(fun _ _ _=>eq_refl))).
intros x y W I base;exact(frozen_owned O base s x y W(I base)).
Qed.
End Qbby.
Module Qbbz.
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
Import QaA Qbby Qb8m QT QU Qb8r QBg QsD QQ QaS Qcn QnS QaI QN Qaq QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YgbB {F}(s t:state 64 F)low ret:code s=Yh ->YaJ low(globals s) ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YaJ low(globals t).
Proof.
intros C Init Run;refine(Yhw _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.
Theorem YgbC(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first L:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yum s bs pl rows n bo arr tx log builder msg fence first L ->Yao t bs pl rows n bo arr tx log builder msg fence first/\
Yum t bs pl rows n bo arr tx log builder msg fence first L/\
frozen(YGq(YS bs pl rows n bo arr tx log builder fence first)L)bs s t.
Proof.
intros M RM Q A Run Ext.
pose proof(proj1 M)as Code.
pose proof(Yf46 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YGq(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YgbA s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Own&All).
pose proof(All bs)as Keep.
destruct(Yg9R s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as(Post&_).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&_&Lim&_).
destruct(YgbB s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(stop&Ptr&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf47 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
End Qbbz.
Module Qbc0.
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
Import Qij QlS QcI Qjp Qbbz Qbby QT Qag QU QQ QmQ QnS QaI QN Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgbD(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first ws item kb:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M RM Q A Run Prefix.
pose proof(proj1 M)as Code.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YgbA s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post&All).
pose proof(All ws)as Keep.
destruct(Yg9R s t bs pl rows n bo arr tx log builder msg fence first key ret M RM Q A Run)as((stop&_&_&_&Ptr&A1&Cap&_) &_).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&_).
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A1(conj Cap(conj Low _)))).
destruct(YgbB s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ Dom B _).
- exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_record_pre_state_read,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtY s hp item Ready b len Seg);lia.
Qed.
End Qbc0.
Module Qbc1.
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
Import QwN QaA Qbby Qaiy Qb9I Qb5 QT QU QZ Qap QajJ QgB QdE QQ Qfq Qgl QwR Qby QnS QaI QN Qaq Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgbE(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YdR s bs pl rows n bo arr tx log builder msg fence first ->YdR t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M R Q A Run(_&Cache&Ac&_).
set(buf:=YE bs).
pose proof(YddV s t bs pl rows n bo arr tx log builder msg fence first ret R Ac M Run)as Ay.
pose proof(Ydbs s t bs pl rows n bo arr tx log builder msg fence first buf ret R Cache M Run)as Cy.
destruct(Yg9R s t bs pl rows n bo arr tx log builder msg fence first
key ret M R Q A Run)as(Rt&hp&r&H&Slot&Row&Size&_).
split;[exact Rt|split;[exact Cy|split;[exact Ay|exists hp,r;auto]]].
Qed.
Theorem YgbF(en t:state 64 HostMemory.HostMemory)target rv child bs pl rows n bo arr tx log builder msg fence first rowA rowB:mapped en ->Yet en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Ye6 en bs 72 20 target ->YH child ->Ydc en bs pl rows n bo arr tx log builder msg fence first child rowA rowB ->evaluate(Yi guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),t) ->Yet t bs pl rows n bo arr tx log builder msg fence first/\
exists a b,Ydc t bs pl rows n bo arr tx log builder msg fence first child a b.
Proof.
intros M(Ix&Handles)Key Bk Fr(_& (floor&Rows) &Links)Run.
pose proof(proj1 Ix)as R.
pose proof(YgbE en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run Ix)as It.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(YgbA en t target rv bs pl rows n bo arr tx log builder msg fence first M R Bk Key Run O R BsR TxR MsgR)as(_&All).
pose proof(All bs)as Keep.
destruct(YEA en bs pl rows n bo arr tx log builder msg fence first child floor rowA rowB R Rows(proj1 Links)(proj2 Links))as(h&H&_&_&Reb).
pose proof(YdD1 en t bs pl rows n bo arr tx log builder msg fence first h child rowA rowB target rv M R H Fr Reb(proj1 Links)(proj2 Links)Key Run)as New.
pose proof R as(hp&_&_&_&Hp&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
assert(W:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory en)msg off).
{ intros off Fit;unfold Yaa;apply f_equal;apply Keep;split.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- exists fence,(w2n first-w2n fence);split;[exact MsgR|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[split;[exact It|unfold QajJ.ordered_message_handles;rewrite !W by lia;exact Handles]|].
destruct Fr as(F&B&Align);change scratchEnd with 2965299200 in B.
assert(Fit:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exists rowA,rowB;split;[exact(proj1 It)|split;[exists h;exact New|]].
assert(High:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory en)child off).
{ intros off Bound;unfold Yaa;apply f_equal.
apply(Yf5X en t bs pl rows n bo arr tx log builder msg fence first rv R M Run).
rewrite Yq by lia;change(w2n Yz)with scratchStart;lia. }
unfold Ybg;rewrite !High by lia;rewrite !W by lia;exact Links.
Qed.
End Qbc1.
Module Qbc2.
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
Import Qbbz Qb91 Qb8q QT Qa2 QU Qb8r Qsq Qr8 QaD QkZ QQ Qg2 QnS QaI QN Qaq.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YgbG {F}(s t:state 64 F)r:panSem.code s=Yh ->evaluate(Yi guestFn_record_pre_state_read,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbI _ _(@YmU F key) (Yi guestFn_record_pre_state_read)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem YgbH(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo L:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M RM Q A Run Before After Rows.
pose proof(proj1 M)as Code.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof RM as(hp&_&_&_&H&_).
pose proof(Yf5D s t bs tx msg fence first _ hp ret RM M Run H)as Mutable.
destruct(YgbC s t key ret bs pl rows n bo arr tx log builder msg fence first L
M RM Q A Run Ext)as((stop&old' &fresh' &warm' &New) &Et&Keep).
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_&_&Lim&BT&_&_&_&_&Bs&Ts&_).
pose proof New as(Pt&_&_&_&_&_&_&_&Bs' &Ts' &_).
destruct(YgbB s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&Ptr&Grow&_).
pose proof(Yc3 t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yf4P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YgbG s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold YB in Cell;lia|].
exists log,YJ;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(Yf4R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext(in_or_app _ _ _(or_introl I))Seg).
unfold YB in Cell;lia.
Qed.
End Qbc2.
Module Qbc3.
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
Import QaA QkL QCV Qbc0 Qbbz Qbby Qbc1 Qbc2 QbXs QbW5 Q1z Qb6 QbYB Qb9I Qb9N Qar QY QT QU QZ Qap QaD QQ QiI QnS QaI QN QkC QnQ Qd3 Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgbI(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yb8 s t bs tx msg fence first.
Proof.
intros M RM Q A Run X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
apply(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
exact(proj1(YgbA s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)).
Qed.
Theorem deploy_mark(en z:state 64 HostMemory.HostMemory)ret o ev rec a bs pl rows n bo arr tx log buf address msg fence first lo target:let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
mapped en ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->Ya en(strlit "addr")target ->Ye6 en bs 72 20 target ->C en ->evaluate(Yi guestFn_record_pre_state_read,en)=(Some(panSem.Return ret),z) ->Yb8 en z bs tx msg fence first/\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros builder C M Before After Fr Fit Clear Addr Kb(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(YgbF en z target ret ev bs pl rows n bo arr tx log builder msg fence first aa ak
M Ix Addr Kb Fr Linked Run)as(Iz&aa' &ak' &Lz).
pose proof(YgbI en z target ret bs pl rows n bo arr tx log builder msg fence first M RM Kb Addr Run)as Own.
assert(R:YeT en z bs tx msg fence first).
{ intros owns Rx;exists owns;split;[|auto].
exact(Own owns Rx). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;apply(Yf5X en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run).
change(w2n Yz)with scratchStart;lia. }
destruct(proj2(YgSQ bs pl rows n bo arr tx log builder msg fence first en z ret
RM(proj1(proj1 Iz))M Run)Ord Links)as(W&Rest).
split;[exact Own|split;[exact High|]].
pose proof(proj1(Yf62 en z bs pl rows n bo arr tx log builder msg fence first ret RM M Run))as Keep.
assert(Keys:forall k,k=strlit "ev" \/k=strlit "cur_cont" \/k=strlit "evm_empty" \/k=strlit "frame_mem_ptr" ->FLOOKUP(globals z)k=FLOOKUP(globals en)k).
{ intros k I;apply Keep;unfold Yw1;cbn[List.map List.In];destruct I as[->|[->|[->| ->]]];tauto. }
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Keep by(unfold Yw1;cbn[List.map List.In];tauto);exact Sp. }
split.
- split.
+split;[exact(Yqf o en z _ _ _ _ _ Reg R)|].
refine(YgT9 en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+split.
2:{ refine(conj(conj Iz Rest)(Yql o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa',ak';exact Lz];split.
*intros L I;exact(YgbH en z target ret bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L
M RM Kb Addr Run Before After(Rows L I)).
*intros ws item key I.
exact(YgbD en z target ret bs pl rows n bo arr tx log builder msg fence first ws item key
M RM Kb Addr Run(Cache _ _ _ I)).
- split.
+refine(YiV en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yj;apply High;pose proof Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold YmO in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ga as(hp&fp&top& (H&Fp&St) &Base&Hi&L&Le&Up&_&Af&As).
rewrite Sp in St;injection St as<-.
destruct(proj1(proj1 Iz))as(stop&_&_&_&Hz&Al&Lim&_).
destruct(YgbB en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(next&Ptr&Grow&_).
unfold Yo in Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists stop,fp,sp;split.
*split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
*exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End Qbc3.
Module Qbc4.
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
Import extra.
Import Qya QzG QT Qag QaMn Qvr Qav Qax Qan Qaj QaP QaMu Qvu Qbj QaU QaZ QeA QfH QQ QQ7 Qcz Qai Qaqa Qaf QfZ Qao QJ Qkx QbE Qaa QN QaMo QG Qb3P Qae Qam QfY Qaqb Qad Qzk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
Local Abbreviation root_tail:=(match root_read with DecCall _ _ _ _ q=>q|_=>panLang.Skip end).
Lemma YgbJ {F}(s u:state 64 F):code s=Yh ->reached root_read s YvV u ->FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(YeqA YHt YcNk s u YvV(proj1 decode_sources)eq_refl eq_refl eq_refl C At eq_refl)as(m&Visit&Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Ya2 _ _ _ _ Visit)as[(Bad&_)|(q&v&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]root_tail)s q v)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&_)end.
assert(Fn:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Ye0c,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
exact(Ye0Z _ _ _(proj1 predecode_key_checks)_ _ _ _(YUs _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks) (set_locals ls(dec_clock s))m YcNk C Tail eq_refl)C(proj2 predecode_key_checks)).
- pose proof(YaU _ _(proj1 decoder_spine_checks)root_tail _ _ _(YP _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))eq_refl Tail)as Bad;discriminate Bad.
Qed.
Theorem YgbK {F}(start en s t:state 64 F)p args b ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root_read en ->reached root_read en p s ->YN p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(Yn _ _ _ _ _ _ Root At)as All.
pose proof(YP _ _(proj1 M)_ _ All)as C.
pose proof(YeqE en s p args(YP _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(Y7Z _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Ynd 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(YbpL start s M Base All)as(out&Out&Fit).
destruct(YbpN start s YJ5 M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)YbpF=Some vs)in A;cbn[YbpF extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(Ybmn entry t Yc9 Yc8 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yx3,Yin,YnF;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
Theorem YgbL input ctxt s0 k st last rv nib addr base sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root_read st ->scratchStart<=w2n addr ->Yo st base ->w2n base<=w2n Yz ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaH=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(root_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
apply(YDL st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold YeqJ in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+refine(YgbK start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow(YiE addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(Yn _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcP1 start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YHt site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(Ywm _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(YeqH start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp&fp&sc&Ptr&Ord&_).
assert(Arenas:YcOO(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_&S);rewrite(YgbJ st u C At),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcON(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yh)by exact(YP _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOY start u field_state YvV xs _ ls rt i e val(proj1 M)
(YZG input ctxt s0 k D)All Here Enter Seen Read). }
unfold YmB in*;rewrite(YcOQ start u t YvV xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yal YaH YeqM(proj1 witness_nibble_key_sr)_ _ _ _ C(proj2 witness_nibble_key_sr)At))as G.
apply(YeqP st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qbc4.
Module Qbc5.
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
Import QaA QcI Qjp QbSB QbSC QbSD QbW5 QRi QIy Qb6 Qar QY Qsq Qr8 QZ Qap QFy QaF QbK QaD QkZ Qgv QakO Qk3 Qmj QRV Qd6 QmQ Qce Qby Qbh QN Qaq QaQ Qae Qea Qbq QlH QaW Qau Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Definition YgbM:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Local Ltac window_key:=unfold YgbM;cbn[List.map List.In];tauto.
Record window_output {F}(x z:state 64 F)(hp stop low rec:word 64):Prop:={
window_old:Yo x hp;window_new:Yo z stop;window_aligned:aligned 3 stop;window_span:w2n hp<=w2n stop<=w2n Yz;window_globals:forall k,List.In k YgbM ->FLOOKUP(globals z)k=FLOOKUP(globals x)k;window_domain:memaddrs z=memaddrs x;window_byte:be z=be x;window_low:forall a,w2n low<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a;window_high:forall a,w2n rec<=w2n a ->memory z a=memory x a
}.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YgbN i:i<=232 ->Yj z ev i=Yj x ev i.
Proof.
intros Bound;unfold Yj;apply(window_high _ _ _ _ _ _ Out).
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgbO(s:state 64 F):forall a,w2n rec<=w2n a ->cellP x ev rec a(memory s a) ->Yad x ev ->Y8 x ->cellP z ev rec a(memory s a) /\Yad z ev/\Y8 z/\record_words x z rec.
Proof.
intros a LevelA(Stack&Bank&Cell)Buffer(h&fp&sp& (H&Fp&Sp) &L&_&A&B&C&_&Al&Als).
pose proof(Yc3 x hp h(window_old _ _ _ _ _ _ Out)H)as Eq;subst h.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
assert(Level:scratchStart<=w2n rec).
{ destruct Stack as((V&R&_) &_&e&r&E&T&_&Low&_).
unfold YF in V,E;rewrite R in T;now injection T as<-. }
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply(window_high _ _ _ _ _ _ Out);lia).
assert(Keys:forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k I;apply G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];window_key. }
split.
- split;[exact(YJy x z ev rec Fr Gap Keys High Stack)|].
split;[intros b cap;rewrite !YgbN by lia;exact(Bank b cap)|].
rewrite<-Cell;exact(High a LevelA).
- split.
+unfold Yad,Yaa in Buffer|-*;pose proof YgbN as Slots;unfold Yj in Slots;rewrite !Slots by lia.
rewrite G by window_key;exact Buffer.
+split.
*exists stop,fp,sp;split.
-- unfold YaK;rewrite(G(strlit "frame_mem_ptr")ltac:(window_key)),(G(strlit "scratch_ptr")ltac:(window_key)).
exact(conj(window_new _ _ _ _ _ _ Out)(conj Fp Sp)).
-- pose proof(window_span _ _ _ _ _ _ Out)as Span;change(w2n Yz)with scratchStart in Span.
exact(conj(N.le_trans _ _ _ L(proj1 Span))(conj(proj2 Span)(conj A(conj B(conj C(conj(window_aligned _ _ _ _ _ _ Out)(conj Al Als))))))).
*intros i I;unfold Yj;apply High;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(St:Ya5 z ev rec)
(Floor:w2n low<=w2n bs).
Lemma YgbP(Q:word 64->Prop):
(forall a,Q a ->memory z a=memory x a) ->YgEk x z ev rec hp Q.
Proof.
intros Keep.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
refine(conj St(conj(G(strlit "bs")ltac:(window_key))(conj(G(strlit "ts")ltac:(window_key))(conj Keep(conj _ _))))).
- intros i I;apply(YgbN x z hp stop ev rec low Out Fr Gap);lia.
- exists stop;exact(conj(window_new _ _ _ _ _ _ Out)(conj(window_aligned _ _ _ _ _ _ Out)(window_span _ _ _ _ _ _ Out))).
Qed.
Lemma YgbQ old fresh warm:Ygq x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory z a=memory x a.
Proof.
intros L a Cell.
exact(window_low _ _ _ _ _ _ Out a(N.le_trans _ _ _ Floor(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
Lemma window_rows address lo L:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->Ybw z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L.
Proof.
intros Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(Yc3 x hp h(window_old _ _ _ _ _ _ Out)(proj1 Lay))as E;subst h.
refine(YgEw x z ev rec bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm L
Rows Lay After(window_domain _ _ _ _ _ _ Out)(window_byte _ _ _ _ _ _ Out)_(YgbP _ _)).
- intros k I;apply(window_globals _ _ _ _ _ _ Out);destruct I as[<-|[<-|[<-|[]]]];unfold journal_key;window_key.
- pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[T|[M|(r&b&len&I&Seg&Cell)]]]|J];apply(window_low _ _ _ _ _ _ Out);try solve[unfold YB in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(Ycw x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YB in Cell;unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Fresh.
Section Fresh.
Context {F:Type}(x z:state 64 F)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YH ev)(St:Ya5 z ev rec)
(Floor:w2n low<=w2n bs).
Lemma YgbR ws item kb:w2n low<=w2n ws ->YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG z ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low((h&H&_&_&Base&Ready) &Clear&Buf&q&old&fresh&warm&L&Sep).
pose proof(Yc3 x hp h(window_old _ _ _ _ _ _ Out)H)as E;subst h.
pose proof(Yc3 x hp q(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst q.
destruct Out as[P T Al Span G D B Mem High].
split.
- exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yiz x z hp stop ws item Ready(proj1 Span) (G(strlit "ws")ltac:(window_key))D B _).
intros b len a R C.
destruct(Yk3 x hp ws item Base Ready b len R)as(_&_&End).
unfold YB in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtY x hp item Re b len Seg);lia.
- refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;split;[|exact Sep].
refine(YqZ x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L T Al Span(G(strlit "bs")ltac:(window_key))(G(strlit "ts")ltac:(window_key))D B _).
intros a A;exact(Mem a(N.le_trans _ _ _ Floor(YIi x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A))
(Ytc x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
Qed.
End Fresh.
Section Fresh.
Context(x z:state 64 HostMemory.HostMemory)(hp stop ev rec low:word 64).
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Hypotheses(Out:window_output x z hp stop low rec)(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(St:Ya5 z ev rec)
(Floor:w2n low<=w2n bs).
Local Abbreviation Tables:=(fun y:state 64 HostMemory.HostMemory=>Yj4 bs pl rows n bo arr tx log buf msg fence first y).
Lemma YgbS:Tables x ->YjS x bs pl rows n bo arr tx log builder msg fence first ev ->Tables z/\YjS z bs pl rows n bo arr tx log builder msg fence first ev/\
Yb8 x z bs tx msg fence first/\Ylw x z ev msg.
Proof.
intros(Ix&Order&Stg&Cr) (a&b&Linked).
destruct(YAV x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(h&old&fresh&warm&L&_).
pose proof(Yc3 x hp h(window_old _ _ _ _ _ _ Out)(proj1 L))as E;subst h.
pose proof(YgbQ x z hp stop rec low bs pl rows n bo arr tx log buf msg fence first Out Floor old fresh warm L)as Keep.
pose proof(window_domain _ _ _ _ _ _ Out)as D;pose proof(window_byte _ _ _ _ _ _ Out)as B.
pose proof(window_globals _ _ _ _ _ _ Out)as G.
pose proof(window_span _ _ _ _ _ _ Out)as Span.
pose proof(window_new _ _ _ _ _ _ Out)as P.
assert(Foot:YgEk x z ev rec hp(Yh8 bs tx msg((old++fresh)++warm))).
{ eapply YgbP;eassumption. }
destruct(YgEs x z ev rec bs pl rows n bo arr tx log builder msg fence first a b hp old fresh warm(conj L Ix)Linked D B Foot)as((_&It) &Link).
pose proof L as(H&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_).
split.
- split;[exact It|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
split.
+apply(YhK x z tx Order);intros spec I;specialize(Fit spec I).
apply Keep;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+assert(Post:forall spec,List.In spec tx_rows ->Yf1 x tx spec ->Yf1 z tx spec).
{ intros spec I(q&row&Q&Slot&Row).
pose proof(Yc3 x hp q H Q)as E;subst q.
destruct(Ybn x tx _ _ spec Tx I)as(_&item&_&_& ((Dom&_) &_)).
destruct(YdgJ x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B(fun c C=>Keep c(YdgL bs tx msg old fresh warm c C)))as((_&Slt) &R).
exists stop,row;auto. }
split;[refine(Post _ _ Stg)|refine(Post _ _ Cr)];cbn[tx_rows List.In];auto 10.
- split;[exists a,b;exact Link|].
split.
+exact(YZM x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P(window_aligned _ _ _ _ _ _ Out)Span(G(strlit "bs")ltac:(window_key)) (G(strlit "ts")ltac:(window_key))D B Keep).
+split.
*apply Keep;right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*intros c High;apply(window_high _ _ _ _ _ _ Out);pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;lia.
Qed.
End Fresh.
End Qbc5.
Module Qbc6.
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
Import QbH Qbc4 Qbc5 Qcs QT Qa2 Qav QRg Qan Qdk Qaj QdA QfX QQ Qcz Qab Qai Qg2 Qaf Qao QJ Qcn QJe QN QG Qb3P Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation root_read:=(Yi guestFn_ws_storage_root_of).
Example sr_scratch_check:arena_check Yde6(Yi guestFn_ws_storage_root_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgbT {F}(s t:state 64 F)sp v:mapped s ->YlP sp(globals s) ->evaluate(Yi guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->YlP sp(globals t).
Proof.
intros M Sp Run.
pose proof(YoE Yqn(@YsC(YlP sp)F) (@YCP(YlP sp)(YUm sp)F)Yde5 Yde3(Yde4 sp))as Env.
exact(YpQ _(YUm sp)_ Env _ sr_scratch_check s t _ M Sp Run Logic.I).
Qed.
Definition YgbU:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"bs";"ts";"ws";"journal_n";"journal";"journal_cap"].
Example root_keys_check:List.forallb(fun k=>call_global_check k(enabled(YFr k))root_read)YgbU=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgbV input ctxt initial k en last lower(bs hp nib sp rec:word 64)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start root_read en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock last ->Yo en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n Yz ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(root_read,en)=(Some(panSem.Return ret),last) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->exists next,window_output en last hp next bs rec.
Proof.
intros D start At Earlier Saved Low Ptr Al(Room&Hi)Sponge Nib Below Run LowSp Le Sp.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(Qav.Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 Map)_ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(YDL en last a ret Code);[|exact Run].
exact(YD1 input ctxt initial k en last hp nib a lower ret
D At Ptr Hi Fit Nib ltac:(lia)ltac:(lia)Earlier Saved Run Low). }
destruct(Yhw root_read en last(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Init:Ygg en).
{ exists hp;split;[exact Ptr|unfold YtC].
assert(Source:sourceBase<=w2n YG)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(Ywf QG.entry_call start 0(proj1 Map)Base(Yvw start Map Base)(root_read,en)At eq_refl _ _ Run
Logic.I(N.le_0_l _)Init)as(other&PtrAfter&_&_&Align).
unfold Yo in H;rewrite H in PtrAfter;injection PtrAfter as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exists next;constructor;try assumption.
- intros name I.
assert(Cases:List.In name YgbU \/name=strlit "scratch_ptr").
{ unfold YgbM in I;unfold YgbU;cbn[List.map List.In]in I|-*;intuition congruence. }
destruct Cases as[Key| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbI _ _(@YmU _ name)root_read(All name Key)en last _ Code Run).
+rewrite Sp;exact(YgbT en last sp ret(path_mapped _ _ _ _ Map At)Sp Run).
- intros a Above;refine(YgbL input ctxt initial k en last ret nib a hp sp lower D At
ltac:(lia)Ptr Hi Sp ltac:(lia)Earlier Saved Low Nib _ Run).
change(w2n Yz)with scratchStart in Hi;lia.
Qed.
End Qbc6.
Module Qbc7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkL QCV QfM QbW5 Q1z Qb6 Qbc6 Qyq Qbc5 QEP Qar QT Qan Qap QaD QlU Qai Qce QJ QaV Qaa QN QkC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters.
Theorem root_paid input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_ws_storage_root_of)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->C en ->evaluate(Yi guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->Yb8 en z bs tx msg fence first/\(forall q,w2n rec<=w2n q ->memory z q=memory en q) /\C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run.
destruct Layout as(ws&item&items&Work&_&Placed&_&Original&_).
pose proof(Yla o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Ykk input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgbV input ctxt s0 k en z lower ws hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop&Out).
assert(Level:w2n rec<=w2n a)by exact(proj1(proj2(proj2 Clear))).
destruct(YgbO en z hp stop ev rec ws Out Fr Fit o a Level Cell Buf Ga)as(CellZ&Bz&Az&Wz).
assert(St:Ya5 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(YgbS en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor Tables Links)as(Tz&Lz&Res&Fields).
split;[exact Res|split;[exact(window_high _ _ _ _ _ _ Out)|]].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(Yqf o en z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(Yql o en z ev msg Target Fields))).
split.
+intros L Seed.
exact(window_rows en z hp stop ev rec ws bs pl rows n bo arr tx log buf msg fence first Out Fr Fit St Floor
address lo L Before After(Rows L Seed)).
+intros w q key K.
destruct(live_cache_unique o ws item w q(proj1 Original)(proj1 K))as(-> & ->).
exact(YgbR en z hp stop rec ws bs pl rows n bo arr tx log buf msg fence first Out Floor ws item key(N.le_refl _) (Cache ws item key K)).
Qed.
End Qbc7.
Module Qbc8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbbv QT QU Qou Qbk QJ Qac Qfc QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Lemma YgbW root(start s t:S)g e tail v:reached root start(Seq(If g(panLang.Return e)panLang.Skip)tail)s ->evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->Yl t=Yl s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:W;try discriminate Run.
destruct(negb _)eqn:Zero in Run.
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body]in Run;destruct(eval s _)as[x|]in Run;try discriminate Run;destruct(_<=? 32)in Run;try discriminate Run;injection Run as _<-;left;reflexivity.
- right;split;[|exact Run].
eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity].
Qed.
Theorem YgbX root(start s t:S)key v:reached root start deploy_checks s ->code s=Yh ->Ya s(strlit "addr")key ->evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->Yl t=Yl s \/exists x y rv,reached root start(Yi guestFn_account_has_storage)x/\
Yl x=Yl s/\Ya x(strlit "addr")key/\
evaluate(Yi guestFn_account_has_storage,x)=(Some(panSem.Return rv),y) /\
Yl t=Yl y.
Proof.
intros At C K Run.
cbn[deploy_checks Yi body guestFn_account_deployable]in At,Run.
destruct(YgbW _ _ _ _ _ _ _ _ At Run)as[Early|(Site&Rest)];[left;exact Early|].
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Rest)as(vs&b&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Frame&_).
assert(D:FLOOKUP Yh(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yi guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Y09(set_locals ls(dec_clock s))mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(U:Ya u(strlit "addr")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YgbW _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next&Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Hs)as(args&pc&bindings&sh&rv&y&fin&Args&Look&To&Storage&_&End&Final&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite U in Args;injection Args as<-.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(Fn:FLOOKUP Yh(strlit "account_has_storage")=Some([(strlit "addr",One)],(Yi guestFn_account_has_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
right;eexists;exists y,rv;refine(conj To(conj Eq(conj eq_refl(conj Storage _)))).
rewrite Frame,Final.
lazymatch type of End with evaluate(?q,?st)=_=>exact(YHK q eq_refl st fin _(eq_trans(evaluate_code_invariant _ _ _ _ Storage)Cu)End)end.
Qed.
End Qbc8.
Module Qbc9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB QT QU QuP Qbk QJ Qac Qfc Qbm QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition storage_guard(g h e:exp 64):=If g(If h(panLang.Return e)panLang.Skip)panLang.Skip.
Lemma YgbY(s t:S)g h e r:evaluate(storage_guard g h e,s)=(r,t) ->match r with None=>t=s|Some(panSem.Return _)=>Yl t=Yl s|_=>True end.
Proof.
unfold storage_guard;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try(injection E as<- <-;exact I).
destruct(negb _)in E;[|injection E as<- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s h)as[[[u]| |]|];try(injection E as<- <-;exact I).
destruct(negb _)in E;[|injection E as<- <-;reflexivity].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)in E;[destruct(_<=? 32)in E|];injection E as<- <-;first[reflexivity|exact I].
Qed.
Lemma YgbZ root(start s t:S)g h e tail v:reached root start(Seq(storage_guard g h e)tail)s ->evaluate(Seq(storage_guard g h e)tail,s)=(Some(panSem.Return v),t) ->Yl t=Yl s \/ (reached root start tail s/\evaluate(tail,s)=(Some(panSem.Return v),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_guard g h e,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;exact(YgbY _ _ _ _ _ _ G).
- pose proof(YgbY _ _ _ _ _ _ G)as Eq;change(u=s)in Eq;subst u.
right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.
Definition Ygba:=match Yi guestFn_account_has_storage with|DecCall _ _ _ _(Seq _(Seq _(Seq _ tail)))=>tail|_=>panLang.Skip end.
Theorem Ygbb root(start s t:S)key v:reached root start(Yi guestFn_account_has_storage)s ->code s=Yh ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_account_has_storage,s)=(Some(panSem.Return v),t) ->Yl t=Yl s \/exists x y,reached root start Ygba x/\Yl x=Yl s/\Ya x(strlit "addr")key/\
evaluate(Ygba,x)=(Some(panSem.Return v),y) /\Yl t=Yl y.
Proof.
intros At C K Run.
cbn[Yi body guestFn_account_has_storage]in At,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Get&Post&Tail&Frame&_).
assert(D:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
pose proof(Yx2(set_locals ls(dec_clock s))mid _ C Get)as Eq.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(U:Ya u(strlit "addr")key)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(YgbZ _ _ _ _ _ _ _ _ _ Post Tail)as[Early|(Next&Hs)];[left;exact(eq_trans Frame(eq_trans Early Eq))|].
lazymatch type of Hs with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl Hs)as(x&Lookup&Rest)end.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
destruct(Yc5 u x(Some(strlit "m")) (strlit "htab_get")_ Lookup)as(pc&ll&sh&rv&y& (args&_&Look&_) &Read&Exit&Loc).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cu D Look)as ->.
assert(Fx:Yl x=Yl s)by exact(eq_trans Exit(eq_trans(Yx2(set_locals ll(dec_clock u))y _ Cu Read)Eq)).
lazymatch type of Rest with evaluate(?q,_)=_=>assert(Reach:reached root start q x)by(eapply reached_child;[exact Next|apply seq_right_run;exact Lookup])end.
destruct(YgbZ _ _ _ _ _ _ _ _ _ Reach Rest)as[Early|(Miss&Body)];[left;exact(eq_trans Frame(eq_trans Early Fx))|].
right;exists x,last;refine(conj Miss(conj Fx(conj _(conj Body Frame)))).
unfold Ya;rewrite Loc;cbn[YD7];rewrite FLOOKUP_UPDATE;exact U.
Qed.
End Qbc9.
Module QbcA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaB Qbbv Qbc8 Qbc9 QT QU Qou Qbk QJ Qac Qfc Qbm QN Qam.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition Ygbc:=match Ygba with Seq _ tail=>tail|_=>panLang.Skip end.
Lemma Ygbd root(start s t:S)v:reached root start Ygbc s ->code s=Yh ->evaluate(Ygbc,s)=(Some(panSem.Return v),t) ->exists x y rv,reached root start(Yi guestFn_ws_storage_root_of)x/\
Yl x=Yl s/\evaluate(Yi guestFn_ws_storage_root_of,x)=(Some(panSem.Return rv),y) /\
Yl t=Yl y.
Proof.
intros At C Run.
cbn[Ygbc Ygba Yi body guestFn_account_has_storage]in At,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&Site&Get&_&Tail&Frame&_).
assert(D:FLOOKUP Yh(strlit "ws_account_has_storage")=Some([(strlit "addr",One)],(Yi guestFn_ws_account_has_storage,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C D L)as ->.
assert(Fm:Yl t=Yl mid).
{ rewrite Frame;lazymatch type of Tail with evaluate(?q,?st)=_=>exact(YHK q eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Get)C)Tail)end. }
cbn[Yi body guestFn_ws_account_has_storage]in Site,Get.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Get)as(args&pc&bindings&sh&rv&y&fin&Args&Look&To&Storage&Post&End&Final&_).
assert(Fn:FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yi guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists;exists y,rv;refine(conj To(conj eq_refl(conj Storage _))).
rewrite Fm,Final.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Post End)as(aa&bb&ll&rr&res&z&stop&_&Lookup&_&Compare&_&Rest&Exit&_).
assert(Cy:code y=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Storage)C).
assert(Eq:FLOOKUP Yh(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yi guestFn_memeq,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cy Eq Lookup)as ->.
rewrite Exit;transitivity(Yl z).
- lazymatch type of Rest with evaluate(?q,?st)=_=>exact(YHK q eq_refl st stop _(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Cy)Rest)end.
- lazymatch type of Compare with evaluate(_,?st)=_=>exact(Y09 st z _ Cy Compare)end.
Qed.
Local Abbreviation mark_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Theorem Ygbe root(start s t:S)key v:reached root start deploy_checks s ->code s=Yh ->Ya s(strlit "addr")key ->evaluate(deploy_checks,s)=(Some(panSem.Return v),t) ->Yl t=Yl s \/exists x y a b r q,reached root start(Yi guestFn_record_pre_state_read)x/\
Yl x=Yl s/\Ya x(strlit "addr")key/\
evaluate(Yi guestFn_record_pre_state_read,x)=(Some(panSem.Return r),y) /\
reached root start(Yi guestFn_ws_storage_root_of)a/\
Yl a=Yl y/\
evaluate(Yi guestFn_ws_storage_root_of,a)=(Some(panSem.Return q),b) /\
Yl t=Yl b.
Proof.
intros At C K Run.
destruct(YgbX _ _ _ _ _ _ At C K Run)as[Same|(u&z&rv&To&Eu&Ku&Lookup&Ez)];[now left|].
assert(Cu:code u=Yh)by exact(eq_trans(f_equal(@code 64 HostMemory.HostMemory)Eu)C).
destruct(Ygbb _ _ _ _ _ _ To Cu Ku Lookup)as[Same|(m&n&Site&Em&Km&Miss&En)].
{ left;exact(eq_trans Ez(eq_trans Same Eu)). }
change(reached root start(Seq mark_call Ygbc)m)in Site.
destruct(YaD mark_call Ygbc m n rv eq_refl Miss)as(before&Mark&End).
assert(Visit:reached root start Ygbc before)by(eapply reached_child;[exact Site|apply seq_right_run;exact Mark]).
assert(Cm:code m=Yh)by exact(eq_trans(f_equal(@code 64 HostMemory.HostMemory)Em)Cu).
destruct(Ygbd _ _ _ _ _ Visit(eq_trans(evaluate_code_invariant _ _ _ _ Mark)Cm)End)as(a&b&q&Hit&Start&Body&Exit).
destruct(Yc5 m before None _ _ Mark)as(pc&l&sh&r&y& (vs&Args&LookupM&Tick) &Write&Out&Loc).
assert(Enter:QJ.entry_call m(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite Km in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yi guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in LookupM;rewrite Cm,Fn in LookupM;destruct(_&&_)%bool in LookupM;[injection LookupM as<- <- <-|discriminate LookupM].
lazymatch type of Write with evaluate(_,?x)=_=>right;exists x,y,a,b,r,q end.
refine(conj _(conj(eq_trans Em Eu)(conj eq_refl(conj Write(conj Hit(conj(eq_trans Start Out)(conj Body(eq_trans Ez(eq_trans En Exit))))))))).
eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|eapply called_run;exact Enter].
Qed.
End QbcA.
Module QbcB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QCV Qbbx Qbbp QMK QZc QbZc Qbc3 QbbE Q1z QbbY QIy Qbc7 Qyq QbcA Qar QY QT QU Qkd Qb0 Qan Qap QaD QQ QSw Qab Qai QJ Qac Qah Qaa QaR QN QG Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygbf(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\
FLOOKUP(locals z)(strlit "deployable")=Some v/\
Live ev rec(ev+n2w 112)%w z/\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem Ygbg input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->Ygb7 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->Ygbf post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Keep).
refine(conj(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yy HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(Yhg a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YUH m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La&Ra&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YQP x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End)))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End QbcB.
Module Q0m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCV QNO QbXy QbY4 Qcf Qx7 QjF QT QU QaJ Qbp Qf1 QJc QEe QbEV QRl QaN QQ Qbk QaE QJ Qac Qah Qil QN Qat QR9.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYH QbEZ QWN Qkd QEr Qab Qam Qbg QHs.
Definition creation_args second:=if second:bool then Yfa3 else create_args.
Definition YCd second:=DecCall(strlit "started")One(strlit "generic_create")(creation_args second)QEr.after_started.
Definition creation_body second:=Yi(if second:bool then guestFn_op_create2 else guestFn_op_create).
Definition Y1c(u en mid t:S)r:=
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\
evaluate(YbF,en)=(r,mid) /\Yl t=Yl mid) \/
(exists v w,evaluate(YbF,en)=(Some(panSem.Return v),mid) /\
evaluate(QEr.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,w) /\
Yl t=Yl w).
Definition creation_trace(h t:S)second(r:option(result 64)):Prop:=
(exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/exists pre u ls rt mid,evaluate(creation_prefix second,h)=(None,pre) /\Yy pre=Yy u/\
caller_path Yjk(YCd second)u(creation_body second)h/\
QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt/\
reached(creation_body second)h YbF(set_locals ls(dec_clock u)) /\
Y1c u(set_locals ls(dec_clock u))mid t r.
Lemma YPv(h t:S)second r:mapped h ->
(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(creation_body second,h)=(r,t) ->creation_trace h t second r.
Proof.
intros M Shape Run;unfold creation_trace.
set(target:=YCd second).
assert(Cut:prefix_target Yjk[] (creation_body second)=Some target)by(destruct second;[exact create2_cut|exact YfZr]).
enough((exists ex,evaluate(creation_prefix second,h)=(Some(Exception(strlit "EvmErr")ex),t)) \/exists u last,caller_path Yjk target u(creation_body second)h/\
reached(creation_body second)h target u/\evaluate(target,u)=(r,last))as[Early|(u&last&Path&Site&Bind)];[now left| |].
- right;destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
unfold target,YCd in Bind,Site.
assert(Body:forall b ls rt,QJ.entry_call u(strlit "generic_create")(creation_args second)b ls rt ->b=YbF).
{ intros b ls rt(vs&_&Look&_);exact(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)YfZs Look). }
destruct Shape as[(v& ->)|(ex& ->)].
+destruct(QWN.dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&mid&val&w&E&G&_&_&Tail&SF).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
*exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
*right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
+destruct(QWN.YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&mid&E&Cases).
pose proof(Body _ _ _ E)as ->.
exists pre,u,ls,rt,mid;refine(conj Exec(conj Data(conj Path(conj E(conj _ _))))).
*exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ E)).
*destruct Cases as[(G&SF)|(val&w&G&_&_&Tail&SF)].
-- left;exists ex;exact(conj eq_refl(conj G(eq_trans Exit SF))).
-- right;exists val,w;exact(conj G(conj Tail(eq_trans Exit SF))).
- destruct Shape as[(v& ->)|(ex& ->)].
+destruct(YgK _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
+destruct(YDJ _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
End Q0m.
Module QbcC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QbXv QOZ QIy QbbF QbYI QPD QSP QbXu Qx7 QyR QY QT Qot Qd2 Qcx QZ Qap QbU Qbp QbK Qgv QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab Q4s Qao QJ Qbu Qah Qby Qkx QN Qam Qau Q0H QYH QbEX QbEZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import QHs.
 
Definition fills_output(k:mlstring) (size:word 64)f(args:list(exp 64)):bool:=match args with|[_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 32) &&bool_decide(f=strlit "u256_to_be32")
|[_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_contract_address")
|[_;_;_;_;Var Local dst]=>bool_decide(k=dst) &&bool_decide(size=n2w 24) &&bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.
Definition output_pair k size f args tail:prog 64:=DecCall k One(strlit "alloc")[panLang.Const size](Seq(panLang.Call(Some(None,None))f args)tail).
Definition Ygbh second f:=
(YwA f&&negb(Ydx Yh4 f)) ||YfZt f||
(bool_decide(f=strlit "extend_memory") ||(negb second&&bool_decide(f=strlit "get_account"))).
Fixpoint pair_store second(fuel:nat) (q:prog 64):bool:=YpH q||match fuel,q with|S n,DecCall k One g[panLang.Const size] (Seq(panLang.Call(Some(None,None))f args)tail)=>bool_decide(g=strlit "alloc") &&fills_output k size f args&&Yj9(pair_store second n)(effect_function(Ygbh second)5)tail|_,_=>false end.
Lemma Ygbi second:Yj9(pair_store second 2)(effect_function(Ygbh second)5)(creation_prefix second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Lemma Ygbj second n q:pair_store second n q=true ->YpH q=false ->exists fuel k size f args tail,n=S fuel/\q=output_pair k size f args tail/\
fills_output k size f args=true/\
Yj9(pair_store second fuel)(effect_function(Ygbh second)5)tail=true.
Proof.
destruct n as[|n];cbn[pair_store];intros H Off;rewrite Off in H;[discriminate H|].
cbn[orb]in H.
repeat match type of H with context[match ?u with _=>_ end]=>destruct u;try discriminate H end.
apply andb_true_iff in H as[Both Check];apply andb_true_iff in Both as[Name Fill].
apply bool_decide_spec in Name;subst.
do 6 eexists;split;[reflexivity|split;[reflexivity|auto]].
Qed.
End QbcC.
Module QbcD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QbXv QOZ QIy QbbF QbYI QPD QSP QbXu Qx7 QyR QY QT Qot Qd2 Qcx QZ Qap QbU Qbp QbK Qgv QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab Q4s Qao QJ Qbu Qah Qby Qkx QN Qam Qau Q0H QYH QbEX QbEZ QHs QbcC Qaa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qjn Qkh.
Definition YLK:=mark_bind "ca" "alloc".
Definition creation_cut(early second:bool):=if early then before_mark YLK(creation_prefix second)else creation_prefix second.
Lemma Ygbk early second:Yj9(pair_store second 2)(effect_function(Ygbh second)5)(creation_cut early second)=true.
Proof. destruct early;[destruct second;vm_compute;reflexivity|apply Ygbi]. Qed.
Lemma Ygbl {F} early second(h en:state 64 F)f args:reached(creation_cut early second)h(panLang.Call(Some(None,None))f args)en ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en.
Proof.
destruct early;[|auto];unfold creation_cut.
remember(panLang.Call(Some(None,None))f args)as q eqn:E.
intro R.
assert(Images:exists site,reached(creation_prefix second)h site en/\YeG9 YLK site q).
{ clear E;induction R as[|a v b t At(site&Path&Rel)Step].
- exists(creation_prefix second);split;[constructor|right;reflexivity].
- destruct(YeGA _ _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
subst q;destruct Images as(site&A& [Eq|Eq]);[now rewrite<-Eq|].
destruct site;cbn[before_mark]in Eq;try match type of Eq with context[if ?test then _ else _]=>destruct test in Eq end;try discriminate;rewrite Eq;exact A.
Qed.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Definition Y3Q(root:prog 64)(h:state 64 F)(R:state 64 F->Prop):Prop:=forall k size f args tail,fills_output k size f args=true ->
(forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->R x ->R z) ->Yd0 root h R tail ->Yd0 root h R(output_pair k size f args tail).
Lemma Ygbm(h:state 64 F)early second:mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YN site f args ->YcF(creation_cut early second)h Inv site f args) ->Y3Q(creation_cut early second)h Inv ->Yd0(creation_cut early second)h Inv(creation_cut early second).
Proof.
intros M Writers Pair.
enough(Scan:forall n q,Yj9(pair_store second n)(effect_function(Ygbh second)5)q=true ->Yd0(creation_cut early second)h Inv q)by exact(Scan _ _(Ygbk early second)).
intros n;induction n as[|n IH].
all:intros q Check e r y At Ie Run Flow.
all:refine(YgZZ o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ _(fun f=>negb second&&bool_decide(f=strlit "get_account"))_ r Check _(path_mapped _ _ _ _ M At)_ _ Ie Run Flow).
all:try solve[intros f B;unfold Ygbh in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold YfZt in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z(Yn _ _ _ _ _ _ At Visit));unfold Ygbh in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R];
[unfold YfZt in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(Ygbj _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(Ygbj _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z(Yn _ _ _ _ _ _ At Visit)).
Qed.
End Prefix.
End QbcD.
Module QbcE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbS Q0m QbbV QbbR Q6h QU Qkd Q2W Qbc Qb3D QaZ QYH QaN Qbk QJ QN QaeH.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import alist.
Import extra.
Lemma Ygbn(u:S)second ls rt key:code u=Yh ->Ya u(strlit "ca")key ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt ->Ya(set_locals ls(dec_clock u))(strlit "contract_address")key.
Proof.
intros C K(vs&A&Look&_).
assert(Args:creation_args second=List.map(fun k=>Var Local(strlit k))["endowment";"ca";"s";"n"])by(destruct second;reflexivity).
rewrite Args in A;cbn[List.map extra.OPT_MMAP eval]in A;rewrite K in A.
destruct(FLOOKUP(locals u)(strlit "endowment"))as[v|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "s"))as[a|]in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "n"))as[b|]in A;[|discriminate A].
injection A as<-.
unfold lookup_code in Look;rewrite C,YfZs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ygbo(en x z:S)val key:caller_path account_mark sender_site x YbF en ->Ya en(strlit "contract_address")key ->Ya(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")key.
Proof.
intros Path K;rewrite YgZr in Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
pose proof(YdJb _ _ _ _ _ Guard)as ->.
destruct(YUS _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&_&P1).
destruct(YUS _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&_&P2).
destruct(Qb3D.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
unfold sender_read in P3.
destruct(YUS _ _ _ _ _ _ _ _ P3 eq_refl)as(m&_&P4).
destruct(YUS _ _ _ _ _ _ _ _ P4 eq_refl)as(v&_&Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
apply Yat;[discriminate|].
change(Ya x(strlit "contract_address")key);rewrite X.
do 2(apply Yat;[discriminate|]).
rewrite creation_set_retdata_shape in Clear.
unfold Ya;rewrite(YhL _ _ _ _ Clear).
do 2(apply Yat;[discriminate|]);exact K.
Qed.
End QbcE.
Module QbcF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0m QU Qb0w Qjn QYH QaN QQ Qbk Qab QJ QN Qae QRv Qad QbcD QbbS QbcE Qkd QTl QbbR Qac Qbp.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition YUR second:=match first_mark YLK(creation_body second)with Some p=>p|_=>panLang.Skip end.
Lemma Ygbp second:first_mark(fun p=>Yjk p||YLK p)(creation_body second)=Some(YUR second) /\
YLK(YCd second)=false/\YLK(YUR second)=true/\
YUR second=DecCall(strlit "ca")One(strlit "alloc")[panLang.Const(n2w 24)](YelW(YUR second)) /\
spine_keeps(strlit "ca")Yjk(YelW(YUR second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.
Theorem Ygbq(h u:S)second:mapped h ->caller_path Yjk(YCd second)u(creation_body second)h ->exists x z ca,caller_path(fun p=>Yjk p||YLK p)(YUR second)x(creation_body second)h/\Yo x ca/\
memory z=memory x/\Yo z(Yab ca(n2w 24)) /\
(w2n ca<=w2n Yz ->w2n ca+24<=w2n(Yab ca(n2w 24))) /\
w2n(Yab ca(n2w 24))<=w2n Yz/\
caller_path Yjk(YCd second)u(YelW(YUR second))
(set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)) /\Ya u(strlit "ca")ca/\
reached(creation_body second)h(YelW(YUR second))
(set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z)).
Proof.
intros M P;destruct(Ygbp second)as(First&Different&Marked&Shape&Keep).
destruct(YelZ Yjk YLK _ _ _ _ P)as[L|(nd&x&_&To&Rest)].
{ pose proof(Yeh2 _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(Yeh2 _ _ _ _ _ To)as F;rewrite First in F;injection F as<-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof R as Site;rewrite Shape in Rest,Site.
inversion Rest as[Mk| | |k sh f args q s pc ls rt v z Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(Y9l x z _ _ _ _ _(proj1 Mx)Enter Ev)as(ca&nb&Hp&Av& -> &Mem&_&_&_&_&Hn&Room&Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
exists x,z,ca;refine(conj To(conj Hp(conj Mem(conj Hn(conj Room(conj Lim(conj Path _))))))).
split.
2:{ exact(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ x _ _ _ _ _ Enter Ev S1 eq_refl)). }
unfold Ya;rewrite(YelY _ _ _ _ _ _ Path Keep);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ygbr second:before_mark(fun p=>Yjk p||YLK p)(creation_body second)=creation_cut true second.
Proof. destruct second;reflexivity. Qed.
Theorem Ygbs(h u x z:S)second ls rt val:mapped h ->caller_path Yjk(YCd second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt ->caller_path account_mark QbbS.sender_site x YbF(set_locals ls(dec_clock u)) ->exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\Yo prior ca/\
(w2n ca<=w2n Yz ->w2n ca+24<=w2n(Yab ca(n2w 24))) /\
w2n(Yab ca(n2w 24))<=w2n Yz/\
Ya(set_var(strlit "sender")val(set_locals(locals x)z))(strlit "contract_address")ca.
Proof.
intros M Path Enter Sender.
destruct(Ygbq h u second M Path)as(a&b&ca&To&Hp&_&_&Room&Limit&_&LocalKey&_).
destruct(Yz0 _ _ _ _ _ To)as(prior&E&Frame).
rewrite Ygbr in E.
exists prior,ca;refine(conj E(conj _(conj Room(conj Limit _)))).
- unfold Yo;rewrite(f_equal globals Frame:globals prior=globals a);exact Hp.
- exact(Ygbo _ _ _ _ _ Sender(Ygbn u second ls rt ca(proj1(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path)))LocalKey Enter)).
Qed.
End QbcF.
Module QbcG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei QaB QbbE QbXx QbbF Qe0 QGi QY QT Qa2 QqV Qj2 Qb0 Qcx QZ Qap QaL QaG QbU Qak Qbg QEr Q0E QbDI Qbn QpP QQ QeF Qhy Qrq Qab Qbl Qac Qah Qa61 QoD QN QEL QkJ Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbbG Q0m QbbW QZc Qkd QJ Qaa QbNL.
Lemma Ygbt(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->Yv3 ev rec s t \/Yga0 s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(Yga1 _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s),
(f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
pose proof(YJO ev rec s u Eq St)as A.
assert(Check:Yeh(effect_function YcH 1)YfZy=true)by(vm_compute;reflexivity).
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(v& ->)];[exact I|reflexivity]).
pose proof(YgYz ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A))Rej Fl)as B.
exact(YwF ev rec s u t A(YwF ev rec u last t B(YJO ev rec last t Exit(proj1(proj1 B))))).
Qed.
Lemma Ygbu(u en mid t post last:S)ev rec r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YaX r ->Y1c u en mid t r ->Yl mid=Yl last ->Yv3 ev rec post last ->Yv3 ev rec post t.
Proof.
intros M Fr Gap Flow[(ex&_&Run&Exit)|(val&w&Run&Tail&Exit)]E A.
- exact(YwF ev rec post last t A(YJO ev rec last t(eq_trans Exit E)(proj1(proj1 A)))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in*.
pose proof(YJO ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(YQ _ _ _ _ Run M).
pose proof(YgYz ev rec Fr Gap _ v w 1 _ started_tail_checked Mv(proj1(proj1 B))Tail Flow)as C.
exact(YwF ev rec post last t A(YwF ev rec last v t B(YwF ev rec v w t C(YJO ev rec w t Exit(proj1(proj1 C)))))).
Qed.
End QbcG.
Module QbcH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qei Qbe QhN QbW4 QCV QbXv QOZ QIy QbbF QbYI QPD QSP QbXu Qx7 QyR QY QT Qot Qd2 Qcx QZ Qap QbU Qbp QbK Qgv QUH QEe Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab Q4s Qao QJ Qbu Qah Qby Qkx QN Qam Qau Q0H QYH QbEX QbEZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import QHs.
Import QbcC QbcD Qad Qaa Qbg Qae QU.
Section Output.
Context {F:Type}(root:prog 64)(h:state 64 F)(R:state 64 F->Prop).
Definition Ygbv:Prop:=forall k size f args x hp en b ls rt val z,fills_output k size f args=true ->reached root h(panLang.Call(Some(None,None))f args)en ->R x ->Yo x hp ->w2n(Yab hp size)<=w2n Yz ->
(w2n hp<=w2n Yz ->w2n hp+w2n size<=w2n(Yab hp size)) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yab hp size)) ->memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->QJ.entry_call en f args b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->R z.
Lemma output_quiet k size f args:fills_output k size f args=true ->YeH f=true.
Proof.
unfold fills_output;intro A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end;apply andb_true_iff in A as[_ A];apply bool_decide_spec in A;subst f;vm_compute;reflexivity.
Qed.
Lemma Ygbw:mapped h ->Ygbv ->Y3Q root h R.
Proof.
intros M Step k size f args tail Fill Same Tail x r t At Live E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold output_pair in E,At;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock x=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call x(strlit "alloc")[panLang.Const size]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
2:{ injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjE(b,set_locals ls(dec_clock x))(proj1 Mx)
(Yr4 x _ _ b ls rt(proj1 Mx)Enter ltac:(vm_compute;reflexivity))_ _ B ex eq_refl). }
destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(Sh&Ret);apply bool_decide_spec in Sh,Ret.
set(en:=set_var k v(set_locals(locals x)u))in*.
set(call:=panLang.Call(Some(None,None))f args)in*.
assert(Site:reached root h(Seq call tail)en)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
destruct(evaluate(Seq call tail,en))as[o last]eqn:Run in E;injection E as<- <-.
match goal with|-R ?out=>refine(Same last out eq_refl eq_refl eq_refl _)end.
injection A as<-.
assert(Fd:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st u size v(proj1 Mx)eq_refl B)as(hp&Ptr&Room&Limit& -> &Mem&G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Byte&_).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ M Site).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(call,en))as[out mid]eqn:Write in Run.
assert(AtC:reached root h call en)by(eapply reached_child;[exact Site|constructor]).
assert(Post:out=None/\R mid).
{ assert(Good:YaX out)by(destruct out;[injection Run as<- <-;exact Flow|exact Logic.I]).
unfold call in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|injection Write as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|injection Write as<- <-;contradiction].
destruct(clock en=?0)eqn:Clk in Write;[injection Write as<- <-;contradiction|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:QJ.entry_call en f args p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try solve[injection Write as<- <-;contradiction].
- destruct(negb _)in Write;[injection Write as<- <-;contradiction|].
injection Write as<- <-;split;[reflexivity|].
match goal with|-R ?w=>refine(Same z w eq_refl eq_refl eq_refl _)end.
refine(Step k size f args x hp en p l sh val z Fill AtC Live Ptr Limit Room Mem G D Byte _ Ent Body).
unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- injection Write as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(YjE(p,set_locals l(dec_clock en))(proj1 Men)
(Yr4 en _ args p l sh(proj1 Men)Ent(output_quiet _ _ _ _ Fill))_ _ Body ex eq_refl). }
destruct Post as(-> &I).
exact(Tail mid _ last(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Write))I Run Flow).
Qed.
End Output.
End QbcH.
Module QbcI.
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
Import QaA QbSB QbSC QHf QY QBg QMj Qsq Qr8 Qn9 QbAa QfQ QaD QkZ Qd6 Qbh QaI QN Qaq Qas QbSD QCV QRi QbW5 QkL QIy Qb6 QbXz QcI Qjp Qty Qar Qap QaU QaF Qan Qae QFy Qb0 Qt2 Qgv QkJ QbK Qau Qmj QRV QakO QaQ QaW Qea QlH Qbq Qa9 Qk3 QbbE Qad Qce QZ Qby.
Import alist.
Import extra.
Import QSa QbcC QbcH QT QAS QnV Qmg QhK Qbb QJ QU QQ.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition writer_cells {F}(en z:state 64 F)(hp:word 64):Prop:=globals z=globals en/\
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory en a) /\
(forall a,scratchStart<=w2n a ->memory z a=memory en a).
Lemma Ygbx {F}(x en z:state 64 F)hp size body ret:Yo x hp ->w2n(Yab hp size)<=w2n Yz ->w2n hp+w2n size<=w2n(Yab hp size) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yab hp size)) ->memaddrs en=memaddrs x ->be en=be x ->evaluate(body,en)=(Some(panSem.Return ret),z) ->writer_cells en z hp ->fresh_output x z hp(Yab hp size).
Proof.
intros P Max Room Mem Gl D B Run(G&Low&High).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz&_&Bz&_).
constructor.
- exact P.
- unfold Yo;rewrite G,Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- lia.
- intros k Ne;rewrite G,Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(eq_trans Dz D).
- exact(eq_trans Bz B).
- intros a A End;rewrite(Low a A End),Mem;reflexivity.
- intros a A;rewrite(High a A),Mem;reflexivity.
Qed.
Lemma Ygby {F}(en z:state 64 F)hp ret:code en=Yh ->Ya en(strlit "out")hp ->w2n hp+32<=scratchStart ->evaluate(Yi guestFn_u256_to_be32,en)=(Some(panSem.Return ret),z) ->writer_cells en z hp.
Proof.
intros C Key Room Run.
destruct(YdPA en z hp ret C Key ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia)Run)as(G&W).
split;[exact G|split;intros;apply W;lia].
Qed.
Definition output_callee(f:mlstring) (size:word 64)(b:prog 64):Prop:=
(size=n2w 32/\f=strlit "u256_to_be32" /\b=Yi guestFn_u256_to_be32) \/
(size=n2w 24/\
((f=strlit "compute_contract_address" /\b=Yi guestFn_compute_contract_address) \/
(f=strlit "compute_create2_contract_address" /\b=Yi guestFn_compute_create2_contract_address))).
Lemma Ygbz {F}(en:state 64 F)k size f args hp b ls rt:code en=Yh ->fills_output k size f args=true ->Ya en k hp ->QJ.entry_call en f args b ls rt ->output_callee f size b/\Ya(set_locals ls(dec_clock en))(strlit "out")hp.
Proof.
intros C A Key(vs&Eval&Look&_).
assert(F1:FLOOKUP Yh(strlit "compute_contract_address")=Some(
[(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(Yi guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
assert(F2:FLOOKUP Yh(strlit "compute_create2_contract_address")=Some(
[(strlit "addr",One);(strlit "salt",One);(strlit "code",One);(strlit "n",One);(strlit "out",One)],
(Yi guestFn_compute_create2_contract_address,One)))by(vm_compute;reflexivity).
unfold fills_output in A.
repeat match type of A with context[match ?u with _=>_ end]=>destruct u;try discriminate A end.
all:apply andb_true_iff in A as[A Name];apply andb_true_iff in A as[Dst Size];apply bool_decide_spec in Dst,Size,Name;subst f size;rewrite<-Dst in Eval;cbn[extra.OPT_MMAP]in Eval;unfold Ya in Key;change(eval en(Var Local k))with(FLOOKUP(locals en)k)in Eval;rewrite Key in Eval;repeat match type of Eval with context[eval ?st ?q]=>destruct(eval st q);try discriminate Eval end;cbn in Eval;try discriminate Eval;injection Eval as<-;unfold lookup_code in Look;rewrite C in Look;first[rewrite YeXl in Look|rewrite F1 in Look|rewrite F2 in Look];destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;
[unfold output_callee;auto 8|unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
End QbcI.
Module Q3h.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYD Qx7 QbRQ QT Qpg QYF Qax Qap Qbp Qf1 QQ QjI QXY QE1 QbRP Qab ReachKey Qao QJ QN QAs QbRO.
Import QbU QU Qad Qxo QZ.
Import extra.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Definition alive_call(q:prog 64):bool:=match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "is_account_alive")
|_=>false end.
Definition Ygc0:=Eval vm_compute in grow_bad alive_call[]20.
Definition YV8 f:=negb(Ydx Ygc0 f).
Definition Ygc1 op q:=alive_call q&&match q with|panLang.DecCall _ _ _[Var Local name]_=>negb(bool_decide(name=YgV op))
|_=>true end.
Example alive_closed:forallb(YaG alive_call YV8)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example funds_alive_scan op:(op=241 \/op=242) ->donly alive_call YV8 8(YeC op)=true/\
rrk_check alive_call YV8(fun _=>true)(fun _=>true)(YgV op)(YKQ op)=true/\
forallb(YaG(Ygc1 op)YV8)(functions guestAst)=true/\
excludes_site(Ygc1 op)YV8(YeC op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Lemma YWz {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YH ev ->YfV e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->forall site x args p ls rt,reached(YeC op)e site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Enter.
destruct(YgTM op Op)as(Cut&_&Scan&_).
destruct(funds_alive_scan op Op)as(Only&Check&Closed&No).
assert(Mk:alive_call site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(YgBk alive_call YV8(YgV op)alive_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&Kz).
pose proof(proj2(YgBc alive_call YV8(fun _=>true)(fun _=>true)(YgV op)(YKQ op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdGT;intros;exact I)alive_closed(YKQ op)Check
z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)No At)as E.
unfold Ygc1 in E;rewrite Mk in E.
assert(Args:args=[Var Local(YgV op)]).
{ destruct site;try discriminate E;destruct Here as(_& <-).
repeat match type of E with context[match ?u with _=>_ end]=>destruct u;try discriminate E end.
cbn[andb]in E;apply Bool.negb_false_iff in E;apply bool_decide_spec in E;now subst. }
subst args;destruct Enter as(vs&Av&Look&_).
cbn[extra.OPT_MMAP eval]in Av;rewrite Key in Av;injection Av as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End Q3h.
Module QbcJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe QkL QCV Q1z QbbY QIy Qyq Qar QY QT QU Qan QZ Qap QbEa Qaj QaD QgB QQ Qa6 Qab Qai QJ QaV Qah Qaa QN QkC QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Theorem Ygc2 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->C en ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yj z ev 32=Yj en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yf5 en bs tx target Read Mode)as(Kp&Kb).
destruct(Y6T input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R&High).
split.
2:{ unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yj;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Ygc3 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account_optional)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->C en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yj z ev 32=Yj en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yf5 en bs tx target Read Mode)as(Kp&Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YfaB input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
split.
2:{ unfold Yj;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yj;apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Ygc4 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->record_words en z rec/\Yj z ev 32=Yj en ev 32.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ygc3 input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as(Mid&Len).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ transitivity(Yj y ev 32);[exact(f_equal(fun m=>m(ev+n2w 32)%w)(f_equal fst Data))|exact Len]. }
intros i I;unfold Yj.
transitivity(memory y(rec+n2w i)%w);[exact(f_equal(fun m=>m(rec+n2w i)%w)(f_equal fst Data))|exact(Mid i I)].
Qed.
End QbcJ.
Module QbcK.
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
Import Qeb QaB QbXs Qcy Qar QU2 QgT QML QiQ Qac Qjh QbVA QbXr Qty Qea QT QU Qan Qr8 Qaj QaD QOL QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qaa Qbh QaI QNe QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QbXt.
Theorem Ygc5 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YgSM bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YgSS bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms _
s t key ret(reached_root _ _)RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgSN bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QbcK.
Module QbcL.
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
Import QbMW Qij QlS QcI Qjp QhH QbTj Qxl Qcy QY QT Qag QU Qan Qaj QlU QQ QbS Qs4 Qn5 QWq Qab Qai QmQ Qaf QJ Qb8 Qaa QNq QaI QaR QNe QN Qaq QG Qae QxJ QOL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygc6 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Ykk input ctxt initial k sys after_block_read en D Sys(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(q' &oo&ff&ww&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Hh,Hq;rewrite Hq in Hh;injection Hh as<-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
destruct(QOL.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nb&B&Nb&Prior).
rewrite Bs in B;injection B as<-.
destruct(Yxk input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)as(other&Hother&_&_&_&_&_&_&BK).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf5z en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfx2 ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(Yfx1 ws(Yi guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgJg s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ Dom B _).
- exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtY s hp item Ready b len Seg);lia.
Qed.
End QbcL.
Module QbcM.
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
Import QaA Qb6 QT QU Qan Qaj QOL QQ QbS Qs4 Qn5 QWq Qab Qai QJ QiI Qaa QNq QaI QaR QNe QN QG QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygc7 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yb8 s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
apply(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YGF(Yi guestFn_get_account_optional)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y2k en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf5z en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yi guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
exact Own.
Qed.
End QbcM.
Module QbcN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbEt QkL QbMX QCV QbVB QfM QbXt QbW5 Q1z QbYB Qyq Qar QY QT QU Qan QZ Qap QS1 Qaj QaD QgB QQ Qa6 Qab Qai QJ QaV Qaa QN QkC QG Qd3 Qae Qbs QaA QjS Qbq Qb9 Qain Qas QaW Qbd QaQ QaH Qa9 Qcp QbcK QbcL Qbba QbcM QbTk QbEa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem Ygc8 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account_optional)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->C en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yf5 en bs tx target Read Mode)as(Kp&Kb).
destruct(Yfb1 input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia)Run)as(Iz&Lz).
assert(R:YeT en z bs tx msg fence first).
{ intros owns Own;exists owns;split;[|auto].
exact(Ygc7 input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM owns Own). }
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YfaB input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
destruct(proj2(Ygc5 input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W&Rest).
pose proof(YgaJ en z _(proj1 M)Run)as Keys.
pose proof(YgaI en z sp ret M Sp Run)as Sz.
split.
- split.
+split;[exact(Yqf o en z _ _ _ _ _ Reg R)|].
refine(YgT9 en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+split.
2:{ refine(conj(conj Iz Rest)(Yql o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
*intros L I;exact(YgJl input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
*intros ws item key I.
destruct Layout as(w&row&L&Work&_&_&_&Original&_).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(Ygc6 input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+refine(YiV en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yj;apply High;pose proof Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold YmO in Off.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ga as(hp&fp&top& (H&Fp&St) &Base&Hi&L&Le&Up&_&Af&As).
rewrite Sp in St;injection St as<-.
destruct(proj1(proj1 Iz))as(stop&_&_&_&Hz&Al&Lim&_).
destruct(YgaK en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(next&Ptr&Grow&_).
unfold Yo in Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists stop,fp,sp;split.
*split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
*exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
End QbcN.
Module QbcO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbEt QkL QbMX QCV QbVB QfM QbXt QbW5 Q1z QbYB Qyq Qar QY QT QU Qan QZ Qap QS1 Qaj QaD QgB QQ Qa6 Qab Qai QJ QaV Qaa QN QkC QG Qd3 Qae Qbs QaA QjS Qbq Qb9 Qain Qas QaW Qbd QaQ QaH Qa9 Qcp QbcK QbcL Qbba QbcM QbTk QbEa Qad QbcN Qbe Qah QbbY Qao.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Theorem paid_alive input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ygc8 input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(Move y);assumption.
Qed.
End QbcO.
Module QbcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q3h QCV QbcJ QbcO QHV QbW5 Q1z QbbY QRi QIy QbbQ QPD QTS Qyq Qar Qx7 QT QU Qkh Qan QZ Qap Qbp QaF Qf1 Qaj Qm5 QaD QgB Qgv Qk3 QQ Qa6 Qab Qai Qao QJ Qac Qaa QN QG Qam Qau Qad QY.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygc9 input ctxt s0 k sys h op ev rec a lower kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->Yyi s ev msg bs ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb0(Yi f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z/\record_words x z rec/\Yj z ev 32=Yj x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\YcL bs addr).
{ refine(YgZe op h x ev bs site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter _).
exact(YgNu s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:Yd6 en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgTf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygc2 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YWz op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygc4 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End QbcP.
Module QbcQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHu QT Qax QbU Qbj Qbw Q8g QbF2 QJ Qk7 Qaa QN QAs QEs QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Section Route.
Variables(target leaf:prog 64->bool) (allow:funname->bool).
Fixpoint route_to(p:prog 64):option(prog 64):=if target p then Some p else if leaf p then None else
match p with|Seq a b=>if excludes_site leaf allow a then route_to b else None|Dec _ _ _ b=>route_to b|DecCall _ _ f _ b=>if allow f then route_to b else None|_=>None end.
Hypothesis closed:forallb(YaG leaf allow)(functions guestAst)=true.
Lemma YgcA {F} p node:route_to p=Some node ->forall(s t:state 64 F)goal,code s=Yh ->reached p s goal t ->leaf goal=true ->exists x,reached p s node x/\reached node x goal t.
Proof.
induction p;intros Scan st last goal C Reach Mark;cbn[route_to]in Scan;destruct(target _)eqn:Test in Scan;try solve[injection Scan as<-;exists st;split;[constructor|exact Reach]].
all:repeat match type of Scan with context[if ?b then _ else _]=>destruct b eqn:? in Scan end;try discriminate Scan.
all:destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try congruence;pose proof(Yfi _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge)as Here.
- inversion Edge;subst.
destruct(IHp Scan _ _ _ Cu Tail Mark)as(x&A&B);exists x;split;[exact(Yn _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+match goal with H:excludes_site leaf allow _=true|-_=>pose proof(YaU leaf allow closed _ _ _ _ Cu H Tail);congruence end.
+destruct(IHp2 Scan _ _ _ Cu Tail Mark)as(x&A&B);exists x;split;[exact(Yn _ _ _ _ _ _ Here A)|exact B].
- inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _,H:allow _=true|-_=>pose proof(Yer leaf allow closed _ _ _ _ _ _ C E H)as No end.
pose proof(YaU leaf allow closed _ _ _ _ Cu No Tail);congruence.
+destruct(IHp Scan _ _ _ Cu Tail Mark)as(x&A&B);exists x;split;[exact(Yn _ _ _ _ _ _ Here A)|exact B].
Qed.
End Route.
Definition price_leaf(q:prog 64):bool:=wmark(strlit "code_address")q||match q with|panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "ext_code_of")
|_=>false end.
Definition YgcB:=Eval vm_compute in grow_bad price_leaf[]20.
Definition Y12 f:=negb(Ydx YgcB f).
Example price_leaf_closed:forallb(YaG price_leaf Y12)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YgcC op:=price_and_warm(YgV op)(YdGu op).
Example price_route op:(op=244 \/op=250) ->route_to price_site price_leaf Y12(YdM(Yi(Yid op)))=Some(YgcC op).
Proof. intros[->| ->];reflexivity. Qed.
End QbcQ.
Module QbcR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbRQ QT QU Qax Qap QbU QAU Qbj QQ QjI QP7 Qfq QXY QbRP QbF2 QpY ReachKey QbF4 QJ Qk7 Qaa QN QAs QEs QbRO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section PriceReach.
Variables(m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(YaG m ax)(functions guestAst)=true.
 
Lemma YgcD {F} ev rec root bs pl rows n0 bo arr tx log builder msg fence first nn:YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->forall p cut(s u:state 64 F)q bound,nsuffix nn p=Some cut ->donly m ax nn p=true ->mapped s ->Ylq s ev rec root bs pl rows n0 bo arr tx log builder msg fence first ->
(bound=true ->Ya s key(ev+n2w 240)%w) ->reached p s q u ->m q=true ->exists z,reached p s cut z/\reached cut z q u/\mapped z/\
Ylq z ev rec root bs pl rows n0 bo arr tx log builder msg fence first/\
(scanned_to key nn p bound=true ->Ya z key(ev+n2w 240)%w).
Proof.
intros Fe Fr Place;induction nn;intros p cut s u q bound Cut Check M Ps Prev At Mark.
- injection Cut as<-;exists s;split;[constructor|split;[exact At|split;[exact M|split;[exact Ps|]]]].
cbn[scanned_to];exact Prev.
- cbn[donly]in Check;apply andb_true_iff in Check as[Nm Rest].
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(a&en&Edge&More)].
{ rewrite Mark in Nm;discriminate Nm. }
destruct p;try discriminate Rest;cbn[nsuffix]in Cut.
apply andb_true_iff in Rest as[AxP Dn];apply andb_true_iff in AxP as[Ax Pr].
destruct(YrO _)as[cost|]eqn:Price in Pr;[clear Pr|discriminate Pr].
pose proof(proj1 M)as C.
inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer m ax closed _ _ _ _ _ _ C E Ax)as Off end.
assert(Ce:panSem.code(set_locals ls(dec_clock s))=Yh)by exact C.
pose proof(YaU m ax closed _ _ _ _ Ce Off More);congruence.
+lazymatch type of More with reached _(set_var ?k ?val(set_locals _ ?z0))_ _=>lazymatch goal with E:QJ.entry_call s ?f ?args ?b ?ls ?rt,B:evaluate(?b,_)=(Some(panSem.Return val),z0)|-_=>assert(Bind:YxF s(set_var k val(set_locals(locals s)z0))k f args)by(destruct E as(vs&A&L&_);exists vs,b,ls,rt,val,z0;auto);pose proof(YQ _ _ _ _ B M)as Mu;pose proof(YgBj s _ k f args ev rec root bs pl rows n0 bo arr tx log builder msg fence first cost Price M Fe Fr Place(proj1 Ps)Bind)as Pm;pose proof(YZZ s _ k f args ev cost bs pl rows n0 bo arr tx log builder msg fence first Price M Fe(proj1(proj1(proj2(proj2(proj1 Ps)))))Bind(proj2 Ps))as Im;pose proof(proj1 Ps)as(_&_&Stack&_);pose proof(YdFk key s _ ev bound k f args M(proj1 Stack)Bind Prev)as Km;destruct(IHnn _ cut(set_var k val(set_locals(locals s)z0))u q(YdFj key bound k f)Cut Dn Mu(conj Pm Im)Km More Mark)as(z&Path&Last&Mz&Pz&Kz);exists z;split;[exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)Path)|split;[exact Last|split;[exact Mz|split;[exact Pz|]]]];cbn[scanned_to];rewrite Price;exact Kz
end end.
Qed.
End PriceReach.
Import ListNotations.
Definition YgcE:=Eval vm_compute in grow_bad price_site[]20.
Definition outside_price f:=negb(Ydx YgcE f).
Example closed_price:forallb(YaG price_site outside_price)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example price_scan op:(op=244 \/op=250) ->donly price_site outside_price 7(YdM(Yi(Yid op)))=true/\
rrk_check price_site YfbR(wlf op)wal(YgV op)(Yog op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem YgcF {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped e ->YH ev ->let J:=fun u=>Ylq u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(YdM(Yi(Yid op)))e goal x ->price_site goal=true ->J x/\Ya x(YgV op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(price_scan op Op)as(Scan&Check).
destruct(YgcD price_site outside_price(YgV op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)_ _ e x goal false(cut_setup op Op)Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
split.
- exact(YfbV op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz Kz Rs Mk).
- exact(proj2(YgBc price_site YfbR(wlf op)wal(YgV op)(Yog op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdGT;intros;exact I)price_spine_checked(Yog op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End QbcR.
Module QbcS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcQ QTS QHu Qar QT QU QYF Q5g QEB Qbc Qax Qap QAU QgB Q8w Qbj Qbw QG6 QQ Qfq QE1 Q2z Q8g QbGX Q8L Qao QJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgcG(q:prog 64):bool:=match q with|DecCall _ _ f _ b=>Y12 f&&excludes_site price_leaf Y12 b|panLang.Call(Some(_,None))f _=>Y12 f|_=>false end.
Lemma YgcH q(s x:S)site:YgcG q=true ->mapped s ->reached q s site x ->price_leaf site=true ->site=q/\x=s.
Proof.
intros Scan M At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&Tail)];[auto|].
pose proof(proj1 M)as C;pose proof(Yfi _ _ _ _ C Edge)as Cu.
assert(No:excludes_site price_leaf Y12 a=true).
{ destruct Edge;try discriminate Scan.
- destruct kind as[[d[hand|]]|];try discriminate Scan.
exact(Yer _ _ price_leaf_closed _ _ _ _ _ _ C H Scan).
- apply andb_true_iff in Scan as[A B].
exact(Yer _ _ price_leaf_closed _ _ _ _ _ _ C H A).
- apply andb_true_iff in Scan;exact(proj2 Scan). }
pose proof(YaU _ _ price_leaf_closed _ _ _ _ Cu No Tail);congruence.
Qed.
Lemma YgcI op:(op=244 \/op=250) ->YgcG YiW=true/\YgcG(YdGu op)=true/\
YgcG delegated_warm=true/\excludes_site price_leaf Y12 delegation_charge=true.
Proof. intros[->| ->];vm_compute;auto. Qed.
Lemma charge_site(s x:S)site:mapped s ->reached(Seq delegation_charge delegated_warm)s site x ->price_leaf site=true ->site=delegated_warm/\evaluate(delegation_charge,s)=(None,x).
Proof.
intros M At Mark.
destruct(YgcI 244(or_introl eq_refl))as(_&_&Check&No).
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(a&u&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ price_leaf_closed _ _ _ _(proj1 M)No Tail);congruence.
- assert(Mu:mapped u)by(eapply YQ;[eassumption|exact M]);destruct(YgcH _ _ _ _ Check Mu Tail Mark)as(-> & ->);auto.
Qed.
Section Exclusion.
Context(ev rec bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Local Abbreviation J:=(fun x:S=>Ylq x ev rec ev bs pl rows n bo arr tx log builder msg fence first).
Definition YgcJ site(x:S):Prop:=exists f args p ls rt,YN site f args/\QJ.entry_call x f args p ls rt/\
(f=strlit "warm_address" ->~YFh(set_locals ls(dec_clock x))ev) /\
(f=strlit "ext_code_of" ->let en:=set_locals ls(dec_clock x)in
Yet en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,Ya en(strlit "addr")target/\Yd6 en bs tx target).
Lemma YgcK(x:S)k sh name tail key:mapped x ->Yet x bs pl rows n bo arr tx log builder msg fence first ->Ya x name key ->Yd6 x bs tx key ->
~YgcJ(DecCall k sh(strlit "ext_code_of")[Var Local name]tail)x.
Proof.
intros M Handles Word Key(f&args&p&ls&rt& (<- & <-) & (vs&Args&Look&_) &_&Bad).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
apply(Bad eq_refl).
- match goal with|-Yet ?st _ _ _ _ _ _ _ _ _ _ _ _=>exact(conj(Yis x st _ _ _ _ _ _ _ _ _ _ _ _(proj1 Handles)eq_refl eq_refl eq_refl)(proj2 Handles))end.
- exists key;split;[reflexivity|eapply YCV;[exact Key|reflexivity|reflexivity|reflexivity]].
Qed.
Lemma YgcL(g x:S)val site:mapped g ->YH ev ->J g ->YdGm g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached YTv g site x ->price_leaf site=true ->~YgcJ site x.
Proof.
intros M Fr(Live&_)Priced Dl Project At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold YTv in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>cbn[eval]in Eq;rewrite Dl in Eq;destruct Priced as[(other& ->)|(key&fee&R&Rel)];
[injection Eq as<-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as<-]end.
- change(reached panLang.Skip g site x)in Tail.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(? & ? &Impossible&_)];[discriminate Mark|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g site x)in Tail.
destruct(charge_site g x site M Tail Mark)as(-> &Run).
destruct(YdGo g x ev rec ev bs pl rows n bo arr tx log builder msg fence first key M Fr Fr(or_introl eq_refl)Live Rel Run)as(_&K&Loc).
intros(f&args&p&ls&rt& (<- & <-) &Enter&Bad&_).
apply(Bad eq_refl);exists key;split;[|exact K].
exact(Y6O x(strlit "code_address")key p ls rt(YQ _ _ _ _ Run M)ltac:(unfold Ya;rewrite Loc;exact Word)Enter).
Qed.
Lemma YgcM tail(g x:S)val site:
(YgcG tail=true/\exists rest,tail=Ydet rest) ->mapped g ->YH ev ->J g ->YdGm g ev val ->Ydeg g bs tx val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached(Seq YTv tail)g site x ->price_leaf site=true ->~YgcJ site x.
Proof.
intros Op M Fr Entry Placed Pr Dl Project At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- exact(YgcL u x val site M Fr Entry Placed Dl(Project 1)Tail Mark).
- match goal with Run:evaluate(YTv,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(YQ _ _ _ _ Gate M)as Mu.
destruct(YgcH _ _ _ _(proj1 Op)Mu Tail Mark)as(-> & ->).
destruct Entry as(Live&Ix&Handles).
destruct(Ydes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)Live Ix Pr Placed Dl(Project 1)Gate)as(Iu& (flag&key&fee&Form&Ku) &Loc).
pose proof(Yfey g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr(or_introl eq_refl)Live Handles Placed Dl(Project 1)Gate)as Hu.
destruct(proj2 Op)as(rest& ->);unfold Ydet.
refine(YgcK u _ _ _ _ key Mu(conj Iu Hu)_ Ku).
unfold Ya;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma YgcN tail(mid x:S)val site:
(YgcG tail=true/\exists rest,tail=Ydet rest) ->mapped mid ->YH ev ->J mid ->YdGm mid ev val ->Ydeg mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price tail)mid site x ->price_leaf site=true ->~YgcJ site x.
Proof.
intros Op M Fr Entry Placed Pr Dl At Mark.
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
refine(YgcM tail g x val site Op M Fr(Yoq mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Entry)
(YVt mid g ev val eq_refl Placed)(Ydeh mid g _ _ _ Pr eq_refl eq_refl eq_refl)_ _ Tail Mark).
- exact Dl.
- intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as<- end;apply YaS.
Qed.
End Exclusion.
End QbcS.
Module QbcT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHu QT Qax QbU Qbj Qbw Q8g QbF2 QJ Qk7 Qaa QN QAs QEs QbRO Qxo QbcQ QbcR QbcS QE0 QXY Q8h Qbp Q8w QjI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Definition paid_tail op:=after_warm_tail(YKQ op).
Definition YgcO op:=price_and_warm(YgV op)(paid_tail op).
Lemma YgcP op:(op=241 \/op=242) ->route_to price_site price_leaf Y12(YeC op)=Some(YgcO op) /\
YgcG(paid_tail op)=true/\
(exists rest,paid_tail op=Ydet rest).
Proof. intros[->| ->];split;[reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]|reflexivity|split;[vm_compute;reflexivity|eexists;reflexivity]]. Qed.
Definition YgcQ op:=before_mark price_site(YKQ op).
Lemma YgcR op:(op=241 \/op=242) ->checked_binding_spine price_site outside_price(YKQ op)=true/\
fallthrough_check(YfbS op)YfbT(YgcQ op)=true/\
keeps_operand_on_descent(YgV op)(YfbS op)(YgcQ op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with|-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity]end;auto. Qed.
End QbcT.
Module QbcU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbRQ QT QU Qax Qap QbU QAU Qbj QQ QjI QP7 Qfq QXY QbRP QbF2 QpY ReachKey QbF4 QJ Qk7 Qaa QN QAs QEs QbRO.
Import QbcT Qxo QbcR Qcf Q8h QbF1 Qbe QHu QE0 Qao Qac Qah QQw Qaf Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Theorem YgcS {F} op(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let J:=fun x=>Ylq x ev rec root bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s(YgV op)(ev+n2w 240)%w ->evaluate(YgcQ op,s)=(None,t) ->J t.
Proof.
intros Op M Fr Root Geo J Js Word Run.
assert(Same:forall x y:state 64 F,Yl y=Yl x ->J x ->J y).
{ intros x y E;apply(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
destruct(YgcR op Op)as(_&Checked&Keeps).
refine(YdGU(YgcQ op)s J(YgV op)(ev+n2w 240)%w Same(YfbS op)YfbT _ _ _ Checked Keeps s t(reached_root _ _)Js Word Run).
- intros q Q x y At Px Key E;apply orb_true_iff in Q as[Read|Warm].
+pose proof(Ydq _(YbV 5)q Read x y None(YP _ _(proj1 M)_ _ At)E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+assert(Orig:q=YdGs(YgV op))by(destruct q;try discriminate;apply andb_true_iff in Warm as[_ Eq];now apply bool_decide_spec in Eq).
subst q;exact(YfbQ x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Root Px Key E).
- intros site f args Q Here x body ls rt rv y At Px Key Enter E.
unfold YfbT in Q;repeat rewrite orb_true_iff in Q;destruct Q as[[Pure|Charge]|Cost].
+destruct Enter as(vs&_&Look&_);pose proof(YP _ _(proj1 M)_ _ At)as C;rewrite C in Look.
pose proof(YbV 12 f Pure vs body ls rt Look(set_locals ls(dec_clock x))y _ C E)as Data.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Yoq x y ev rec root bs pl rows n bo arr tx log builder msg fence first Data D B Px).
+apply bool_decide_spec in Charge;eapply YdfJ;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|left;exact Charge|exact Px|exact Enter|exact E].
+apply bool_decide_spec in Cost;eapply YdfJ;[exact(path_mapped _ _ _ _ M At)|exact Fr|exact Root|exact Geo|right;exact Cost|exact Px|exact Enter|exact E].
Qed.
Theorem YgcT {F} op(s x:state 64 F)goal ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ylq s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Ya s(YgV op)(ev+n2w 240)%w ->reached(YKQ op)s goal x ->price_site goal=true ->Ylq x ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op M Fr Root Geo Js Word At Mark.
pose proof(binding_spine_path price_site outside_price closed_price _(proj1(YgcR op Op))s x goal(proj1 M)At Mark)as Path.
destruct(YfJ _ _ _ _ _ Path)as(t&Run&Mem).
pose proof(YgcS op s t ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Root Geo Js Word Run)as Jt.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&End&_).
apply(Yoq t x ev rec root bs pl rows n bo arr tx log builder msg fence first);[symmetry;exact Mem|rewrite Dom,(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity|rewrite End;exact(QQw.reached_byte_order _ _ _ _ At)|exact Jt].
Qed.
Lemma YgcU op:(op=241 \/op=242) ->donly price_site outside_price 8(YeC op)=true/\
rrk_check price_site outside_price(fun _=>true)(fun _=>true)(YgV op)(YKQ op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem YgcV {F} op(e x:state 64 F)goal ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=241 \/op=242) ->mapped e ->YH ev ->let J:=fun u=>Ylq u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J e ->reached(YeC op)e goal x ->price_site goal=true ->J x/\Ya x(YgV op)(ev+n2w 240)%w.
Proof.
intros Op M Fr J Entry At Mk.
destruct(YgTM op Op)as(Cut&_&Sc&_).
destruct(YgcU op Op)as(Scan&Check).
destruct(YgcD price_site outside_price(YgV op)closed_price ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x goal false Cut Scan M Entry(fun B=>False_ind _(Bool.diff_false_true B))At Mk)as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Sc).
split.
- exact(YgcT op z x goal ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fr Fr(or_introl eq_refl)Pz Kz Rs Mk).
- exact(proj2(YgBc price_site outside_price(fun _=>true)(fun _=>true) (YgV op)(YKQ op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdGT;intros;exact I)closed_price(YKQ op)Check
z goal x(proj1 Mz)(reached_root _ _)I Kz Rs Mk)).
Qed.
End QbcU.
Module QbcV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbYG QbYH QTS Qyq Qar QT QU Qkh QYF Qd2 Qan QaJ Qap QaF Qf1 Qaj QaD QgB Qgv QQ Qa6 Qfq Qab Qai Qao QJ Qac Qk7 Qaa QN QG Qaz Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation C:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgcW(start d:S)op:Prop:=exists f0 h ev rec a site f args x p ls rt val z,
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\
Yi(YaA op)=Yi f0/\
reached QG.entry_call start(Yi f0)h/\reached YA d(Yi f0)h/\
Yl h=Yl s/\
YF s ev/\YH ev/\w2n rec+104<=w2n ev/\
Yex ev rec a/\YeF ev rec a/\cellP s ev rec a(memory s a) /\
(f=strlit "warm_address" \/f=strlit "ext_code_of") /\YN site f args/\
reached(YdM(Yi f0))h site x/\C ev rec a x/\
QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\
(f=strlit "warm_address" ->~YFh(set_locals ls(dec_clock x))ev) /\
(f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\
(f=strlit "ext_code_of" ->let en:=set_locals ls(dec_clock x)in
Yet en bs pl rows n bo arr tx log builder msg fence first ->
~exists target,Ya en(strlit "addr")target/\Yd6 en bs tx target) /\~C ev rec a z.
Lemma YgcX input ctxt s0 k sys d op lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Yak bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgTV s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->YgcW start d op.
Proof.
intros D start main Sys Dispatch U P Time Sponge KeyGap After Order Layout(f0&h&ev&rec&a&site&f&args&x&p&ls&rt&val&z&Kind&Fn&Hit&LocalHit&E&Ev&Fr&Gap&Clear&Hand&Cell&Names&Here&At&Live&Enter&Run&Cold&Site&Lost).
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
intros ->en Idx(target&Addr&Mode);apply Lost.
pose proof(Yn _ _ _ _ _ _ Dispatch LocalHit)as Handler.
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
exact(proj1(YgTQ input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode(YgTT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live)Idx Run)).
Qed.
End Loss.
End QbcV.
Module QbcW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qpg QU QEB QbGV Qan Qap QAU Qaj QgB QajW QG6 QQ Qa6 Qab Qai Q2z QJ QaS Qaa QN QbGU QG Qam Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Theorem YgcY input ctxt s0 k sys en z lower orig val ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YiW en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->let J:=fun u=>Ylq u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
YH ev ->J en ->Ya en(strlit "addr")orig ->w2n Yz<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(YiW,en)=(Some(panSem.Return val),z) ->J z/\YdGm z ev val/\Ydeg z bs tx val.
Proof.
intros D start main Sys RealPrice U Saved Time Floor Order J Fr(Live&Ix&Handles)Aen High Fit Call.
pose proof(reached_root main sys)as Active.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mstart(Yn _ _ _ _ _ _ Sys RealPrice))as Ms.
set(P:=fun u:state 64 HostMemory.HostMemory=>YfV u ev rec ev bs pl rows n bo arr tx log builder msg fence first).
assert(PriceEntry:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z/\ordered_message_handles z bs msg/\YaJ(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms:code en=Yh)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=Yh),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(Yfeu input ctxt s0 k sys sys(set_locals l(dec_clock en))y orig v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry])U Saved Time Floor(Yis en(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Arg0(or_introl(conj High Fit))Fr Fr(N.le_refl _) (YnU en(set_locals l(dec_clock en))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)Handles E)as(Py&Hy&By).
split;[exact Py|split;[exact Hy|]].
destruct Py as(_&_&_&_&a&b& (h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_) &_);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,QJ.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(Yfev en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(PriceEntry pc l sh v y Entry E))).
pose proof(YdGg en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Pz.
pose proof(YdGn en z ev rec ev bs pl rows n bo arr tx log builder msg fence first val Ms Fr Fr Live Call Inner)as Placed.
destruct(Ydem input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Active RealPrice)U Saved Time Floor(Yis en en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)Order Aen High Fit Call)as(Iz&Pr).
exact(conj(conj Pz(conj Iz Hz))(conj Placed Pr)).
Qed.
End QbcW.
Module QbcX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcV QbcR QbcQ QbcS QbcW QTS Qar QT QU Qkh QEB Qan QaJ QZ Qap QAU QaF Qaj Qbj QoT QG6 QQ Qa6 Qab Qai Q2z Q8g QbF2 Qao QJ Qah Qk7 Qaa QN QG QAs Qam QEs Qau Qad QHu Qbp Q8w.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma YgcZ input ctxt s0 k sys h s x f0 mark name tail site lower ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(YgcG tail=true/\exists rest,tail=Ydet rest) ->mapped h ->YH ev ->let J:=fun u:state 64 HostMemory.HostMemory=>Ylq u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
J s ->Ya s name(ev+n2w 240)%w ->reached(before_mark mark(Yi f0))h(price_and_warm name tail)s ->reached(price_and_warm name tail)s site x ->price_leaf site=true ->
~YgcJ ev bs pl rows n bo arr tx log builder msg fence first site x.
Proof.
intros D start main Sys Handler U P Time Floor Order Op Mh Fr J Js Orig Price At Mark.
pose proof(path_mapped _ _ _ _ Mh Price)as M.
set(orig:=(ev+n2w 240)%w)in*.
assert(Range:w2n Yz<=w2n orig/\w2n orig+20<=dimword 64).
{ pose proof Fr as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Ya2 _ _ _ _ At)as[(<- &_)|(q&u&Edge&Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Look)as ->;set(en:=set_locals ls(dec_clock s))in*;assert(Aen:Ya en(strlit "addr")orig)by(cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look];reflexivity);assert(Je:J en)by exact(Yoq s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Js).
- destruct(YgcH _ _ _ _(proj1(YgcI 244(or_introl eq_refl))) (M:mapped en)Tail Mark)as(-> & ->).
exact(YgcK ev bs pl rows n bo arr tx log builder msg fence first en(strlit "code")(Comb[One;One])(strlit "addr")YdGb orig M(proj2 Je)Aen(or_introl Range)).
- assert(Real:reached main sys YiW en).
{ destruct(YgQ mark _ _ _ _ _ _(strlit "calculate_delegation_cost") [Var Local name]Handler Price(conj eq_refl eq_refl))as(a&R&Here).
eapply reached_child;[exact R|];destruct a;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
match goal with R:evaluate(YiW,en)=(Some(panSem.Return _),_)|-_=>rename R into Run end.
destruct(YgcY input ctxt s0 k sys en _ lower orig _ ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Real U P Time Floor Order Fr Je Aen(proj1 Range)(proj2 Range)Run)as(Jz&Placed&Pr).
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end.
match type of Run with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>refine(YgcN ev rec bs pl rows n bo arr tx log builder msg fence first tail mid x rv site Op(YQ _ _ _ _ Run M)Fr(Yoq z mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Jz)
(YVt z mid ev rv eq_refl Placed)(Ydeh z mid _ _ _ Pr eq_refl eq_refl eq_refl)_ Tail Mark)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ygca input ctxt s0 k sys s d op lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YA d ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Y8 s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->
~YgcW s bs pl rows n bo arr tx log buf address msg fence first lo start d op.
Proof.
intros D start main builder Sys Dispatch U P Time Floor Order Arena(Ix& (child&r&aa&ak&_&_&_& (E' &_) &Linked) &_)
(f0&h&ev&rec&a&site&f&args&x&p&ls&rt&val&z&Kind&Fn&Hit&LocalHit&E&Ev&Fr&Gap&Clear&Hand&Cell&Names&Here&At&Live&Enter&Run&Cold&Site&Bad&Lost).
unfold YF in E',Ev;rewrite Ev in E';injection E' as<-.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yid opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op& <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Mark:price_leaf site=true).
{ destruct Names as[W| ->].
- rewrite(proj1(Site W));reflexivity.
- unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(price_route opcode Op)h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)
(conj(YJT bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena(proj1 Cell)(ex_intro _ aa(ex_intro _ ak Linked)))Ix)). }
destruct(YgcF opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(YgcZ input ctxt s0 k sys h mid x(Yid opcode)Yhd(YgV opcode) (YdGu opcode)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Dispatch LocalHit)U P Time Floor Order(conj(proj1(proj2(YgcI opcode Op)))(ex_intro _ _(Ydev opcode Op)))Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold Bad))).
Qed.
End QbcX.
Module QbcY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcU QbcT Q1z QbcQ QbcX QbcS QIy QTS Qar Qx7 QY QT Qkh Qfa Qb0 Qan QZ Qap QAU Qbp Qf1 Qaj Qk3 Qyh QQ Qa6 Qfq Qab Qai QbF2 Qao QJ Qac Qah Qaa QN QbGP QG QAs Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygcb(h:S)f0 ev:Prop:=forall site x,reached(before_mark Yb0(Yi f0))h site x ->price_leaf site=true ->
~YgcJ ev bs pl rows n bo arr tx log builder msg fence first site x.
Theorem Ygcc input ctxt s0 k sys h op ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->mapped h ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yet s bs pl rows n bo arr tx log builder msg fence first ->YH ev ->Yaz s ev rec ->Ygcb h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix Fr Live0 site x At Mark.
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(proj1(YgcP op Op))h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)
(conj(YJT bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
Live0 Root)Ix)). }
destruct(YgcV op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(YgcZ input ctxt s0 k sys h mid x f0 Yb0(YgV op) (paid_tail op)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order(proj2(YgcP op Op))Mh Fr Js Orig Price Tail Mark).
Qed.
End Loss.
Lemma Ygcd input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb0(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\Yj z ev 32=Yj x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcE x ev rec St)as Low.
split.
2:{ unfold Yj.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Yfep input ctxt s0 k sys sys en z target v(ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run). }
intros i I;unfold Yj.
assert(Bound:w2n rec<=w2n(rec+n2w i)%w)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(Yfep input ctxt s0 k sys sys en z target v(rec+n2w i)%w top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End QbcY.
Module QbcZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo QbbE QbcP QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QIy Q37 QNO QbXz QbY0 QTS QSP Qyq Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa QN QG QAs Qam QbRO Qau Qa5 Qbu QZ QaU QHs QYH QbcD Qgv Qd2 QCV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygce(h:S)early second ev rec watch:Prop:=Y3Q(creation_cut early second)h(fun x=>Live ev rec watch x/\record_words s x rec).
Definition Ygcf(h:S)second ev rec watch:Prop:=forall site f args,(second=false/\f=strlit "get_account") ->YN site f args ->forall x p ls rt v z,reached(creation_prefix second)h site x ->Live ev rec watch x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->Live ev rec watch z/\record_words x z rec.
Lemma Ygcg(start h pre:S)early second r ev rec watch:code start=Yh ->reached QG.entry_call start(Yi(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->mapped h ->Yl h=Yl s ->evaluate(creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yex ev rec watch ->YeF ev rec watch ->cellP s ev rec watch(memory s watch) ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Ygce h early second ev rec watch ->Ygcf h second ev rec watch ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Pair Extra.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(Ygbm s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h early second Mh _ Pair h r pre(reached_root _ _)InitH Run Flow).
intros site f args Name Here x p ls rt v z Visit(I0&Rx)Enter Body Good.
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgQ YLK _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|Other].
2:{ destruct(Extra site f args Other Here x p ls rt v z Visit I0 Enter Body Good)as(Lz&W).
exact(conj Lz(Yqt s x z rec Rx W)). }
subst f.
{ destruct(YgQ Yjk _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(Yqt s x z rec Rx);exact(Y3Y start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End QbcZ.
Module Qbca.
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
Import QaA QbSB QbSC QHf QY QBg QMj Qsq Qr8 Qn9 QbAa QfQ QaD QkZ Qd6 Qbh QaI QN Qaq Qas QbSD QCV QRi QbW5 QkL QIy Qb6 QbXz QcI Qjp Qty Qar Qap QaU QaF Qan Qae QFy Qb0 Qt2 Qgv QkJ QbK Qau Qmj QRV QakO QaQ QaW Qea QlH Qbq Qa9 Qk3 QbbE Qad Qce QZ Qby QSa Qbbq Qbbs Qbbr Qyq Q1z Q37 QbcZ QHs QbcC QbcH QQ QJ QU Qab Qaa.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs)
(Before:w2n bs+80<=w2n log)(After:w2n log+YJ<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem Ygch x z hp stop:fresh_output x z hp stop ->Live x ->Live z.
Proof.
intros Out((((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga) &W).
destruct(Ygav x z hp stop ev rec Out Fr Gap s watch Level Cell Buf Ga)as(CellZ&Bz&Az&Wz).
assert(St:Ya5 z ev rec)by exact(proj1(proj1 CellZ)).
destruct(Ygb1 x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor Tables Links)as(Tz&Lz&Res&Fields).
split;[|exact(Yqt s x z rec W Wz)].
split;[|exact(conj Bz Az)].
split.
- split;[|exact CellZ].
refine(Yqf s x z bs tx msg fence first Regions _).
intros owns R;exists owns;split;[exact(Res owns R)|auto].
- refine(conj(conj _ Lz)(conj Tz(Yql s x z ev msg Target Fields))).
split.
+intros L Seed.
exact(fresh_rows x z hp stop ev rec bs pl rows n bo arr tx log buf msg fence first Out Fr Gap St Floor
address lo L Before After(Rows L Seed)).
+destruct Layout as(ws&item&L&Work&_&_&_&C&_).
intros w q key K.
exact(Ygb0 x z hp stop bs pl rows n bo arr tx log buf msg fence first Out Floor s start ws item kb
Work C w q key K(Cache w q key K)).
Qed.
Definition Ygci(h:S)second:Prop:=forall k size f args x hp en b ls rt val z,fills_output k size f args=true ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Live x ->Yo x hp ->w2n(Yab hp size)<=w2n Yz ->w2n hp+w2n size<=w2n(Yab hp size) ->memory en=memory x ->globals en=globals x|+(strlit "heap_ptr",ValWord(Yab hp size)) ->memaddrs en=memaddrs x ->be en=be x ->Ya en k hp ->QJ.entry_call en f args b ls rt ->evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) ->fresh_output x z hp(Yab hp size).
Theorem Ygcj h early second:mapped h ->Ygci h second ->Ygce s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch.
Proof.
intros M Steps;apply(Ygbw _ h Live M).
intros k size f args x hp en b ls rt val z Fill Visit I H Max Room Mem Gl D B Key Enter Run.
refine(Ygch x z hp(Yab hp size)_ I).
refine(Steps k size f args x hp en b ls rt val z Fill(QbcD.Ygbl early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yc3 x hp q H Q)as ->;exact Bound.
Qed.
End Prefix.
End Qbca.
Module Qbcb.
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
Import QaA QbSB QbSC QHf QY QBg QMj Qsq Qr8 Qn9 QbAa QfQ QaD QkZ Qd6 Qbh QaI QN Qaq Qas QbSD QCV QRi QbW5 QkL QIy Qb6 QbXz QcI Qjp Qty Qar Qap QaU QaF Qan Qae QFy Qb0 Qt2 Qgv QkJ QbK Qau Qmj QRV QakO QaQ QaW Qea QlH Qbq Qa9 Qk3 QbbE Qad Qce QZ Qby.
Import alist.
Import extra.
Import QSa QbcC QbcH QAS QnV Qmg QhK Qbb QJ QU QQ QbcI Qbca QHs QbcD QbcZ QT Qkc Qcd Qag Qab Qaa Q1z.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Lemma Ygck(h en:S)second site:mapped h ->Scratch h ->reached(creation_prefix second)h site en ->Scratch en.
Proof.
intros M(St&Pad&Bounds)R.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YTe(creation_prefix second)=true/\
keeps_key(strlit "keccak_pad")YTe(creation_prefix second)=true)by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yal _ _ Cs _ h site en(proj1 M)(proj1 Q)R))as A.
pose proof(proj2(Yal _ _ Cp _ h site en(proj1 M)(proj2 Q)R))as B.
unfold Yb5;rewrite A,B;auto.
Qed.
Definition Ygcl(fn:decl 64):Prop:=forall(e z:S)hp stop ret,mapped e ->Scratch e ->Yo e stop ->aligned 3 stop ->w2n YG<=w2n hp ->w2n hp+24<=w2n stop ->w2n stop<=w2n Yz ->Ya e(strlit "out")hp ->evaluate(Yi fn,e)=(Some(panSem.Return ret),z) ->writer_cells e z hp.
Theorem Ygcm(s h:S)bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second:mapped h ->Scratch h ->w2n YG<=w2n bs ->Ygcl guestFn_compute_contract_address ->Ygcl guestFn_compute_create2_contract_address ->Ygci s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second.
Proof.
intros M Layout Floor OneAddr TwoAddr k size f args x hp en b ls rt val z Fill Visit I P Cap Room Mem Gl D B Key Enter Run.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(Ygck h en second _ M Layout Visit)as ScratchE.
destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygbx x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Low:w2n YG<=w2n hp).
{ destruct I as(((_&_& (Ix&_) &_) &_) &_).
destruct(YAV x _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q&old&fresh&warm& (H&_&_&T&F&A&Top&FH&_) &_).
pose proof(Yc3 x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- exact(OneAddr e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Low Room Cap Dest Run).
- exact(TwoAddr e z hp(Yab hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yab;apply aligned_align)Low Room Cap Dest Run).
Qed.
End Qbcb.
Module Qbcc.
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
Import QT Qag ProtectedGlobal QN Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Definition helpers:=List.map strlit["trap_with";"heap_mark";"heap_release";"alloc";"memcpy";"memzero";
"keccak256";"keccak_absorb_block";"keccak_f1600";"rlp_be_len";"rlp_put_be";
"rlp_header_len";"rlp_list_header_len";"rlp_write_header";"rlp_encode_bytes";
"rlp_encode_word";"rlp_encode_list_header"].
Definition allow f:=existsb(fun k=>bool_decide(k=f))helpers.
Fixpoint heap_only(q:prog 64):bool:=match q with|Seq a b|If _ a b=>heap_only a&&heap_only b|While _ b|Dec _ _ _ b=>heap_only b|DecCall _ _ f _ b=>allow f&&heap_only b|panLang.Call None f _|panLang.Call(Some(None,None))f _|panLang.Call(Some(Some(Local,_),None))f _=>allow f|panLang.Call _ _ _=>false|Assign Global dst _=>bool_decide(dst=strlit "heap_ptr")
|Assign Local _ _=>true|_=>elementary_global_frame(strlit "heap_ptr")q
end.
Lemma Ygcn k:k<>strlit "heap_ptr" ->forall q,heap_only q=true ->keeps_key k allow q=true.
Proof.
intros Ne q;induction q;cbn[heap_only keeps_key elementary_global_frame];intro A;try discriminate A;try reflexivity;try solve[auto|apply andb_true_iff in A;apply andb_true_iff;intuition].
- destruct v;[reflexivity|];apply bool_decide_spec in A;subst;apply bool_decide_spec;congruence.
- destruct o as[[[[[|]key]|][b|]]|];try discriminate A;now rewrite A.
Qed.
Definition Ygco(item:funname*(list(varname*shape)*(prog 64*shape))):=negb(allow(fst item)) ||heap_only(fst(snd(snd item))).
Lemma Ygcp:forallb Ygco(functions guestAst)=true/\
heap_only(Yi guestFn_compute_contract_address)=true/\
heap_only(Yi guestFn_compute_create2_contract_address)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygcq {F}(s t:state 64 F)fn hp r:
(fn=guestFn_compute_contract_address \/fn=guestFn_compute_create2_contract_address) ->code s=Yh ->Yo s hp ->Yo t hp ->evaluate(Yi fn,s)=(r,t) ->globals t=globals s.
Proof.
intros Kind C P T Run;apply fmap_ext;intro k.
destruct(decide(k=strlit "heap_ptr"))as[->|Ne];[exact(eq_trans T(eq_sym P))|].
destruct Ygcp as(Closed&A&B).
assert(Ok:forallb(Qag.entry_ok k allow)(functions guestAst)=true).
{ apply forallb_forall;intros item I;pose proof(proj1(forallb_forall _ _)Closed item I)as H.
unfold Ygco in H;unfold Qag.entry_ok;apply orb_true_iff in H;apply orb_true_iff.
destruct H as[H|H];[now left|right;now apply Ygcn]. }
exact(Yar k allow Ok(Yi fn,s)C(Ygcn k Ne(Yi fn)ltac:(destruct Kind as[->| ->];assumption))r t Run).
Qed.
End Qbcc.
Module Qbcd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.
Import QaD5 QaB QT Qb0m Qb0o Qb0r QU Qbc Qmb QZ QdA QaP QaZ QeA QfH Qcd QaO Qaw Qc5 Qm7 Qfu QN QaY QPU Qgy Qae Qam QXr QXq Qay Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Definition Ygcr(frame:heap_assertion)(base:word 64):=forall a,cells frame a ->w2n a+8<=w2n base \/w2n Yz<=w2n a.
Theorem Ygcs {F}(s t:state 64 F)h mark out st pad frontier ret frame:code s=Yh ->Yo s h ->w2n h<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygcr frame h ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(YegF,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit(St&Pad&As&Ap&Left&Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 YegL)in Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last& [= <-] &Lookup&Allocate&Tail& ->).
unfold lookup_code in Lookup;rewrite C,Yew in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdU st z(n2w 32)result C eq_refl Allocate)as(p&H&Bound&Lim& -> &Mem&G)end.
change(Yo s p)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yab h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(YegM b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|apply Yat;[discriminate|exact Out]|apply Yat;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yab h(n2w 32)));lia.
- unfold Yx3,Yin,YnF;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
Lemma Ygct {F}(s t:state 64 F)buf width:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "hl")(n2w width) ->1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(YegP,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n buf \/w2n buf+18<=w2n a ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&z&Args&Look&Body&_& ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s YegH=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width)))in Hl;unfold YegH;cbn[eval extra.OPT_MMAP];rewrite(Ybe _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[YegH;loc "payload"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(loc "payload"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yi guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9)by(apply Yq;lia).
assert(W:w2n(n2w width:word 64)=width)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width)by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(Ybfs st z dst rv C ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Body)as(k&K&_&G&Mem)end.
split;[exact G|intros a L;apply Mem;lia].
Qed.
Theorem Ygcu {F}(s t:state 64 F)buf payload h mark out st pad frontier ret frame:code s=Yh ->Yo s h ->w2n h<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "payload")payload ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygcr frame buf ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(YegO,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Measure&Next& ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(loc "payload")=Some(ValWord payload))in P;rewrite P in Args;injection Args as<-.
rewrite C in Look;pose proof(YbDv YbDw YbDx(strlit "rlp_list_header_len")eq_refl _ _ _ _ Look(set_locals ls(dec_clock s))z _ C Measure)as Data.
assert(Fn:FLOOKUP Yh(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yi guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(L:Ya entry(strlit "payload_len")payload)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEk entry z payload result C L Measure)as(width&Small& ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cb:code b=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure)C).
destruct(YaD YegP _ _ _ _ eq_refl Next)as(u&Store&Tail).
destruct(Ygct b u buf width Cb ltac:(apply Yat;[discriminate|exact Buf])ltac:(apply YaS)Small BufRoom Store)as(G&Keep).
assert(Gu:globals u=globals s)by exact(eq_trans G(f_equal snd Data)).
pose proof(YhL _ _ _ _ Store)as Loc.
apply(Ygcs u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cb).
- unfold Yo;rewrite Gu;exact Hp.
- exact Fit.
- unfold Yb5;rewrite Gu;exact Layout.
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite Loc;apply Yat;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(holds_local frame(memory b) (memory u));[intros a A;apply Keep;specialize(Low a A);lia|].
change(holds frame(memory z));rewrite(f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
Theorem Ygcv {F}(s t:state 64 F)p buf h mark out st pad frontier ret frame:code s=Yh ->Yo s h ->w2n h<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->w2n buf<=w2n p<=w2n buf+30 ->w2n p+9<=dimword 64 ->w2n buf+64<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygcr frame buf ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(YegV,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(YaD YegT _ _ _ _ eq_refl Run)as(v&Call&Rest).
destruct(YaD cursor_advance _ _ _ _ eq_refl Rest)as(u&Advance&Pay).
assert(Emit:evaluate(YZk(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq YegT cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(YbEK s u p(loc "nonce")C P Pr Emit)as(n&Bound&NextP&G&Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay)as(val&last&Sub&Tail& ->).
destruct(Yxh _ _ _ _ Sub)as(payload& ->).
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit)C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end.
apply(Ygcu b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(Yo u h);unfold Yo;rewrite G;exact Hp.
- change(Yb5 u st pad frontier);unfold Yb5;rewrite G;exact Layout.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybi(strlit "buf") (YZk(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply YaS.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybi(strlit "out") (YZk(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Out.
- apply Yat;[discriminate|];unfold Ya;rewrite(Ybi(strlit "mark") (YZk(loc "nonce"))eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(holds_local frame(memory s) (memory u));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.
Theorem Ygcw {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:code s=Yh ->Yo s h ->w2n h<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "p")(buf+n2w 9)%w ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->w2n buf+64<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygcr frame buf ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(YegW,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last&Args&Look&Encode&Next& ->).
set(p:=(buf+n2w 9)%w)in*.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(loc "addr"))as[arg|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9)by(unfold p;apply Yq;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEJ entry z p(n2w 20)result C D Nn ltac:(vm_compute;discriminate)ltac:(lia)Encode)as(k&Bound& -> &G&Writes).
change(1<=k<=21)in Bound.
destruct(YaD cursor_advance _ _ _ _ eq_refl Next)as(u&Advance&Tail).
destruct(YbEe s z u p k P Advance)as(NextP&Gu&Mu).
assert(Glob:globals u=globals s)by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode)C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;lia).
apply(Ygcv u last(p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold Yo;rewrite Glob;exact Hp.
- unfold Yb5;rewrite Glob;exact Layout.
- unfold Ya;rewrite(Ybi(strlit "buf")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Buf].
- unfold Ya;rewrite(Ybi(strlit "out")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Out].
- unfold Ya;rewrite(Ybi(strlit "mark")cursor_advance eq_refl _ _ _ Advance Logic.I);apply Yat;[discriminate|exact Mark].
- rewrite Mu;apply(holds_local frame(memory s) (memory z));[intros a L;apply Writes;specialize(Low a L);lia|exact Own].
Qed.
Theorem Ygcx {F}(s t:state 64 F)hp out st pad frontier ret frame:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygcr frame hp ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(Yi guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL L0)as ->.
destruct(Yl7(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ E0)as(vs&pc&ls&rt&tmp&z&last& [= <-] &Look&Allocate&Next& ->).
unfold lookup_code in Look;rewrite(C:code m=Yh),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(YdU a z(n2w 64)tmp C eq_refl Allocate)as(base&At&Space&Lim& -> &Mem&Glob)end.
change(Yo s base)in At;unfold Yo in At,Hp;rewrite Hp in At;injection At as<-.
specialize(Space Fit);set(h:=Yab hp(n2w 64))in*;change(w2n hp+64<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in*end.
destruct(returned_decl _ _ _ _ _ _ _ Next)as(v&end_&V&Tail& ->).
assert(Buf:Ya b(strlit "buf")hp)by apply YaS.
change(eval b(increment(strlit "buf")(n2w 9))=Some v)in V;rewrite(Ybe _ _ _ _ Buf)in V;injection V as<-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a)in*end.
apply(Ygcw u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yo;change(globals u)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St&Pad&Rest);unfold Yb5;change(globals u)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply Yat;[discriminate|exact Buf].
- apply YaS.
- repeat(apply Yat;[discriminate|]);exact Out.
- unfold u,b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016)in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u)with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qbcd.
Module Qbce.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.
Import QEi QaB Qbcd QT Qb0m QU Qbc QaP QlM Q4g QaZ QeA QfH Qcd Qaw Qc5 QN Qae QcV Qad Q7m.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Definition Ygcy:=match find_binding(strlit "h")(Yi guestFn_compute_create2_contract_address)with Some p=>p|_=>panLang.Skip end.
Definition Ygcz:=match Ygcy with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition Ygd0:=discard "keccak256"[loc "buf";Const(n2w 85);loc "h"].
Lemma Ygd1:Ygcy=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]Ygcz/\
Ygcz=Seq Ygd0(Seq YegK(YbVS(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem Ygd2 {F}(s t:state 64 F)ret st pad h out mark frame:code s=Yh ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "h")h ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->Yx3 frame st pad h ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(Ygcz,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 Ygd1)in Run.
destruct(YaD Ygd0 _ _ _ _ eq_refl Run)as(u&Hash&After).
destruct(YaD YegK _ _ _ _ eq_refl After)as(v&Copy&Done).
unfold YbVS in Done;destruct(YaD(discard "heap_release"[loc "mark"])_ _ _ _ eq_refl Done)as(z&Release&Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)as Cv.
destruct(Ybw5 s u _ _ _ C Hash)as(len&Len).
pose proof(Ybmo s u(loc "buf") (Const(n2w 85)) (loc "h")st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own)as Hashed.
pose proof(YhL _ _ _ _ Hash)as Lu;pose proof(YhL _ _ _ _ Copy)as Lv.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite Lu;exact Out).
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v(loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20))out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Ro Copy)as Writes.
destruct(YbVL v z mark Cv Mv Release)as(_&Mem&G).
apply YbVT in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(YbIJ u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Ygd3 {F}(s t:state 64 F)h mark out st pad frontier ret frame:code s=Yh ->Yo s h ->w2n h<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygcr frame h ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(Ygcy,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Fit(St&Pad&As&Ap&Left&Right)Out Mark Room High Low Sep Own Run.
rewrite(proj1 Ygd1)in Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&result&z&last& [= <-] &Lookup&Allocate&Tail& ->).
unfold lookup_code in Lookup;rewrite C,Yew in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(YdU st z(n2w 32)result C eq_refl Allocate)as(p&H&Bound&Lim& -> &Mem&G)end.
change(Yo s p)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
specialize(Bound Fit);change(w2n h+32<=w2n(Yab h(n2w 32)))in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in Tail end.
apply(Ygd2 b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)| | |apply YaS|apply Yat;[discriminate|exact Out]|apply Yat;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b)with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(Yab h(n2w 32)));lia.
- unfold Yx3,Yin,YnF;repeat split;intros a Cell[L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b)with(memory z);rewrite Mem;exact Own.
Qed.
End Qbce.
Module Qbcf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import panLang.
Import Parameters.
Import lemmas.
Import alignment.
Import QaB Qbcd Qbce QU QZ QaP Q4g QaZ QeA QfH QCF Qcd Qbb Qc5 ProtectedGlobal QN Qae QQd Qad Q7m.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Lemma Ygd4 {F}(s t:state 64 F)args:code s=Yh ->evaluate(discard "memcpy" args,s)=(None,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_ext;intro key.
assert(K:routine_keeps_global key 3(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(Yv5 key 3)(discard "memcpy" args)K s t None C E).
Qed.
Definition Ygd5:=StoreByte(loc "buf")(Const(n2w 255)):prog 64.
Definition Ygd6:=discard "memcpy"[increment(strlit "buf")(n2w 1);loc "addr";Const(n2w 20)].
Definition Ygd7:=discard "memcpy"[increment(strlit "buf")(n2w 21);loc "salt";Const(n2w 32)].
Definition Ygd8:=discard "keccak256"[loc "code";loc "n";increment(strlit "buf")(n2w 53)].
Definition Ygd9:=Seq Ygd5(Seq Ygd6(Seq Ygd7(Seq Ygd8 Ygcy))).
Lemma YgdA {F}(s t:state 64 F)buf h mark out st pad frontier ret frame:code s=Yh ->Yo s h ->w2n h<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "buf")buf ->Ya s(strlit "out")out ->Ya s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+96<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygcr frame buf ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(Ygd9,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t mark.
Proof.
intros C Hp Cap Layout Buf Out Mark Room Size High Low Sep Own Run.
unfold Ygd9 in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ygd5,s))as[[o|]u]eqn:Byte;[injection Run as ->_;exact(False_rect _(Ydqq _ _ _ _ _ Byte))|].
rename Run into R1.
destruct(YaD Ygd6 _ _ _ _ eq_refl R1)as(v&Addr&R2).
destruct(YaD Ygd7 _ _ _ _ eq_refl R2)as(w&Salt&R3).
destruct(YaD Ygd8 _ _ _ _ eq_refl R3)as(x&Hash&Tail).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Byte)C)as Cu.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Addr)Cu)as Cv.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Salt)Cv)as Cw.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cw)as Cx.
destruct(YEV(loc "buf") (Const(n2w 255))s u buf(w2n buf)1 Buf ltac:(lia)Byte)as(Lu&Gu&Wu).
pose proof(eq_trans(YhL _ _ _ _ Addr)Lu)as Lv.
pose proof(eq_trans(YhL _ _ _ _ Salt)Lv)as Lw.
pose proof(eq_trans(YhL _ _ _ _ Hash)Lw)as Lx.
pose proof(eq_trans(Ygd4 _ _ _ Cu Addr)Gu)as Gv.
pose proof(eq_trans(Ygd4 _ _ _ Cv Salt)Gv)as Gw.
pose proof(eq_trans(YfQT _ _ _ _ Cw Hash)Gw)as Gx.
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite Lu;exact Buf).
assert(Bv:Ya v(strlit "buf")buf)by(unfold Ya;rewrite Lv;exact Buf).
assert(Bw:Ya w(strlit "buf")buf)by(unfold Ya;rewrite Lw;exact Buf).
pose proof(w2n_lt h)as Hlim.
assert(P1:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yq;lia).
assert(P2:w2n(buf+n2w 21)%w=w2n buf+21)by(apply Yq;lia).
assert(P3:w2n(buf+n2w 53)%w=w2n buf+53)by(apply Yq;lia).
pose proof(copy_call_range u v _(loc "addr") (Const(n2w 20))_ 20 Cu(Ybe _ _ _(n2w 1)Bu)eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Addr)as Wv.
pose proof(copy_call_range v w _(loc "salt") (Const(n2w 32))_ 32 Cv(Ybe _ _ _(n2w 21)Bv)eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Salt)as Ww.
apply(Ygd3 x t h mark out st pad frontier ret frame);[exact Cx| |exact Cap| | | |exact Room|exact High| |exact Sep| |exact Tail].
- unfold Yo;rewrite Gx;exact Hp.
- unfold Yb5;rewrite Gx;exact Layout.
- unfold Ya;rewrite Lx;exact Out.
- unfold Ya;rewrite Lx;exact Mark.
- intros a A;specialize(Low a A);lia.
- destruct(Ybw5 w x _ _ _ Cw Hash)as(n&Nn).
assert(K:Yb5 w st pad frontier)by(unfold Yb5;rewrite Gw;exact Layout).
destruct K as(St&Pad&As&Ap&Left&Right);pose proof(w2n_lt frontier).
refine(Ybmo w x _ _ _ st pad(buf+n2w 53)%w n Cw St Pad(Ybe _ _ _ _ Bw)Nn As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash frame _ _).
+unfold Yx3,Yin,YnF;repeat split;intros a A[L R];specialize(High a A);specialize(Low a A);lia.
+apply(holds_local frame(memory s) (memory w));[|exact Own].
intros a A;specialize(Low a A);rewrite Ww,Wv,Wu;[reflexivity|lia..].
Qed.
End Qbcf.
Module Qbcg.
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
Import Qbcb Qbcc Qbcd Qan QeA QN Qasp Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Definition Y0Q(hp a:word 64):Prop:=w2n YG<=w2n a/\ (w2n a+8<=w2n hp \/w2n Yz<=w2n a).
Theorem YgdB:Ygcl guestFn_compute_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Floor Room Cap Out Run.
set(frame:=Y6r(Y0Q hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(Ygcx e z stop hp Yc9 Yc8
YG ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y0Q hp a)in A;unfold Y0Q in A;lia)ltac:(intros a A D;change(Y0Q hp a)in A;unfold Y0Q in A;unfold YnF in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygcq e z _ stop _(or_introl eq_refl)C H Ptr Run)|].
change(forall a,Y0Q hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold Y0Q in Keep;change(w2n Yz)with scratchStart in*;intros;apply Keep;lia.
Qed.
End Qbcg.
Module Qbch.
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
Import Qbcb Qbcc Qbcd Qbcf Qbcg QT QU Qbc Qan QdA QaP QeA Qcd Qaw Qfu QN Qasp Qae Qam Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Theorem YgdC {F}(s t:state 64 F)hp out st pad frontier ret frame:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Yb5 s st pad frontier ->Ya s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->Ygcr frame hp ->Yin(cells frame)(YnF(w2n out)20) ->holds frame(memory s) ->evaluate(Yi guestFn_compute_create2_contract_address,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\Yo t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL L0)as ->.
destruct(Yl7(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ E0)as(vs&pc&ls&rt&tmp&z&last& [= <-] &Look&Allocate&Next& ->).
unfold lookup_code in Look;rewrite(C:code m=Yh),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(YdU a z(n2w 96)tmp C eq_refl Allocate)as(base&At&Space&Lim& -> &Mem&Glob)end.
change(Yo s base)in At;unfold Yo in At,Hp;rewrite Hp in At;injection At as<-.
specialize(Space Fit);set(h:=Yab hp(n2w 96))in*;change(w2n hp+96<=w2n h)in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a)in*end.
apply(YgdA b last hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C).
- unfold Yo;change(globals b)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St&Pad&Rest);unfold Yb5;change(globals b)with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply YaS.
- repeat(apply Yat;[discriminate|]);exact Out.
- unfold b,m,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- exact Space.
- exact High.
- exact Low.
- exact Sep.
- change(memory b)with(memory z);rewrite Mem;exact Own.
- exact Next.
Qed.
Theorem YgdD:Ygcl guestFn_compute_create2_contract_address.
Proof.
intros e z hp stop ret(C&_)Layout H _ Floor Room Cap Out Run.
set(frame:=Y6r(Y0Q hp)(memory e)).
assert(Fit:w2n hp+20<=dimword 64)by(pose proof(w2n_lt stop);lia).
destruct(YgdC e z stop hp Yc9 Yc8
YG ret frame C H Cap Layout Out Fit
ltac:(intros a A;exact(proj1 A))ltac:(intros a A;change(Y0Q hp a)in A;unfold Y0Q in A;lia)ltac:(intros a A D;change(Y0Q hp a)in A;unfold Y0Q in A;unfold YnF in D;lia)ltac:(intros a A;reflexivity)Run)as(Keep&Ptr).
split;[exact(Ygcq e z _ stop _(or_intror eq_refl)C H Ptr Run)|].
change(forall a,Y0Q hp a ->memory z a=memory e a)in Keep.
split;intros a;unfold Y0Q in Keep;change(w2n Yz)with scratchStart in*;intros;apply Keep;lia.
Qed.
End Qbch.
Module Qbci.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbe Qbch Qbcg QbcF QbcC QHs Q0m QbcI QbcD QTl Qag QU Qb3D Qjn Qsq Qan Qbp Qcd QYH QaN QQ Qbk Qab QJ Qkc QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Definition YgdE second:=YelW(YUR second).
Definition ca_fn second:=if second:bool then strlit "compute_create2_contract_address" else strlit "compute_contract_address".
Definition YgdF second:=match YgdE second with Seq(panLang.Call _ _ args)_=>args|_=>[]end.
Definition ca_rest second:=match YgdE second with Seq _ rest=>rest|_=>panLang.Skip end.
Lemma YgdG second:YgdE second=Seq(panLang.Call(Some(None,None))(ca_fn second)(YgdF second))(ca_rest second) /\
fills_output(strlit "ca")(n2w 24)(ca_fn second)(YgdF second)=true/\
arithmetic_read_only(arithmetic_reader 5)(before_mark Yjk(ca_rest second))=true.
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.
Theorem YgdH(en u:S)ca second:let stop:=Yab ca(n2w 24)in
mapped en ->Scratch en ->Yo en stop ->w2n YG<=w2n ca ->w2n ca+24<=w2n stop ->w2n stop<=w2n Yz ->Ya en(strlit "ca")ca ->caller_path Yjk(YCd second)u(YgdE second)en ->writer_cells en u ca.
Proof.
intros stop M ScratchEn Hp Floor Room Cap Key Path.
destruct(YgdG second)as(Shape&Fill&Check).
rewrite Shape in Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(mid&Write&Tail).
destruct(Yz0 _ _ _ _ _ Tail)as(last&End&SF).
pose proof(YQ _ _ _ _ Write M)as Mm.
pose proof(Ydq _(YbV 5)_ Check mid last _(proj1 Mm)End)as Same.
assert(Mem:memory u=memory mid)by(exact(eq_trans(eq_sym(f_equal(@memory _ _)SF))(f_equal fst Same))).
assert(Gl:globals u=globals mid)by(exact(eq_trans(eq_sym(f_equal globals SF))(f_equal snd Same))).
unfold writer_cells;rewrite Mem,Gl.
rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock en=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Ent:QJ.entry_call en(ca_fn second)(YgdF second)p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
destruct(Ygbz en _ _ _ _ ca p l sh(proj1 M)Fill Key Ent)as([(Bad&_)|(_& [(_& ->)|(_& ->)])] &Dest).
- vm_compute in Bad;discriminate Bad.
- exact(YgdB(set_locals l(dec_clock en))z ca stop val M ScratchEn Hp(Ylx ca _)Floor Room Cap Dest Body).
- exact(YgdD(set_locals l(dec_clock en))z ca stop val M ScratchEn Hp(Ylx ca _)Floor Room Cap Dest Body).
Qed.
Theorem YgdI(h u prior pre:S)ca second:mapped h ->Scratch h ->caller_path Yjk(YCd second)u(creation_body second)h ->evaluate(creation_cut true second,h)=(None,prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yo prior ca ->w2n YG<=w2n ca ->w2n ca<=w2n Yz ->Yo pre(Yab ca(n2w 24)) /\
(forall q,w2n YG<=w2n q ->w2n q+8<=w2n ca ->memory pre q=memory prior q) /\
(forall q,scratchStart<=w2n q ->memory pre q=memory prior q).
Proof.
intros M ScratchH Path Cut Exec Hp Floor Bound.
destruct(Ygbq h u second M Path)as(x&z&key&To&Ptr&Mem&New&Room&Limit&Tail&_&Visit).
destruct(Yz0 _ _ _ _ _ To)as(a&Ea&Fa).
rewrite Ygbr,Cut in Ea;injection Ea as<-.
destruct(Yz0 _ _ _ _ _ Path)as(b&Eb&Fb).
change(evaluate(creation_prefix second,h)=(None,b))in Eb;rewrite Exec in Eb;injection Eb as<-.
assert(key=ca)by(exact(Yc3 prior ca key Hp ltac:(unfold Yo;rewrite(f_equal globals Fa:globals prior=globals x);exact Ptr))).
subst key.
set(en:=set_var(strlit "ca")(ValWord ca)(set_locals(locals x)z))in*.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
assert(Layout:Scratch en).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YTe(creation_body second)=true/\
keeps_key(strlit "keccak_pad")YTe(creation_body second)=true)by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yal _ _ Cs _ h _ en(proj1 M)(proj1 Q)Visit))as A.
pose proof(proj2(Yal _ _ Cp _ h _ en(proj1 M)(proj2 Q)Visit))as B.
unfold Yb5;rewrite A,B;exact ScratchH. }
assert(Key:Ya en(strlit "ca")ca)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgdH en u ca second Me Layout New Floor(Room Bound)Limit Key Tail)as(G&Low&High).
split.
- unfold Yo;rewrite(f_equal globals Fb:globals pre=globals u),G;exact New.
- rewrite(f_equal memory Fb:memory pre=memory u),(f_equal memory Fa:memory prior=memory x),<-Mem.
split;assumption.
Qed.
End Qbci.
Module Qbcj.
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
Import QbNt Qtv QbS6 QbSA QbS5 QKY QHf QY QU Qe5 Qd2 Qfa Qes Qe7 QaJ QZ QbAa QbK QV7 QaU Qbn Q54 Q5K QbDA QQ QbO Qbk QwS QaE QqQ QJ Qac Qah QeN Qkk Qil Qaa QaR QN QG Qat Qd3 Qgx Qae Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Definition YgdJ {F}(a z:state 64 F)ev rec tail l(hp:word 64):=xinv ev rec tail l z/\
(forall b len,Yev z ev b len ->Yev a ev b len) /\
exists top,Yo z top/\ YgEU a z l(w2n hp)top.
Lemma YgdK {F}(a u out:state 64 F)root stack ev rec tail l(hp:word 64)exn:mapped u ->nested_frames root stack((ev,rec)::tail) ->YgdJ a u ev rec tail l hp ->FLOOKUP(locals u)(strlit "err")=Some exn ->evaluate(Yv0,u)=(None,out) ->YgdJ a out ev rec tail l hp.
Proof.
intros Mu N(Xu&Back&top&Htop&Origin)Er Handler.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YfBL u out root stack ev rec tail l exn Mu N Xu Er Handler)as Xo.
destruct(Yhz u out exn(proj1 Mu)Er Handler)as(err&ls&u' &v& -> &Arg&Body&End).
set(entry':=set_locals ls(dec_clock u))in*.
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
destruct(YnS entry' u' ev rec err v(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mu Emu Evu Curu Fe Gap Arg Body)as(Keys&Keep).
pose proof(YcE u ev rec(proj1 Xu))as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x/\w2n x<w2n ev) \/w2n ev+280<=w2n x \/x=(ev+n2w 136)%w) ->YeF ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
(destruct X as[X|[X|[X|X]]];[rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite !Off in X by lia;lia])|].
intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(MemO:memory out=memory u')by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals u')by exact(f_equal(@globals 64 F)End).
pose proof Xu as(_& ((tab&keys&nodes&ord&cp&size&stride&P136&_&Order&Log&Rb&Lh&_) &_) &_&L).
pose proof Order as(O1&O2&O3&O4&O5).
split;[exact Xo|split].
- intros b len Seg;apply Back;apply(YBY u out ev tab b len P136);[|intros i Ii|exact Seg].
+rewrite MemO;apply Keep;apply Gen;right;right;right;reflexivity.
+rewrite MemO;apply Keep;apply Gen;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- exists top;split.
+unfold Yo;rewrite GO,(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Htop.
+apply(YgEW a u out l _ top top Origin(N.le_refl _)).
destruct Log as(l0&d&n&c&Slot&_&_&Upper&_).
rewrite L in Slot;injection Slot as<-. specialize(Lh l L).
intros i Ii;unfold Yj;rewrite MemO;apply Keep;apply Gen;right;left.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YgdL {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:Ycr a bs tx msg fence first((ev,rec)::tail) ->Yo a hp ->w2n hp<=scratchStart ->
(forall en owns,Yl en=Yl a ->Y7 en bs tx msg fence first owns ->Yuh en ev rec tail ->YGi en ev l hp(YfQx en hp bs tx msg owns tail)) ->mapped start ->reached QG.entry_call start YA a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->Y8 a ->Yj a ev 16=Word height ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->Ydw a ev ->evaluate(YA,a)=(None,out) ->YgdJ a out ev rec tail l hp.
Proof.
intros C H Hi Storage Ms Site Range Fetch M N Lx Bf Ba H16 G64 Gas Al Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>YgdJ a z ev rec tail l hp).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y).
{ intros x y SF(X&Back&top&Htop&O).
split;[apply(Yhq x y root stack ev rec tail l N);[change(Yy(Yl y)=Yy x);rewrite SF;reflexivity|exact(f_equal(@memaddrs 64 F)SF)|exact X]|].
split;[intros b len Seg;apply Back;change(Yev(Yl x)ev b len);rewrite<-SF;exact Seg|].
exists top;change(Yo(Yl y)top/\YgEU a(Yl y)l(w2n hp)top);rewrite SF;auto. }
set(en_d:=YaZ a(n2w op)).
pose proof(YiN _ start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
apply(YfRv en_d z op r P Pcl Range Hop M);[|exact Run|exact Good].
intros en zz o R SF Nt Body Fl.
assert(SFa:Yl en=Yl a)by exact SF.
assert(Mem:memory en=memory a)by exact(f_equal(@memory 64 F)SFa).
assert(G:globals en=globals a)by exact(f_equal(@globals 64 F)SFa).
assert(Dom:memaddrs en=memaddrs a)by exact(f_equal(@memaddrs 64 F)SFa).
assert(Be:be en=be a)by exact(f_equal(@be 64 F)SFa).
assert(Cdn:panSem.code en=panSem.code a)by exact(f_equal(@panSem.code 64 F)SFa).
assert(MG:Yy en=Yy a)by(unfold Yy;rewrite Mem,G;reflexivity).
assert(Men:mapped en)by(split;[rewrite Cdn;exact(proj1 M)|rewrite Dom;exact(proj2 M)]).
pose proof(Yn _ _ _ _ _ _ Dispatch R)as Root.
pose proof(Yhq a en root stack ev rec tail l N MG Dom Lx)as Xen.
pose proof Xen as(Sen&Pen&_).
pose proof Sen as((Ev&_) &_).
assert(Bfen:Yad en ev)by exact(Yem a en ev MG Bf).
assert(Baen:Y8 en)by(unfold Y8,YaK in*;rewrite G;exact Ba).
assert(H16e:Yj en ev 16=Word height)by(unfold Yj in*;rewrite Mem;exact H16).
assert(G64e:Yj en ev 64=Word gas)by(unfold Yj in*;rewrite Mem;exact G64).
assert(Nb:w2n(n2w(op-160):word 64)<=4)by(rewrite w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia).
assert(L0:Y3A en ev rec l en).
{ split;[exact(conj Sen(Yg1N en ev rec tail l Fe Xen))|].
split;[exact Bfen|split;[exact Baen|split;[intros c _;reflexivity|]]].
split;[exact(proj1(YmR a a en ev rec MG(conj(conj(proj1 Lx)Al)(N.le_refl _))))|apply N.le_refl]. }
assert(Hen:Yo en hp)by(unfold Yo;rewrite G;exact H).
pose proof(Yku a en _ _ _ _ _ _ Mem G Dom Be C)as(owns&Ren&Res).
pose proof(YgEj start en root stack ev rec tail l hp bs tx msg fence first owns _ gas height Ms Root Men N Ren Hen Hi Pen Nt Nb Ev H16e G64e Gas)as PP.
pose proof(YfRr en hp bs tx msg fence first owns ev rec tail l Xen Bfen Baen Ren Hen)as Base.
assert(Lf:YaX o)by(destruct o;[exact Fl|contradiction Fl]).
assert(Init:log_guard en ev rec l(w2n hp)(YfQx en hp bs tx msg owns tail)en).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgEV|]. exact(Storage en owns SFa Ren Pen). }
destruct(PP en o zz(reached_root _ _)(conj Base Init)Body Lf)as((Xz&Bfz&Baz& (Fz&Ff) &Kb&Kt&Dz&Bez&stop&Hst&Ast&Sp) & (_&_&_&_&_&top&_&Origin&d&n&c&Htop&_)).
split;[exact Xz|split].
- intros b len Seg;change(Yev(Yl a)ev b len);rewrite<-SFa.
destruct Pen as((tab&keys&nodes&ord&cp&size&stride&P136&_) &_).
destruct(Ff ev rec(or_introl eq_refl)tab P136)as(K136&Kh).
exact(YBY en zz ev tab b len P136 K136 Kh Seg).
- exists top;split;[exact Htop|].
change(YgEU(Yl a)zz l(w2n hp)top);rewrite<-SFa;exact Origin. }
destruct(YaL YI YA a)as(kk&W).
destruct(Yha a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof(Pcl z u eq_refl(Transfer z _ Run eq_refl))as U.
assert(Mu:mapped u)by exact(YQ _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
exact(YgdK a u out root stack ev rec tail l hp exn Mu N U Er Handler).
Qed.
Theorem YgdM {F}(start a out:state 64 F)root stack ev rec tail l op gas height bs tx msg fence first hp:Ycr a bs tx msg fence first((ev,rec)::tail) ->Yo a hp ->w2n hp<=scratchStart ->YjO a bs tx msg fence first ev ->mapped start ->reached QG.entry_call start YA a ->160<=op<=164 ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad a ev ->Y8 a ->Yj a ev 16=Word height ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->Ydw a ev ->evaluate(YA,a)=(None,out) ->YgdJ a out ev rec[]l hp.
Proof.
intros C H Hi Res Ms Site Range Fetch M N X Bf Ba H16 G64 Gas Al Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
destruct X as(S& (A&_) &B&L).
assert(X:xinv ev rec[]l a).
{ split;[exact S|split;[|exact(conj B L)]].
split;[exact A|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]. }
assert(C0:Ycr a bs tx msg fence first[(ev,rec)]).
{ destruct C as(owns&Rt&Keep);exists owns;split;[exact Rt|].
intros p r[I|[]];exact(Keep p r(or_introl I)). }
refine(YgdL start a out rec[]ev rec[]l op gas height bs tx msg fence first hp
C0 H Hi _ Ms Site Range Fetch M(single_frame ev rec Fe Gap)X Bf Ba H16 G64 Gas Al Call).
intros en owns Eq Rt Pen.
refine(YgEu en ev rec[]l bs tx msg fence first hp owns Pen _(YsI a en _ _ _ _ _ _ Eq Res)_ Rt _ Hi).
- change(Yj(Yl en)ev 88=panSem.Word l);rewrite Eq;exact L.
- intros l0 d c _ _ _ _ _ p r b len[].
- change(Yo(Yl en)hp);rewrite Eq;exact H.
Qed.
End Qbcj.
Module Qbck.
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
Import Qbcj QbS5 QHf Qb6 Qd6 QaR Qm3 Qes QY Qae Qaq Qas.
Open Scope N_scope.
Import ListNotations.
 
Lemma YgdN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data len:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ygq t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->w2n hp<=w2n data ->24<=len ->w2n data+len<=w2n stop ->w2n msg+176<=w2n data/\exists owns,Y7 t bs tx msg fence first owns/\owns data len.
Proof.
intros(_&_&_&_&_&_&MF&FH&_&_&_&_&_&G&_)
(Pt&Al&Lim&B&T&Fm&M&H&Bs&Ts&Bl&Tr&Wa& (Ready&Peer) &Nd&_)Low Size End.
split;[lia|].
exists(fun b k=>b=data/\k=len);split;[|auto].
exists stop,old,fresh,warm;do 13(split;[assumption|]).
split.
- split;[|exact Peer]. intros r I;split;[exact(proj1(Ready r I))|].
intros b k c m(-> & ->)Seg;right.
pose proof(YP4 s hp r c m(proj1(proj1 G r I))Seg);lia.
- split;[exact Nd|]. intros b k(-> & ->);lia.
Qed.
Lemma YgdO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm ev rec l:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ygq t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm ->Yb8 s t bs tx msg fence first ->Yj s ev 88=panSem.Word l ->YjO s bs tx msg fence first ev ->YgdJ s t ev rec[]l hp ->Yj s l 16<>panSem.Word(n2w 1) ->YjO t bs tx msg fence first ev.
Proof.
intros Before After Keep L Res((_&_&_&Slot) &_&top&Ptr&O)Big l0 data c L0 D C Small Low.
rewrite Slot in L0;injection L0 as<-.
destruct(O data c D C Small)as[(D0&C0)|(Floor&Span&_& [Size|Tiny])];[| |contradiction].
- destruct(Res l data c L D0 C0 Small Low)as(A&owns&Rt&R).
split;[exact A|exists owns;exact(conj(Keep owns Rt)R)].
- pose proof(proj1 After)as H. unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exact(YgdN s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm data(8*c)Before After Floor ltac:(lia)Span).
Qed.
Import Qn9 Qkk.
Lemma YgdP {F}(s t:state 64 F)ev rec l hp:Yj s ev 88=panSem.Word l ->YgdJ s t ev rec[]l hp ->forall b len,YcJ t ev b len ->YcJ s ev b len \/w2n hp<=w2n b.
Proof.
intros L((_&_&_&Slot) &Back&top&_&O)b len[Del|(l0&c&S&D&C&Small&Low&E)].
- left;left;exact(Back b len Del).
- rewrite Slot in S;injection S as<-.
destruct(O b c D C Small)as[(D0&C0)|(Floor&_)];[|now right].
left;right;exists l,c;auto 8.
Qed.
Lemma YgdQ {F}(s t:state 64 F)ev rec l hp r:Yj s ev 88=panSem.Word l ->YgdJ s t ev rec[]l hp ->
(forall c k,YZ r c k ->w2n c+k<=w2n hp) ->Yaw(YcJ s ev)r ->Yaw(YcJ t ev)r.
Proof.
intros L Range Below Old b len c k P Seg.
destruct(YgdP s t ev rec l hp L Range b len P)as[Prev|Low].
- exact(Old b len c k Prev Seg).
- right;specialize(Below c k Seg);lia.
Qed.
End Qbck.
Module Qbcl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHs Q0m Qbci Qbck QbcD Qjn Qsq Qan Qcd QYH QaN Qmj QRV Qd6 QQ Qbk Qfq QaR QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Import alignment.
Theorem YgdR(h u prior pre:S)ca second bs pl rows n bo arr tx log builder msg fence first:mapped h ->Scratch h ->caller_path Yjk(YCd second)u(creation_body second)h ->evaluate(creation_cut true second,h)=(None,prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yo prior ca ->w2n ca+24<=w2n(Yab ca(n2w 24)) ->w2n YG<=w2n bs ->Yet prior bs pl rows n bo arr tx log builder msg fence first ->Yet pre bs pl rows n bo arr tx log builder msg fence first ->exists owns,Y7 pre bs tx msg fence first owns/\owns ca 24.
Proof.
intros M ScratchH Path Cut Exec Hp Room Floor Ix Now.
destruct(YAV prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L&_).
pose proof(Yc3 prior ca hp Hp(proj1 L))as Eq;subst hp.
pose proof L as(_&Al&Limit&BT&Th&Fm&Msg&Top&FH&_).
destruct(YgdI h u prior pre ca second M ScratchH Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
destruct(evaluate_invariants _ _ _ _ Cut)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Exec)as(D' &_&B' &_).
pose proof Now as(((endp&os&fs&ws&Pend&_&Cap&_&_&_&_&_&Bs&Ts&_) &_) &_).
pose proof(Yc3 pre _ _ New Pend)as Eq;subst endp.
pose proof L as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory pre a=memory prior a).
{ intros a C.
exact(Low a(N.le_trans _ _ _ Floor(YIi prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C))
(Ytc prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a C)). }
pose proof(YqZ prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yab ca(n2w 24))old fresh warm L New(Ylx ca _)ltac:(lia)
(eq_trans Bs(eq_sym Bs0))(eq_trans Ts(eq_sym Ts0))(eq_trans D'(eq_sym D))(eq_trans B'(eq_sym B))Keep)as After.
exact(proj2(YgdN prior pre bs pl rows n bo arr tx log builder msg fence first ca(Yab ca(n2w 24))old fresh warm ca 24 L After(N.le_refl _) (N.le_refl _)Room)).
Qed.
End Qbcl.
Module Qbcm.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qae QwR QdE Qsq QhF Qb5 QaI Qadl Q3d Qby Qas QZ QaF QY Qfh.
Open Scope N_scope.
 
Definition YgdS {F}(s:state 64 F)tab ca:=YbYz(Yaa(memory s)tab 48) (w2n(Yaa(memory s)tab 80))ca.
Lemma YgdT {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b ca:Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yo s ca ->YgdS s(Yaa(memory s)ev 168)ca.
Proof.
intros(Tables& (floor&Rows) &A&B)Hp.
destruct(YEA s bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
pose proof(Yc3 s ca hp Hp H)as Eq;subst hp.
destruct(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
rewrite<-Pa;unfold YgdS,YbYz,Yaa.
unfold Yj in Order,Cap;rewrite Order,Cap;cbn[theWord].
rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt ca);lia);exact End.
Qed.
Lemma YgdU {F}(s t:state 64 F)tab ca hp:YgdS s tab ca ->
(forall i,i=48 \/i=80 ->Yj t tab i=Yj s tab i) ->aligned 3 ca ->Yo t hp ->w2n ca+20<=w2n hp ->Yw7 t tab ca.
Proof.
intros Above Keep Align H Room.
exists hp;split;[exact H|left;right;split;[|auto]].
unfold YgdS,Yaa in*;unfold Yj in Keep.
rewrite(Keep 48(or_introl eq_refl)),(Keep 80(or_intror eq_refl));exact Above.
Qed.
End Qbcm.
Module Qbcn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbe Qbch Qbcg QbcF QbcC QHs Q0m QbcI QbcD QTl Qag QU Qb3D Qjn Qsq Qan Qbp Qcd QYH QaN QQ Qbk Qab QJ Qkc QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Import Qbci Qbcm QdE QwR Qap Qbh Qby QZ QY Qadl Qas.
Import alignment.
Theorem YgdV(h u prior pre:S)ca second bs pl rows n bo arr tx log builder msg fence first ev a b:mapped h ->Scratch h ->caller_path Yjk(YCd second)u(creation_body second)h ->evaluate(creation_cut true second,h)=(None,prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yo prior ca ->w2n ca+24<=w2n(Yab ca(n2w 24)) ->YH ev ->w2n YG<=w2n bs ->Ydc prior bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n bs<=w2n(Yaa(memory prior)msg 152) ->Yo pre(Yab ca(n2w 24)) /\
Yw7 pre(Yaa(memory pre)ev 168)ca.
Proof.
intros M Layout Path Cut Exec Hp Room Fr Floor Link Handle.
pose proof(YgdT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Hp)as Above.
destruct Link as(Tables& (floor&Rows) &A&B).
destruct(YEA prior bs pl rows n bo arr tx log builder msg fence first ev floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
pose proof(Yc3 prior ca hp Hp H)as Eq;subst hp.
destruct(proj1 Ra)as(Base&Width&Wide&Contents).
destruct(Ycw prior ca _ _ _ _ Contents Base Wide _ _(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite<-A,<-Pa in Handle.
destruct(YgdI h u prior pre ca second M Layout Path Cut Exec Hp ltac:(lia)Limit)as(New&Low&High).
assert(Eq:Yaa(memory pre)ev 168=Yaa(memory prior)ev 168).
{ unfold Yaa;rewrite High;[reflexivity|].
destruct Fr as(L&R&_);change(w2n ev+280<=2965299200)in R.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Eq;split;[exact New|].
refine(YgdU prior pre _ ca _ Above _ Al New _).
- intros i J;unfold Yj;rewrite<-Pa;apply Low;rewrite Yq by(pose proof(w2n_lt ca);lia);lia.
- lia.
Qed.
End Qbcn.
Module Qbco.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam.
Import extra.
Import alist.
Import Qmf QQ4 Qth.
Theorem YgdW {F}(s t:state 64 F)ev empty:code s=Yh ->Ya s(strlit "empty")empty ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(YEX,s)=(None,t) ->Yj t ev 216=Word(n2w 0).
Proof.
intros Code Local Ev Empty E.
destruct(YaL YI YEX s)as(k&W).
destruct(YCf s t _ _ k E W)as(vs&p&ls&sh&rv&z&j&Args&L&Body&_& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Local in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Code,Fn in L.
destruct(_&&_)%bool eqn:Valid in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>apply(Ydh3 entry z ev rv)end;try assumption.
unfold Ya;cbn[set_locals locals];vm_compute;reflexivity.
Qed.
End Qbco.
Module Qbcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbS QbbV QbbR QY Q6h QU Qkd Qb3D QbD QaF QaN Qbk QN QaeH Qbco.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Lemma YgdX(en x:S)ev:code en=Yh ->YF en ev ->Ybh en ->caller_path account_mark sender_site x YbF en ->Yj x ev 216=panSem.Word(n2w 0).
Proof.
intros C Ev(w&Empty)Path.
rewrite YgZr in Path.
destruct(Qb3D.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
pose proof(YdJb _ _ _ _ _ Guard)as ->.
destruct(YUS _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&_&P1).
destruct(YUS _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&Emp&P2).
destruct(Qb3D.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
unfold sender_read in P3.
destruct(YUS _ _ _ _ _ _ _ _ P3 eq_refl)as(m&Read&P4).
destruct(YUS _ _ _ _ _ _ _ _ P4 eq_refl)as(v&ReadAddr&Last).
assert(X:x=set_var(strlit "sender_address")v(set_var(strlit "msg")m y)).
{ assert(Mark:account_mark sender_site=true)by reflexivity.
inversion Last;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate. }
subst x.
change(FLOOKUP(globals en)(strlit "evm_empty")=Some empty)in Emp.
rewrite Empty in Emp;injection Emp as<-.
refine(YgdW(set_var(strlit "empty")(ValWord w)(set_var(strlit "call_data")cd en))y ev w C _ Ev Empty Clear).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbcp.
Module Qbcq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qbb5 QU6 QbW5 QHf Qb6 Qb5 QY QaP Qxb QfQ QbO Qap QZ QmH Qby QbV Qa8 QoS Qbb6 QbbB QbbD Qty QbXP QIy Qd5 Qgq Qqy QaF.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YAI(s t:S)ev(top:word 64):Prop:=Ypo s t ev/\record_words s t top/\
(forall l,Yj s ev 88=panSem.Word l ->forall i,i=0 \/i=16 ->Yj t l i=Yj s l i) /\
forall i,List.In i[88;112;168;176] ->Yj t ev i=Yj s ev i.
Lemma YgdY(s t:S)ev top bs tx msg fence first:YAI s t ev top ->YH ev ->Ycu s ev top ->Yb8 s t bs tx msg fence first ->YjO s bs tx msg fence first ev ->YjO t bs tx msg fence first ev.
Proof.
intros(_&_&Keep&Slots) (_&Roof&_) (tab&k&n&o&cap&size&stride&Tab&_&
(A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Pres R.
intros l' a c Slot Ptr Cap Small Low.
rewrite(Slots 88(or_introl eq_refl)),L in Slot;injection Slot as<-.
rewrite(Keep l L)in Ptr,Cap by auto.
destruct(R l a c L Ptr Cap Small Low)as(Fit&owns&Rt&O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.
Lemma YgdZ(s t:S)ev top tail root stack child next bs tx msg fence first:YaM s ev top tail ->YaM t child next((ev,top)::tail) ->nested_frames root stack((ev,top)::tail) ->YyC s tail ->YAI s t ev top ->Yb8 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->YgY1 t bs tx msg fence first ev next ->Yyi t ev msg bs ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros Cs(At&Bt&Ct)N Full(Hi&Keep&_&Slots)Pres Msg Ready Loc Old rec p(e&r&fs& (A&B&Ch) &Edge).
rewrite At in A;injection A as<-;rewrite Bt in B;injection B as<-.
pose proof(YlC t child next _ Ct _ Ch)as Eq;injection Eq as<-.
destruct Edge as[New|Edge];[injection New as<- <-;exact(conj Ready Loc)|].
destruct(YaN _ _ _ N)as(((_&Top&_) &Space&_) &_).
change scratchEnd with 2965299200 in Top.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))as((Links&Out&R) &pm&addr&Slot&Field&Key&Place).
destruct(YgYS root stack ev top tail rec p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(YlG _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yj t p i=Yj s p i).
{ intros i Small;unfold Yj;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+unfold Ybg,Yaa in Links|- *;unfold Yj in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+split;[|exact(YgYT s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)].
*apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
*destruct Pos as[->|Up];[apply Keep;cbn in Off;lia|].
apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
Theorem Ygda(s t:S)ev top tail root stack child next bs tx msg fence first:YaM s ev top tail ->YaM t child next((ev,top)::tail) ->nested_frames root stack((ev,top)::tail) ->YyC s tail ->Ybg s ev msg ->Ycu s ev top ->YjO s bs tx msg fence first ev ->YAI s t ev top ->Yb8 s t bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) ->
(Yf9 s tx ->Yf9 t tx) ->holds(suspended_output ev next)(memory t) ->Yyi t child msg bs ->
(Yj t next 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t next 40) ->YCj bs tx msg fence first s ->YCj bs tx msg fence first t.
Proof.
intros C Ct N Full Links Packet Log Up Pres Msg Mark Out Target Tag(Loc&Marks&Saved&Creation).
pose proof Up as(Hi&Keep&_&Slots).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Obs:Yd1 s t ev top).
{ intros a([(i&Small& ->)|High] &_);[apply Keep;lia|exact(Hi a High)]. }
refine(conj _(conj(Mark Marks)(conj(YgdZ s t ev top tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved)
(YgYo s t ev top tail root stack child next C N Ct Obs(Slots 112 ltac:(cbn;tauto))Tag Creation)))).
- intros p E;pose proof(proj1 Ct)as A;unfold YF in E,A;rewrite A in E;injection E as<-;exact Target.
- refine(conj _(conj Out(YgdY s t ev top bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybg,Yaa in Links|- *;unfold Yj in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Qbcq.
Module Q5T.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QmH Qbcq QY QZ Qap QfQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YoH(s:S) (ev rec:word 64):Prop:=forall l,Yj s ev 88=panSem.Word l ->w2n rec<=w2n l/\w2n l+24<=w2n ev.
Lemma YSs(s t:S)ev rec:YAI s t ev rec ->YoH s ev rec ->YoH t ev rec.
Proof.
intros(_&_&_&Slots)Log l P;rewrite(Slots 88(or_introl eq_refl))in P;exact(Log l P).
Qed.
Lemma YOQ(s:S)ev rec:Ycu s ev rec ->YoH s ev rec.
Proof.
intros(tab&k&n&o&cap&size&stride&_&_& (A&B&C&D&E) &
(p&data&count&mx&L&_&_&Room&_) &Lower&Above&_)l P.
pose proof(Above l P);rewrite L in P;injection P as<-;lia.
Qed.
 
Lemma Ygdb(s t:S)ev rec(sp:word 64):YH ev ->w2n rec+104<=w2n ev ->w2n sp<=w2n rec ->YoH s ev rec ->
(forall a,w2n sp<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory t a=memory s a) ->YAI s t ev rec.
Proof.
intros(_&Roof&_)Gap Below Log Keep.
change(w2n ev+280<=2965299200)in Roof.
assert(Low:forall(p:word 64)i,w2n rec<=w2n p ->w2n p+i<w2n ev ->Yj t p i=Yj s p i).
{ intros p i A B;unfold Yj;apply Keep.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros off I E;apply(f_equal(@w2n 64))in E.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia. }
repeat split.
- intros a H;apply Keep;[lia|intros off I;apply YdFG;[exact H|cbn in I;lia]].
- intros i I;apply Low;lia.
- intros l P i I;destruct(Log l P);apply Low;lia.
- intros i I;unfold Yj;apply Keep.
+rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
+intros off J Eq;apply(f_equal(@w2n 64))in Eq;cbn in I,J.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Q5T.
Module Qbcr.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast GasLimit.
Import Qa57 Qa53 Qa56 Qa55 Qeh FrameIterationWork QbZ QaJ QcW Qba QQ Qat QaE QT Qak Qbk Qsk QU Qac Qbp QaN.
Open Scope N_scope.
Import Qa58 QDf Qgd QN QJ Qhm Qyj Qk7 QqV Qrl Qbp QbM QP6 Qqd QcB QcS.
Import panLang.
Import panProps.
Import extra.
Import Qdr Qay Qap Qa4 Qbf.
Local Opaque evaluate source_work Yh.
Import Ql8 Qaa QbD Qab Qby Qe8 QbG Qbco Qks Qx5 Qah QaY QeD Qaw Qat Qap Qeg QaF.
Definition Ygdc:=match snd YxK with Dec _ _ _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition call_data_exp:=match snd YxK with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Example capture_child_scratch:snd YxK=Dec(strlit "call_data")One call_data_exp(DecCall(strlit "child_mark")One(strlit "scratch_mark")[]Ygdc).
Proof. reflexivity. Qed.
End Qbcr.
Module Qbcs.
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
Import Qcf QjF QY Q6h Qom QU QqV Qjn Qap Qak Qth Qbcr QaO QaN QiO QJ Qac Qah Qa4 QN QaY Qks Ql8 Qay Ql4 Qbco.
Open Scope N_scope.
Lemma Ygdd {F}(s t:state 64 F)ev empty keys:
(forall key,List.In key keys ->framed key YEX=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists u last,reached Ybo s(snd YxK)u/\
evaluate(snd YxK,u)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
YA3 keys s u/\ Yl t=Yl last/\ globals u=globals s/\Yj u ev 216=panSem.Word(n2w 0) /\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros KeyFrame Code Ev Empty Run.
pose proof(reached_root Ybo s)as Root;rewrite begin_generic_shape in Run;change(reached Ybo s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEX(Dec(strlit "msg")One(Ya9(strlit "ev")112)YaoW)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydv _ _ _ _ _(Ymq YEX eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMt x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(QiO.YRn _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ya9(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YU5(snd YxK),u)=(Some(panSem.Return(ValWord(n2w 1))),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YU5,u))as[[r|]mid]eqn:Guard.
{ injection Tail as -> ->;discriminate(Yaoz _ _ _ Guard). }
destruct(Yaoy _ _ Guard)as(-> &_).
exists u,last;split;[exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard))|split;[exact Tail|]].
split.
{ intros key Member. change(FLOOKUP(locals(set_var(strlit "msg")(ValWord msg)y))key=FLOOKUP(locals s)key).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(KeyFrame key Member)as(Fk&Kmsg&Kempty). destruct(decide _)as[Bad|];[congruence|].
rewrite(Ybi key YEX Fk x y None Clear Logic.I).
unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
split;[rewrite End,End2;reflexivity|exact(conj G(conj(YgdW x y ev empty Code Local Ev Empty Clear)Foot))].
Qed.
Theorem Ygde {F}(s t:state 64 F)ev empty keys:prefix_target child_msg_mark keys(snd YxK)=Some child_msg_site ->
(forall key,List.In key keys ->framed key YEX=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybo s child_msg_site v/\
evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last/\YA3 keys s v/\globals v=globals s/\
Yj v ev 216=panSem.Word(n2w 0) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya v(strlit "child_mark")sp) /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(Ygdd s t ev empty keys Keys C E Empty Run)as(u&z&At&Tail&Slots&Outer&G&Zero&Foot).
destruct(YgK _ _ _ _ Cut _ _ _ _ _ At Tail)as(v&last&Path&Here&Args&Bind).
destruct(YfJ _ _ _ _ _ Path)as(w&Prefix&Data).
assert(Cu:code u=Yh)by(rewrite(Ylt _ _ _ _ At);exact C).
pose proof(Yf7 _(@Yd58 F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z' &Back&Exit).
rewrite Tail in Back;injection Back as<-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold Yj;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp Sp.
rewrite capture_child_scratch in Path.
destruct(YUS _ _ _ _ _ _ _ _ Path eq_refl)as(arg&_&Next).
destruct(Yb53 child_msg_mark _ _ _(strlit "child_mark")One(strlit "scratch_mark") []Ygdc eq_refl Next)as(pc&ls&rt&val&mid& (vs&A&L&_) &B&Rest).
injection A as<-.
set(st:=set_var(strlit "call_data")arg u)in*.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))by(unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(YaMd _ _ _ _ _ _ _ _ _ Fn Hs L B)as(_&_& ->).
assert(Test:spine_keeps(strlit "child_mark")child_msg_mark Ygdc=true)by(vm_compute;reflexivity).
unfold Ya;rewrite(YelY _ _ _ _ _ _ Rest Test);apply YfS5.
Qed.
End Qbcs.
Module Qbct.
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
Import QPy Qbcs QuB QkU Qqi QY Qk5 QPc QU QZ Qth QNj QaN QcH Qaw Qrl Qbl Qpa Qj4 QJ Qac Qa4 QN Qks Qbf QeD QnT Qa5.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Definition Ygdf:=strlit "out_start"::strlit "caller"::strlit "to"::YdEy.
Theorem Ygdg {F}(s t:state 64 F)ev empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybo s Qth.child_msg_site v/\
evaluate(Qth.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last/\YA3 Ygdf s v/\globals v=globals s/\
Yj v ev 216=panSem.Word(n2w 0) /\
(forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya v(strlit "child_mark")sp) /\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply Ygde;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem Ygdh {F}(s t:state 64 F)ev rec tail empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Yjo ev rec tail ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybo s launch_tail site/\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168/\Yj site m 160=Yj s ev 176/\
Yj site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mark")sp/\
YA3[strlit "out_start";strlit "out_size"]s site/\
Yj site ev 32=Yj s ev 32/\
Yl t=Yl last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymd s ->YiC site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(Ygdg s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Zero&Mark&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qth.child_msg_site,Ybo in Bind,Here;rewrite Yaow in Bind,Here.
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yh)by(rewrite(Ylt _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YJt(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd5D(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YQy(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yj v ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Frame;intros i In Eq;apply Qa5.Yds in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YWj(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbD _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(Yj endc ev 216=panSem.Word(n2w 0));unfold Yj;rewrite Far by lia;exact Zero|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Mark;now rewrite<-G|].
split.
{ intros key[<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold Ygdf,YdEy;cbn;auto 10. }
split.
{ change(Yj endc ev 32=Yj s ev 32);unfold Yj;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgNU v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold Ygdf;cbn;auto);assumption. }
intro Q;change(YiC endc m);eapply YdF7;[exact Cv|exact(YdF6 s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qbct.
Module Qbcu.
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
Import alignment.
Import SourceSemantics Parameters.
Import QPy Q5T Qbcq QY Qk5 QU Qb0 Qap Qrl Qbl Qpa Qj4 QJ Qac QN Qks Qau Qbct QaN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygdi(quiet:bool) (s t:S)ev rec:Prop:=exists site last m fp sp,reached Ybo s launch_tail site/\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168/\Yj site m 160=Yj s ev 176/\
Yl t=Yl last/\YAI s site ev rec/\
(forall a,w2n a<scratchStart ->memory site a=memory s a) /\
(if quiet then YiC site m else True) /\transfer_arguments s site m/\
Yj site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mark")sp/\
YA3[strlit "out_start";strlit "out_size"]s site/\Yj site ev 32=Yj s ev 32.
Lemma Ygdj(quiet:bool) (s t:S)ev rec:code s=Yh ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YoH s ev rec ->(if quiet then Ymd s else True) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ygdi quiet s t ev rec.
Proof.
intros C(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Fit&_)Fr Gap((Ev&_& (empty&Empty) &_) & (base&cap&top&_&_&T&B&_) &_)Log Quiet Run.
rewrite Sp in T;injection T as<-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:Yjo ev rec[])by(refine(conj Fr(conj Gap _));intros f I;inversion I).
destruct(Ygdh s t ev rec[]empty C Ev Empty Ar Geo Run)as(site&last&m&fp' &sp' &R&Launch&Cm&Valid&Sp' &Fp' &Low&High&G&Addr&Stor&Zero&Mark&Keys&Len&Outer&Older&Qt&Args).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
assert(Q:if quiet then YiC site m else True)by(destruct quiet;[exact(Qt Quiet)|exact Logic.I]).
exists site,last,m,fp,sp.
refine(conj R(conj Launch(conj Cm(conj Valid(conj Sp(conj Fp(conj Low(conj High(conj B(conj G(conj Addr(conj Stor(conj Outer(conj _(conj _(conj Q(conj Args(conj Zero(conj Mark(conj Keys Len)))))))))))))))))))).
- apply(Ygdb s site ev rec sp Fr Gap B Log);intros a H Ne;apply Older;auto.
- intros a H;apply Older;left;lia.
Qed.
Definition message_site:=Ygdi true.
Definition Ygdk:=Ygdj true.
End Qbcu.
Module Qbcv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV Q1z QbcR QbcQ QbcX QbcS QTS QHu Qar QT Qkh Qb0 Qan Qap QAU Qaj Q8w Qk3 QQ Qa6 Qfq Qab Qai QbF2 Qao QJ Qac Qah Qk7 Qaa QN QG QAs QEs Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Quiet.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition Ygdl(h:S)f0 ev:Prop:=forall site x,reached(YdM(Yi f0))h site x ->price_leaf site=true ->
~YgcJ ev bs pl rows n bo arr tx log builder msg fence first site x.
Lemma Ygdm input ctxt s0 k sys h f0 ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->Y8 s ->YH ev ->Yaz s ev rec ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ygdl h f0 ev.
Proof.
intros D start main Sys Hit U P Time Floor Order Kind E Arena Fr Live Root Ix site x At Mark.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yid opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op& <-).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Hit))as Mh.
destruct(YgcA price_site price_leaf Y12 price_leaf_closed _ _(price_route opcode Op)h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Ylq h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoq s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)(f_equal memaddrs E)(f_equal be E)
(conj(YJT bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena
Live Root)Ix)). }
destruct(YgcF opcode h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(YgcZ input ctxt s0 k sys h mid x(Yid opcode)Yhd(YgV opcode) (YdGu opcode)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys
Hit U P Time Floor Order(conj(proj1(proj2(YgcI opcode Op)))(ex_intro _ _(Ydev opcode Op)))Mh Fr Js Orig Price Tail Mark).
Qed.
 
Lemma Ygdn h f0 ev:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->forall u a site args x p ls rt val z,YH ev ->w2n u+104<=w2n ev ->QCV.Yex ev u a ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev u a x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo ev u a z.
Proof.
intros Kind Safe u a site args x p ls rt val z Fr Gap Cl Here At.
destruct(YgQ Yhd _ _ _ _ _ _ _ _(reached_root _ _)At Here)as(q&R&H).
refine(Safe u a q args x p ls rt val z Fr Gap Cl H _).
destruct Kind as[->| ->];exact R.
Qed.
End Quiet.
End Qbcv.
Module Qbcw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbY1 QbbE QbW5 Q1z QbbY QRi Q7T QbcQ Q55 Qbcv QNO QbXz QbY0 QTS QSP QbXu Qyq QbYD Qar QY QT Qkh QYF QEB Qb0 Qap QbU QbK QaD Qbn QpP QdE Qk3 QQ Qfb Qab Qao QJ Qac Qah Qk7 QN QG QAs Qam QEs QbRO Qau Qa5 QIy Q37 Qfq.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygdo start h pre f0 r ev rec kb:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yi f0)h ->Yl h=Yl s ->evaluate(YdM(Yi f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygdl bs pl rows n bo arr tx log buf msg fence first h f0 ev ->
(forall site args x p ls rt v z,Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(YdM(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yhd _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ exact(Yqt s x z rec Rx(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ymj in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(YdM(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygdn s bs pl rows n bo arr tx log buf address msg fence first lo
h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Yid opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgTE opcode h x site args Op Mh Visit Here _).
destruct(wmark(YgV opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgSi opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|exact(Yqt s x z rec Rx(YRr x z ev rec(proj1(proj2 Wa))Gap High))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(YdM(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y13 en z val(fun y=>Live ev rec a y/\record_words s y rec)Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
exact(Yqt s u y rec Ru(YRr u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly(Yqt s x y rec Rx Kp)).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz(Yqt s x z rec Rx Kp)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbcw.
Module Qbcx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QW6 QbHS QbHR QbHN Qpi Qar Qe0 QY QT QU Qkd Qnm Qav Qan QZ QS1 QcA QbK Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS Qa6 QbO QeF Qab Qai QJ QeI Qah Qaa QN QkC QG Qd3 Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem Ygdp input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(if ext then strlit "code" else strlit "a")(YQp ext)(YwP ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->
(Yeh(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yak bs tx ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->Yad h ev ->Yad t ev.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Buf.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgN _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_&_&Done)|(u1&l1&_&S1&M1&B1&_&Keep1&_&R1&F1)];[exact(Done Buf)|apply(Yem l1 t ev(f_equal(@Yy _)F1))].
destruct(YfgQ _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&_&Keep2&A2&_&R2&F2);apply(Yem l2 l1 ev(f_equal(@Yy _)F2)).
destruct(YfgO _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_&_&Done)|(u3&l3&c&S3&M3&B3&_&Keep3&Loc3&R3&F3)];[exact(Done(Keep2(Keep1 Buf)))|apply(Yem l3 l2 ev(f_equal(@Yy _)F3))].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
assert(Buf3:Yad u3 ev)by exact(Keep3(Keep2(Keep1 Buf))).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(proj2(Ysz chg u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
pose proof(proj2(Ysz chg u3 u4 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxE u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(YwP ext)=Some([(strlit "addr",One)],(YA7 ext,YQp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(YwP ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhT(YwP ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yem last l3 ev(f_equal(@Yy _)Ft)).
pose proof(Yjq u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YA7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(BufZ:YiQ z ev rec).
{ assert(BufE:Yad en ev)by exact(Keep5 Buf4).
destruct ext.
- destruct(Yfgj input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(_&Keep&_&_&_&_& (S&_) &_).
exact(conj S(Keep BufE)).
- assert(Key:Yd6 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|apply(YiV en z ev)].
+exact(Ys7 en z _(proj1 M5)Body _(or_intror(or_intror(or_intror eq_refl)))).
+intros i I;unfold Yj;unfold YmO in I.
pose proof(YaN _ _ _ N)as((_&Gap&_) &_).
refine(Y3i input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In) (proj1(proj2(proj1(proj2(proj2 Ben)))))_ Kp Kaddr Spen _ _ U P Body _).
all:try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
+exact BufE. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(proj2(Ysz T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr BufZ Tail Lf)).
Qed.
End Qbcx.
Module Qbcy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt Qbcx QbHS Qlw QbSQ QbSI QT QUU Qan QaJ QbK Qaj Qqv QdE QQ Qa6 QbO Qbk Qfq Qab Qai QJ QaV Qac Qaa QN QGf QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Local Opaque dispatcher.
Theorem Ygdq input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\
YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YA5)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
split.
2:{ exact(YgFB input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call). }
refine(YgFi main sys s t root stack ev rec tail l op bs tx msg fence first Byte At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yfgm input ctxt s0 k _ YCF Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgm input ctxt s0 k _ hash_tail Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgm input ctxt s0 k _ size_tail YBz true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[exact Jy|].
destruct Kind as[->|[->| ->]].
- exact(Ygdp input ctxt s0 k _ YCF Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
- exact(Ygdp input ctxt s0 k _ hash_tail Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
- exact(Ygdp input ctxt s0 k _ size_tail YBz true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Bh).
Qed.
End Qbcy.
Module Qbcz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QkL QbHR QbZx QT QU Qan QZ QaD Qa6 QbO Qai Qce QJ QaV QN QG Qaz Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem Ygdr input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_ext_code_of)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Y8 en ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yi guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ya5 z ev rec/\YeT en z bs tx msg fence first.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaN _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
- destruct(Yfgk input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaO _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YgWK input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After(proj1(proj1(proj1(proj2 B))))R Cache Idx Order Key Hi Fit Run).
Qed.
End Qbcz.
Module Qbd0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QkL QbW4 QbVK QbHS QbMY QbSI Qbcz QbVI QDN QT QUU Qan Qr8 QaJ Qaj QaD Qqv QdE QQ Qa6 QbO Qbk Qfq Qxn Qab Qai QJ QaV Qaa QN QGf QG Qaz Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Local Opaque dispatcher.
Lemma Ygds {F}(s x y:state 64 F)bs tx msg fence first:YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->YeT s x bs tx msg fence first ->YeT s y bs tx msg fence first.
Proof.
intros[Eq|(_&D&B&K&_)]W H;[exact(YuG s x y _ _ _ _ _ Eq H)|].
refine(Yqf s x y _ _ _ _ _ H _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp&_&_&_&P&A&Max&_).
refine(Ytw x y bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold Yo;rewrite K by(apply in_or_app;left;cbn;tauto);exact P|exact A|exact(conj(N.le_refl _)Max)|apply K;apply in_or_app;left;cbn;tauto|apply K;apply in_or_app;left;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem Ygdt input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->YeT s t bs tx msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YA5)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(proj1(proj2(Y8e(fun y=>YeT s y bs tx msg fence first)
(fun x y=>Ygds s x y bs tx msg fence first)main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(Yfgm input ctxt s0 k _ YCF Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgm input ctxt s0 k _ hash_tail Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(Yfgm input ctxt s0 k _ size_tail YBz true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split.
2:{ split;[|exact(proj1 Ly)].
assert(Zero:YeT s s bs tx msg fence first)by(intros owns R0;exists owns;auto).
refine(Yqf s h y _ _ _ _ _(YuG s s h _ _ _ _ _ Eq Zero)_).
destruct Kind as[->|[->| ->]].
- exact(YgNq input ctxt s0 k _ YCF Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)).
- exact(YgNq input ctxt s0 k _ hash_tail Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)).
- refine(YgNq input ctxt s0 k _ size_tail YBz true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty _).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Pre.
destruct(Ygdr input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak'
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After)as(Stz&W).
exact(conj Stz(Yqf h en z _ _ _ _ _ Pre W)). }
destruct Kind as[->|[->| ->]].
- exact(YgM3 input ctxt s0 k _ YCF Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_balance_shape(proj1 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- exact(YgM3 input ctxt s0 k _ hash_tail Yj7 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodehash_shape(proj2 account_tails_checked)YyG Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- refine(YgM3 input ctxt s0 k _ size_tail YBz true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgM0 input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items
D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End Qbd0.
Module Qbd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Qei Qbe QbbF QY Qe5 Qd2 Qb0 Qt2 QaJ QZ Qap QYO Qak QaU QbCO Q51 QtV Qgv Qbn QQ Qbk QeF QdH Qab QaE QJ Qbu Qah QN QadD Qat Qgx.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Definition Y4g {F}(x:state 64 F)ev rec a v:=Y1o x ev rec/\memory x a=v.
Lemma Ygdu {F}(x y:state 64 F)ev rec a v:Yy y=Yy x ->Y4g x ev rec a v ->Y4g y ev rec a v.
Proof.
intros Eq(W&Old);split;[exact(Yep x y ev rec Eq W)|now rewrite(f_equal fst Eq:memory y=memory x)].
Qed.
Theorem Ygdv {F} conditional(s t:state 64 F)ev rec a v r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->Y4g s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->YaX r ->Y4g t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>Y4g x ev rec a v).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Ygdu x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:Yd0(jump_body conditional)s P(jump_body conditional)).
{ refine(YdDZ(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W&Old);pose proof W as((Ev&_) &_).
assert(A:eval x(Yfs(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(YdC x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)by exact(YdDX jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YLG _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
pose proof(YfLf x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy&_).
assert(Fields:forall i,8<=i<=232 ->Yj y ev i=Yj x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|].
rewrite(YfMm x y _ _ _ res A Width E a Out);exact Old.
+intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct L as(W&Keep).
split;[exact(YZo q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(eq_trans(YgYy q x y ev rec 2 res Old Mx Fr Gap W E Good a Cls)Keep).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbV 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(Ygdu x z ev rec a v Eq L).
+exact(Yo1(jump_body conditional)s P T YcH(YgYx(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.
 
Theorem Ygdw {F} conditional(s t:state 64 F)ev rec a:eval s Yaq=Some(ValWord(n2w(YFy conditional))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->a<>(ev+n2w 0)%w ->YeF ev rec a ->Y4g s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=YaZ s(n2w(YFy conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Y4g z ev rec a(memory s a)).
{ intros z r Run Good;destruct(Ye3q conditional)as(Route&Look).
apply(YyT en z _ _ _(fun x=>Y4g x ev rec a(memory s a))r Route Look eq_refl M(fun x y=>Ygdu x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(Ygdv conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);destruct o;exact Flow||contradiction. }
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t(n2w(YFy conditional))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
End Qbd1.
Module Qbd2.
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
Import Qei Qbd1 QbbF QJ9 Qwt QJb Qe0 QT Qgd Qe5 Qd2 Qt2 QaJ Qap Qaj QaU QtV Qbn QQ Qbk QeF Qab QaE QCS QJ Qbu Qah Qil QN Q9N QG Qat Quh Qgx.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Ygdx {F} stmt(s t:state 64 F)ev rec fuel r a v:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->Y4g s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaX r ->Y4g t ev rec a v.
Proof.
intros Check M Fr Gap Watch(Live&Old)Run Flow.
split;[exact(YZo stmt s t ev rec fuel r Check M Fr(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Run Flow)|].
exact(eq_trans(YgYy stmt s t ev rec fuel r Check M Fr Gap Live Run Flow a Watch)Old).
Qed.
Lemma Ygdy input ctxt s0 k ev rec a v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->scratchStart<=w2n a ->Yd0 QG.entry_call start(fun x=>Y4g x ev rec a v)(Yi guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>Y4g x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Same:forall x y,Yy y=Yy x ->P x ->P y)by(intros x y E;exact(Ygdu x y ev rec a v E)).
assert(Ord:forall p,Yeh(effect_function YcH 2)p=true ->Yd0 QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(Ygdx p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Old).
split;[exact(proj1(Y6q x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|].
- rewrite K by exact Sa;exact Old. }
apply YbMf;[exact Same| |].
- apply(YgYx _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbMc.
+apply Ord;vm_compute;reflexivity.
+refine(YfMV input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(Ygdx YdDf u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good||contradiction)).
Qed.
 
Theorem Ygdz input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(exists cost,YfU op dispatcher=Some(cost,Some(Ykj f))) ->FLOOKUP Yh f=Some([],(body,One)) ->Yd0 QG.entry_call start(fun x=>Y4g x ev rec a(memory s a))body ->reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YeF ev rec a ->Y4g s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=YaZ s op).
pose proof(YiN _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Y4g z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YFM _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxg _ _ Fn)as Lookup.
destruct(YkY _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMf en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyT en z _ _ _(fun x=>Y4g x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Ygdu x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow||contradiction. }
destruct(YaL YI YA s)as(kk&W).
destruct(Yha s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
End Qbd2.
Module Qbd3.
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
Import Qei Qbd2 Qbd1 QbbF Qe0 QY QT Qd2 QaJ QZ Qap QbK Qgv Qbn QQ QbCe Qnu QNC Qbk QeF QdH QbC4 Qi2 QiC Qao QJ Qbu QN QG Qau.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition saved_slot(ev rec a:word 64):=w2n rec<=w2n a/\ w2n a+8<=w2n rec+104/\
exists i,i<=96/\ a=(rec+n2w i)%w.
Lemma YJR {F}(x:state 64 F)ev rec a v:saved_slot ev rec a ->Y4g x ev rec a v ->cellP x ev rec a v.
Proof.
intros(L&H&_)(W&Old);split;[exact W|split;[|exact Old]].
destruct(proj1(proj2 W))as(b&c&top&B&C&_&_&Side).
intros b' c' B' C';rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;lia.
Qed.
Lemma Yge0 {F} stmt(s:state 64 F)ev rec a v:mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->forall site f args,YcH f=true ->YN site f args ->YcF stmt s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Fr Gap Slot site f args Check Here x p ls rt o z Visit(Words&_&Old)Enter Run Good.
apply(YJR z ev rec a v Slot).
exact(YgYx stmt s ev rec a v M Fr Gap(or_introl(proj2(proj2 Slot)))site f args Check Here
x p ls rt o z Visit(conj Words Old)Enter Run Good).
Qed.
Lemma Yge1 {F}stmt(s t:state 64 F)ev rec fuel r a v:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaX r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Slot(W&_&Old)Run Flow.
apply(YJR t ev rec a v Slot).
exact(Ygdx stmt s t ev rec fuel r a v Check M Fr Gap(or_introl(proj2(proj2 Slot))) (conj W Old)Run Flow).
Qed.
Lemma Yge2 {F}(e y:state 64 F)ev rec a v o:mapped e ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad e ev ->Y8 e ->cellP e ev rec a v ->evaluate(Yi guestFn_op_mload,e)=(o,y) ->YaX o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(YfNg e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(Yge0 root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&Ba&Old)Bx Ax En Ru Fl.
destruct(YfNh x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfN4 x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
assert(N64:a<>(ev+n2w 64)%w)by(intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_&Hi&_);lia).
assert(N184:a<>(ev+n2w 184)%w)by(intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1(proj2 Fr))as H;change(w2n ev+280<=2965299200)in H;change(dimword 64)with 18446744073709551616;lia);destruct Cls as(_&Hi&_);lia).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+intros b0 c0 B0 C0;rewrite(YfNi x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfNi x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(Yge1 YfN7 x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.
Theorem Yge3 {F}(s t:state 64 F)ev rec a:eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->YeF ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad s ev ->Y8 s ->cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct YfNt as(Route&Fn).
apply(YfNl s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(Yge2(set_locals FEMPTY(dec_clock(YaZ s(n2w 81))))y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.
Lemma Yge4 {F}(start e y:state 64 F)(rev:bool)ev rec a v o:panSem.code start=Yh ->reached QG.entry_call start(output_body rev)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
(forall i,List.In i YQM ->YlI(w2n ev+i)8 a) ->Yad e ev ->Y8 e ->cellP e ev rec a v ->evaluate(output_body rev,e)=(o,y) ->YaX o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(YfPJ start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Yge0 _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Ypu u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(YfPE x z ev rec a v Fr Gap Out K Px).
Qed.
Theorem Yge5 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w(YK7 rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_slot ev rec a ->YeF ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i YQM ->YlI(w2n ev+i)8 a) ->Yad s ev ->Y8 s ->cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPK input ctxt s0 k s t ev rec(n2w(YK7 rev))(YfKm rev)(output_body rev)a D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(Yge4 start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
End Qbd3.
Module Qbd4.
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
Import Qjh QwN Qei Qjt QbY8 QbYA QbY9 QLP Qbd3 QbSI QGC Qar Qe0 QT QU Qkd Qnm Qe5 Qd2 QUU Qan QaJ QZ QcA Qaj QnW QgB QaU Qgv Qbn Qqv QdE QdV QQ QbS Qa6 QbO Qbk QeF Qfq Qab Qai QaE QJ QaV QeI Qgl Qac Qah Qil Qaa QN QkC QGf QG Qat Qaz Qgx Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem Yge6(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b x val0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->Yeh(effect_function YcH 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
(ext=true ->Yak bs tx) ->reached QG.entry_call start fb h ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->saved_slot ev rec x ->YL1 ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YgT3 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&_) &_)|(u1&l1&_&S1&M1&B1& (K1&_) &_&_&R1&F1)].
{ exact(YgT7 h t ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l1 t ev rec x val0(f_equal(@Yy _)F1)).
pose proof(YgT7 h u1 ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(YgT5 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&_) &_&A2&_&R2&F2).
apply(cellP_data l2 l1 ev rec x val0(f_equal(@Yy _)F2)).
pose proof(YgT7 u1 u2 ev rec x val0 Fr Unt G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(YgT4 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&_) &_)|(u3&l3&c&S3&M3&B3& (K3&_) &_&Loc3&R3&F3)].
{ exact(YgT7 u2 l2 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l3 l2 ev rec x val0(f_equal(@Yy _)F3)).
pose proof(YgT7 u2 u3 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Yge1 chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(Yge1 chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
destruct(YfgA u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(YgGC u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(YNO u4 u5 ev rec x val0 Fr Gap Rx G4(proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n Yz)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(Yfgg u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YE bs)M4(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yy _)Ft)).
pose proof(Yjq u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfgd input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(Yi9 u5 en _ _ eq_refl Cache5)(YdO u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:cellP z ev rec x val0).
{ apply(YNO en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(YgT6 input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(Qaa.Yn _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(Yi9 u5 en _ _ eq_refl Cache5)(YdO u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(Yge1 T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
- destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yy _)Ft)).
pose proof(Yjq u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yd6 en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yz)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:cellP z ev rec x val0).
{ apply(YNO en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(Y3i input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)(Ycm u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(Yge1 T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
Qed.
Theorem Yge7 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->saved_slot ev rec addr ->YeF ev rec addr ->YL1 ev addr ->w2n rec<=w2n addr ->cellP s ev rec addr(memory s addr) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YA5)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=YaZ s(n2w op)).
pose proof(YiN _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yi(Yt7 op))h ->Yl h=Yl s ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(Yn _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yy _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct YyG as(Cc&Ka&Kc).
exact(Yge6 false input ctxt s0 k _ Yj7 YCF h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct YyG as(Cc&Ka&Kc).
exact(Yge6 false input ctxt s0 k _ Yj7 Qjt.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(Yge6 true input ctxt s0 k _ YBz size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main sys en z op _ _ ret(YFW op Byte)(YFV op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yy _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main sys en z op _ _ exn(YFW op Byte)(YFV op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yy _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaL YI YA s)as(kk&W).
destruct(Yha s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qbd4.
Module Q8O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbaT Qbcy QkL Qbd0 QLP Qoc QbaC Qb6 Qbd4 Qbb5 Qbd3 QbbA Qyq Qar Qb5 QY QT Qd2 Qb0 Qan Qcx QaJ QZ Qap QaF Qwo QaD QoT Qgv Qqv Qbk Qai QJ QiI Qaa QN QG QkJ Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Y2e(s t:S)bs tx msg fence first:YeT s t bs tx msg fence first ->Yb8 s t bs tx msg fence first.
Proof.
intros Keep owns R;destruct(Keep owns R)as(more&T&Add).
exact(YdY t bs tx msg fence first more owns Add T).
Qed.
 
Lemma YVI(s t:S)ev msg:Ybg s ev msg ->Ybg t ev msg ->
(forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->forall i,i=152 \/i=160 ->Yj t msg i=Yj s msg i.
Proof.
intros(A&B)(C&D)Keep i E.
rewrite !Ybp;destruct E as[->| ->];
[rewrite<-C,<-A;rewrite<- !Ybp;exact(Keep 168(or_introl eq_refl))|rewrite<-D,<-B;rewrite<- !Ybp;exact(Keep 176(or_intror eq_refl))].
Qed.
Lemma Yge8(s:S)ev rec i:YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->
(i=168 \/i=176) ->let a:=(ev+n2w i)%w in
YlY ev rec a/\YeF ev rec a/\YL1 ev a/\
w2n rec<=w2n a/\cellP s ev rec a(memory s a).
Proof.
intros(_&Roof&_)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia.
Qed.
Theorem Yge9 input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)
(ws&item&items&_&_&_&_&_&_&Rows)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ygdq input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt&_&Obs) &_) &_&et&rt&atab&ktab&_&_&_&Stt&_&_&Links).
pose proof(proj1(proj1 Xt))as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt))Obs _ _ _ Saved).
- apply Y2e.
exact(Ygdt input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items
D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
- intros i I;destruct I as[<-|I].
+exact(proj1(proj2(YgWi input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call))).
+refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j Choice;destruct(Yge8 s ev rec j Fr Gap Live Choice)as(Cls&Hand&Unt&Rx&Cell).
exact(YgXA input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Kind Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- intros i Choice;destruct(YAe ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(Yge7 input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a
D Kind Root Site U P Time Floor Order N Lo J Ix L Slot Hand Unt ltac:(lia) (YJR s ev rec a _ Slot(conj Live eq_refl))Fetch Call).
Qed.
End Q8O.
Module Qbd5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL QbcV QbbE Qoc QbYH QbcX QbY7 QTS Qyq QbVo Qdb Qar QY QT Qb0 Qan QaJ FrameIterationWork Qap QaF Qf1 Qaj Qwo QaD QoT Qbn QQ QbO Qbk Qab Qai QJ Qac Qk7 Qaa QN QG Qaz Qau Qa5.
Import Q37 Qk3 Qbcw Qbcv Q1z QbbD Q8O Qea Qty QbV Qqy QfQ Qae Qbcq QIy QbXy QbXw QmH Qes Qs5 QZ Qao Qb6 QbW5 QHf QaP Qxb Qh5 Qi1 Qa8 Qb5 Qce.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Y8H(s pre:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yo s hp ->w2n hp<=scratchStart ->YC3 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Ypo s pre ev ->record_words s pre rec ->Yj pre ev 112=Yj s ev 112 ->YAI s pre ev rec.
Proof.
intros Nest X Hp Hi Ok High Keep Slot.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Packet:forall a,Yed s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(Y6j s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls&_&Cell).
destruct(YEw s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_&Hand&_).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }
pose proof(proj1(proj1(proj2 X)))as(tab&k&n' &ord&cap&size&stride&Tab&_&_&
(p&data&count&mx&L&_&Low&Room&_) &_).
pose proof Fr as(Floor&Roof&_).
change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
refine(conj High(conj Keep(conj _ _))).
- intros q P i I;rewrite L in P;injection P as<-;apply Packet.
+right;exists p;split;[exact L|exists i;split;[cbn;lia|reflexivity]].
+rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|I]].
+apply Packet;[left;exists tab;split;[exact Tab|now left]|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+exact Slot.
+destruct(Yge8 s ev rec i Fr Gap(proj1 X)ltac:(cbn in I;lia))as(K&Hand&Unt&Lev&Cell).
assert(Ne:forall j,j=32 \/j=40 ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j Off Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
exact(proj2(proj2(proj2(proj1 Ok rec _ Fr Gap(conj K(conj Unt(conj Lev(conj(Ne 32(or_introl eq_refl))(Ne 40(or_intror eq_refl))))))Hand Cell)))).
Qed.
Lemma YgeA(s x t:S)ev rec:YAI s x ev rec ->YAI x t ev rec ->YAI s t ev rec.
Proof.
intros(H&R&L&S0)(H' &R' &L' &S1).
refine(conj(fun a A=>eq_trans(H' a A)(H a A))(conj(Yqt s x t rec R R')
(conj _(fun i I=>eq_trans(S1 i I)(S0 i I))))).
intros p P i I.
exact(eq_trans(L' p(eq_trans(S0 88(or_introl eq_refl))P)i I) (L p P i I)).
Qed.
 
Definition YgeB(pre t:S)bs tx msg fence first:Prop:=exists ev rec tail child next,YaM pre ev rec tail/\YaM t child next((ev,rec)::tail) /\
YAI pre t ev rec/\Yb8 pre t bs tx msg fence first/\
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj pre msg i) /\
Yf9 t tx/\holds(suspended_output ev next)(memory t) /\
Yyi t child msg bs/\
(Yj t next 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t next 40).
Lemma YgeC(s pre t:S)ev rec tail root stack bs tx msg fence first:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YyC s tail ->Ybg s ev msg ->Ycu s ev rec ->YjO s bs tx msg fence first ev ->Ya5 pre ev rec ->YAI s pre ev rec ->YeT s pre bs tx msg fence first ->
(forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i) ->YCj bs tx msg fence first s ->YgeB pre t bs tx msg fence first ->YCj bs tx msg fence first t.
Proof.
intros C N Full Links Packet Log(A&B&_)Up Pres Msg Old(p&r&fs&child&next& (A' &B' &Ch) &Ct&Up' &Pres' &Msg' &Marks&Out&Target&Tag).
unfold YF in A;rewrite A in A';injection A' as<-;rewrite B in B';injection B' as<-.
assert(Sp:spill_chain pre ev rec((ev,rec)::tail)).
{ refine(YpA s pre ev rec _ _(proj2(proj2 C)) (proj1(YpS _ _ _ _ _ N))_).
intros a([(i&Small& ->)|Hi] &_).
- apply(proj1(proj2 Up));lia.
- exact(proj1 Up a Hi). }
pose proof(YlC _ ev rec _ Sp _ Ch)as Eq;injection Eq as<-.
exact(Ygda s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Links Packet Log(YgeA s pre t ev rec Up Up')
(YeO s pre t _ _ _ _ _(Y2e _ _ _ _ _ _ _ Pres)Pres')
(fun i I=>eq_trans(Msg' i I)(Msg i I)) (fun _=>Marks)Out Target Tag Old).
Qed.
End Qbd5.
Module Qbd6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QY Qap QZ Qby Qcx QaP QIe QaN QN QT.
Open Scope N_scope.
Definition YgeD {F}(s:state 64 F)ev:Prop:=exists off size,Ya s(strlit "out_start")off/\Ya s(strlit "out_size")size/\
(size=n2w 0 \/w2n off+w2n size<=w2n(Yaa(memory s)ev 32)).
Lemma YgeE {F}(s site ready entry:state 64 F)ev cr sp:YH ev ->w2n sp<=w2n ev ->Yj site ev 216=panSem.Word(n2w 0) ->Ya site(strlit "child_mark")sp ->YA3[strlit "out_start";strlit "out_size"]s site ->Yj site ev 32=Yj s ev 32 ->YA3[strlit "child_mark";strlit "out_start";strlit "out_size"]site ready ->
(forall m,Ya ready(strlit "child_mark")m ->Yj entry cr 48=panSem.Word m) ->
(forall m,Ya ready(strlit "out_start")m ->Yj entry cr 72=panSem.Word m) ->
(forall m,Ya ready(strlit "out_size")m ->Yj entry cr 80=panSem.Word m) ->
(forall a,w2n ev<=w2n a ->memory entry a=memory site a) ->YgeD s ev ->holds(suspended_output ev cr)(memory entry).
Proof.
intros(_&Roof&_)Le Zero Mark Keys Len Slots Child Off Size High(a&b&A&B&Bound).
change(w2n ev+280<=2965299200)in Roof.
assert(At:Yj entry cr 48=panSem.Word sp).
{ apply Child;unfold Ya;rewrite Slots by(cbn;auto);exact Mark. }
assert(O:Yj entry cr 72=panSem.Word a).
{ apply Off;unfold Ya;rewrite Slots,Keys by(cbn;auto);exact A. }
assert(Z:Yj entry cr 80=panSem.Word b).
{ apply Size;unfold Ya;rewrite Slots,Keys by(cbn;auto);exact B. }
assert(H:forall i,i<=216 ->Yj entry ev i=Yj site ev i).
{ intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(eq_trans(H 216 ltac:(lia))Zero)|].
rewrite(Ybp entry cr 48)in At;injection At as Eq.
rewrite(Ybp entry cr 72)in O;injection O as EqO.
rewrite(Ybp entry cr 80)in Z;injection Z as EqZ.
pose proof(eq_trans(H 32 ltac:(lia))Len)as Same.
rewrite !Ybp in Same;injection Same as EqL.
rewrite Eq,EqO,EqZ,EqL;auto.
Qed.
End Qbd6.
Module Qbd7.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qdr QkY QyC QY Qgw QT QU QwH Qap Qak QaZ QaN QQ MessageFields Qrl QxW Qaf QAn QJ Qac Qah Qmv QN QaY Ql8 Qay QcJ.
Open Scope N_scope.
Lemma YgeF {F} root(start s t:state 64 F)m ret:code s=Yh ->Ya s(strlit "cm")m ->reached root start launch_tail s ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists entry pushed value,reached root start(Yi guestFn_start_child)entry/\
evaluate(Yi guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\
Yl t=Yl pushed/\Yl entry=Yl s/\Ya entry(strlit "cm")m/\Ya entry(strlit "kind")(n2w 1) /\
YiZ entry YfI/\YA3[strlit "child_mark";strlit "out_start";strlit "out_size"]s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(Yqx _ _ _ _ _ _ E)as(vs&p&ls&rt&rv&z&A&L&Body&Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
assert(Tick:clock s<>0).
{ destruct(Ydv _ _ _ _ _(Ymq(discard "start_child" launch_args)eq_refl)E)as(mid&Call&_).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(Yb6H s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yh(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdFA,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key[<-|[<-|[<-|[]]]];symmetry;assumption.
Qed.
Local Opaque evaluate.
Theorem YgeG {F} root(start s t:state 64 F)msg ret:reached root start(Yi guestFn_start_child)s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->YiZ s YfI ->evaluate(Yi guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start YfK u/\evaluate(YfK,u)=(Some(panSem.Return ret),last) /\
Yy u=Yy s/\Yy t=Yy last/\
Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\YiZ u(strlit "csnap"::YfI) /\YA3[strlit "child_mark";strlit "out_start";strlit "out_size"]s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Body& ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(Mu:Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(Ygi,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[Ygi Yi guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(Ydv Ygi _ u last ret(fun a b x Bad=>Yiq Ygi eq_refl a b _ Bad)Body)as(z&First&Guard);rewrite P in First;injection First as<-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YcQu g q _ _ _ eq_refl Guard)as Pass end.
destruct(YMm _ _ _ _ _ _ _ Guard)as(_&Tail).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
split.
2:{ intros key[<-|[<-|[<-|[]]]];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
intros key[<-|In].
+exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Scalars key In)as(w&Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfI List.map List.In]in In;intuition discriminate|exact Val].
Qed.
Theorem YgeH {F} root(start s t:state 64 F)m ret:code start=Yh ->Ya s(strlit "cm")m ->reached root start Qrl.launch_tail s ->evaluate(Qrl.launch_tail,s)=(Some(panSem.Return ret),t) ->exists en opened frame ready endcall rv,reached root start(Yi guestFn_frame_open)en/\Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 1) /\Yy en=Yy s/\
evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\
reached root start YmI ready/\Yl ready=Yl opened/\YiZ ready(strlit "csnap"::YfI) /\
evaluate(YmI,ready)=(Some(panSem.Return rv),endcall) /\Yy t=Yy endcall/\YA3[strlit "child_mark";strlit "out_start";strlit "out_size"]s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(YP _ _ C0 _ _ Site)as C;destruct(YgeF root start s t m ret C Cm0 Site Exec)as(st&pushed&rv&Reach&Child&End&EntryFrame&Mc&Kind&Keys&Slots).
destruct(YgeG root start st pushed m rv Reach Mc Kind Keys Child)as(caller&endcall&At&Run&Data&Exit&Cm&K&Scalars&Kept).
assert(Cc:code caller=Yh)by(exact(YP _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y3G)YmI,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y3G)YmI)caller)in At.
destruct(Yqx _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y3G p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y3G extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,Yadf in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yy caller=Yy s);exact(eq_trans Data(f_equal(@Yy _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans(f_equal(@Yy _)End)Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.
Local Opaque evaluate Yh.
 
Theorem resume_output_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdBc R fs_ok)(s t:state 64 F)rec ret:R YmI s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,R(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YI1 rec a ->memory entry a=memory s a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YmI in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold Yawv in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YI0,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YI0 ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YI0 List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfI List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YI0)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate]
|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YI0 u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem YgeI {F} root(start s t:state 64 F)rec ret:reached root start YmI s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\
(forall m,Ya s(strlit "child_mark")m ->Yj entry rec 48=panSem.Word m) /\
(forall m,Ya s(strlit "out_start")m ->Yj entry rec 72=panSem.Word m) /\
(forall m,Ya s(strlit "out_size")m ->Yj entry rec 80=panSem.Word m) /\
(forall k,k=0 \/k=8 \/k=16 ->Yj entry rec k=Yj s rec k) /\(forall a,~YI1 rec a ->memory entry a=memory s a) /\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof. exact(resume_output_marks_R(reached root start)(YdBd root start fs_ok)s t rec ret). Qed.
End Qbd7.
Module QQF.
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
Import QiZ Qag QoD QY QZ QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Example opening_registered:forallb(fun k=>forallb(entry_ok k Yd3Y)(functions guestAst) &&keeps_key k Yd3Y(Yi guestFn_frame_open))Yyc=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgeJ {F}(en opened entry s:state 64 F)frame:code en=Yh ->globals en=globals s|+ (strlit "scratch_ptr",ValWord frame) ->globals entry=globals opened ->forall v,evaluate(Yi guestFn_frame_open,en)=(Some(panSem.Return v),opened) ->forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key.
Proof.
intros M E G v Body key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C B].
rewrite G,(Yar key _ C(Yi guestFn_frame_open,en)M B _ _ Body);cbn[snd];rewrite E.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QQF.
Module Qbd8.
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
Import Qbcu QPy Q5T Qbcq Qbd5 QY QT Qa2 Qb0 Qcx QcZ QZ QbD Qap QaF QV7 QtM QBt QQ QiZ Qgp Qo1 Qab Qj4 QJ Qac Qah QEb QiW Qkl QN Qks QQ1 Qau QbV QbO Qi1 Qh5 Qa8 Qbd6 Qbd7 QaP QIe QQF QoD QbW0 QPB Qx9 Qc7 Qag Qbo Qbg Qae Qxv QjW QjA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Y6M(s t:S)ev rec tail root stack:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YAI s t ev rec ->spill_chain t ev rec((ev,rec)::tail).
Proof.
intros(_&_&C)N(Hi&Keep&_).
refine(YpA s t ev rec _ _ C(proj1(YpS _ _ _ _ _ N))_).
intros a([(i&Small& ->)|Above] &_).
- apply Keep;lia.
- exact(Hi a Above).
Qed.
Definition YgeK(quiet:bool) (entry:S) (child cr msg:word 64):Prop:=if quiet then YiC entry msg
else Yg0W entry msg/\Yd8(w2n cr)(globals entry) /\
YgX entry child(cr+n2w 103)%w.
Definition YgeL(quiet:bool) (s t:S)ev rec tail root stack:Prop:=exists entry final child cr msg out,reached Ybo s(Yi guestFn_frame_start)entry/\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final/\
YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
w2n child+280<=w2n msg/\w2n msg+176<=w2n rec/\
Yj entry child 112=panSem.Word msg/\YgeK quiet entry child cr msg/\
transfer_arguments s entry msg/\
Yj entry msg 152=Yj s ev 168/\Yj entry msg 160=Yj s ev 176/\
memory entry cr=panSem.Word ev/\Yj entry cr 8=panSem.Word rec/\
Yj entry cr 16=panSem.Word(n2w 1) /\
YaM entry child cr((ev,rec)::tail) /\
nested_frames root(cr::stack)((child,cr)::(ev,rec)::tail) /\
YAI s entry ev rec/\
(YgeD s ev ->holds(suspended_output ev cr)(memory entry)) /\
(forall key,List.In key Yyc ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a).
Theorem YgeM(quiet:bool) (s t:S)ev rec tail root stack:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YoH s ev rec ->Ygdi quiet s t ev rec ->
(if quiet then True else YgNd s) ->YgeL quiet s t ev rec tail root stack.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(YgeH Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(unfold Ybh;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yqo en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YgeI Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y3g en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[exact(f_equal(@Yy _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(YgeJ en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:YgeK quiet entry child cr msg).
{ destruct quiet.
- exact(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men)HighCell Qt).
- split.
+apply NNPP;intro Miss.
refine(YgNf s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(Offs:forall j,j=0 \/j=8 \/j=16 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Marks j J);unfold Yj;now rewrite(f_equal memory AF:memory ready=memory opened). }
assert(Par:memory entry cr=panSem.Word ev).
{ pose proof(Offs 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z;exact(eq_trans Z Parent). }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- rewrite(Fields 152 ltac:(lia)),(Fields 160 ltac:(lia)),(Offs 8 ltac:(auto)),(Offs 16 ltac:(auto)).
assert(Guard:YAI s entry ev rec).
{ refine(YgeA s site entry ev rec Up _).
apply(Ygdb site entry ev rec rec Fr0 Gap0(N.le_refl _) (YSs _ _ _ _ Up Between)).
intros a H _;apply HighCell;lia. }
refine(conj Addr(conj Stor(conj Par(conj OldRec(conj Tag _))))).
split.
+refine(conj Ev'(conj Cur' _)).
refine(spill_child _ _ _ ev rec(n2w 1)_ _ _ _(Y6M s entry ev rec tail root stack Chain Nest Guard)).
*discriminate.
*refine(conj Par(conj _(conj _(Ybp entry cr 40)))).
-- rewrite Offs by auto;exact OldRec.
-- rewrite Offs by auto;exact Tag.
+split;[apply allocated_child;assumption||lia|].
split;[exact Guard|].
split.
*refine(YgeE s site ready entry ev cr sp Fr0 ltac:(lia)Zero Mark Keys Len Slots Saved OffArg Sz _).
intros a H;apply HighCell;lia.
*exact(conj Registered OlderEntry).
Qed.
Definition YgeN:=YgeL true.
Theorem YgeO(s t:S)ev rec tail root stack:YaM s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YoH s ev rec ->message_site s t ev rec ->YgeN s t ev rec tail root stack.
Proof.
intros C N M A F G S0 L Site.
exact(YgeM true s t ev rec tail root stack C N M A F G S0 L Site Logic.I).
Qed.
End Qbd8.
Module Qbd9.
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
Import Qbd8 QPy Q5T Qbd6 QbVw Qbcq Qbd5 QY QT Qd5 Qqy Qh5 QZ Qap QbV QaF Qaj QaP QbG QbER QQ Qab Qj4 QJ Qac Qaa QN QG QbFF QlO Qi1 Qks QIe Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Lemma YgeP input ctxt s0 k(s t:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yi guestFn_frame_start)s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj s child 112=panSem.Word msg ->YiC s msg ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return out),t) ->YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
(forall a,YMU child cr a ->memory t a=memory s a) /\
(forall i,i=72 \/i=80 ->Yj t cr i=Yj s cr i) /\
Yj t child 112=Yj s child 112.
Proof.
intros D R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall a,YMU child cr a ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
refine(Y0D s t child cr a out M Em Ev Cur Fr Gap _(YfZC input ctxt s0 k D s child cr msg R Ev Cur Fr Lo Gap Ptr Q a(or_intror A))Run).
split;[|exact(proj2 A)];intros i I.
apply YSY;[exact(Y72 child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(Yfbo s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(Y0D s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+intros en z r Rp Frame Body Flow.
refine(YgNO input ctxt s0 k en child msg _ r z D(Yn _ _ _ _ _ _ R Rp)_ Fr _ _ _ _ Body Flow).
*change(YF(Yl en)child);now rewrite Frame.
*rewrite Yq by lia;lia.
*left;left;left;rewrite Yq by lia;lia.
*change(Yj(Yl en)child 112=panSem.Word msg);now rewrite Frame.
*change(YiC(Yl en)msg);now rewrite Frame.
- refine(proj2(Y0D s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+intros en z r Rp Frame Body Flow.
refine(YgNO input ctxt s0 k en child msg _ r z D(Yn _ _ _ _ _ _ R Rp)_ Fr _ _ _ _ Body Flow).
*change(YF(Yl en)child);now rewrite Frame.
*rewrite Yq by lia;lia.
*right;exists 112;auto.
*change(Yj(Yl en)child 112=panSem.Word msg);now rewrite Frame.
*change(YiC(Yl en)msg);now rewrite Frame. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Definition YgeQ(s t:S)ev rec tail:Prop:=exists child cr msg,YaM t child cr((ev,rec)::tail) /\
Yj t cr 16=panSem.Word(n2w 1) /\
YAI s t ev rec/\
Yj t child 112=panSem.Word msg/\
transfer_arguments s t msg/\
w2n child+280<=w2n msg/\w2n msg+176<=w2n rec/\
(YgeD s ev ->holds(suspended_output ev cr)(memory t)).
Theorem YgeR input ctxt s0 k(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybo s ->YH ev ->w2n rec+104<=w2n ev ->YoH s ev rec ->YgeN s t ev rec tail root stack ->YgeQ s t ev rec tail.
Proof.
intros D R Fr0 Sep Log(entry&final&child&cr&msg&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&Args&_&_&_&_&Tag&Chain&Nest&Up&Output&_).
destruct(YgeP input ctxt s0 k entry final child cr msg out D(Yn _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E&C&Keep&Extra&Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YMU child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yq in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(YpA entry t child cr _ _(proj2(proj2 Chain)) (proj1(YpS _ _ _ _ _ Nest))Same).
- split.
+refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+split.
*refine(YgeA s entry t ev rec Up _).
apply(Ygdb entry t ev rec rec Fr0 Sep(N.le_refl _) (YSs _ _ _ _ Up Log)).
intros a H _;apply High;lia.
*split;[unfold Yj;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i&I& ->)|(i&I& ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yj;rewrite !High by(rewrite Yq by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End Qbd9.
Module QbdA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbbI QPy QY Qap QZ Qm5 Qad.
Open Scope N_scope.
 
Lemma YgeS {F}(en t:state 64 F)ev pm addr(child cm rec:word 64)bs:YH ev ->w2n rec+104<=w2n ev ->Yj en pm 32=panSem.Word addr ->YcL bs addr ->YgZ9 en ev pm ->transfer_arguments en t cm ->w2n child+280<=w2n cm ->w2n cm+176<=w2n rec ->exists to,Yj t cm 32=panSem.Word to/\YcL bs to/\
w2n child+280<=w2n(cm+n2w 32)%w.
Proof.
intros(Floor&Roof&_)Gap Cell Key(sender&recipient&From&To&Place)Args Above Size.
change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Floor.
exists recipient;split;[exact(proj2(Args sender recipient From To))|split].
- destruct Place as[->|Field].
+right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with 2952790016;change scratchStart with 2952790016 in Floor.
change(dimword 64)with 18446744073709551616;lia.
+rewrite Cell in Field;injection Field as<-;exact Key.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbdA.
Module QFa.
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
Import QmH Qbd9 Qbd8 QbbD Qbd6 QbW5 QbbI QbdA QIy Qb6 Qbcq Qbd5 Qty QY Qxy QZ Qap QbV QQ Qab Qah QoD Qm3 QN QkI Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ym7(pre t:S)bs tx msg fence first:Prop:=Yb8 pre t bs tx msg fence first/\
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj pre msg i) /\
Yf9 t tx.
 
Lemma YgeT(pre en t:S)ev rec tail pm bs tx msg fence first:Yy pre=Yy en ->YaM pre ev rec tail ->YH ev ->w2n rec+104<=w2n ev ->Yyi en ev msg bs ->Yj en ev 112=panSem.Word pm ->YgZ9 en ev pm ->YgeQ en t ev rec tail ->YgeD en ev ->Ym7 pre t bs tx msg fence first ->YgeB pre t bs tx msg fence first.
Proof.
intros Data Chain Fr Gap(p&addr&Ptr&Field&Key&_)Pm Quiet(child&cr&cm&Now&Tag&Up&Slot&Args&Low&High&Out)Fits(Pres&Msg&Marks).
rewrite Pm in Ptr;injection Ptr as<-.
destruct(YgeS en t ev pm addr child cm rec bs Fr Gap Field Key Quiet Args Low High)as(to&Dest&Safe&Place).
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YAI,Ypo,record_words,Yj.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,to;exact(conj Slot(conj Dest(conj Safe(or_intror Place)))).
- rewrite Tag;discriminate.
Qed.
 
Lemma YgeU(pre en t:S)ev rec tail root stack bs tx msg fence first hp:mapped en ->Yy pre=Yy en ->memaddrs t=memaddrs pre ->be t=be pre ->Yo pre hp ->w2n tx+72<=w2n hp ->w2n msg+176<=w2n hp ->w2n hp<=scratchStart ->Yf9 pre tx ->YgeN en t ev rec tail root stack ->
~Ym7 pre t bs tx msg fence first ->YnR t.
Proof.
intros M E Dom Byte Hp Tx Msg Hi Marks(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)Bad.
destruct(YdFT entry final child cm out(path_mapped _ _ _ _ M At)Ev Ptr Q Run)as[Done|Data];[exact(YdFQ final t End Done)|].
exfalso;apply Bad.
pose proof(eq_trans End Data)as Back.
assert(K:forall k,List.In k Yyc ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;rewrite(f_equal snd Back:globals t=globals entry),(f_equal snd E:globals pre=globals en);exact(Keys k I). }
assert(H:forall a,w2n a+8<=scratchStart ->memory t a=memory pre a).
{ intros a A;rewrite(f_equal fst Back:memory t=memory entry),(f_equal fst E:memory pre=memory en);apply Low;lia. }
split;[intros owns Rt;exact(Yi0 pre t _ _ _ _ _ _ Rt Dom Byte K H)|split].
- intros i I;apply H;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals pre)(strlit "heap_ptr"))by(apply K;now left).
exact(YgYt pre t tx hp(eq_trans Key Hp)Tx Hi Key Dom Byte H Marks).
Qed.
End QFa.
Module QbdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbNi QbW1 QbNh Qx7 QY QT QU QZ Qap QaF Qm5 QaN QQ Qbk QN QdC Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbW2 QbbP Qxo QPD Q7E Qao Qab Q8h QJ Qbu Qf1 Q6h.
Import extra.
Import QHs QbbQ QhO QbU QbRO Qbj Qax Qah Qak Qbl QbbR.
Lemma YgeV site(x:S)q h:caller_path account_mark site x q h ->forall p,preceding q=Some p ->exists y,caller_path account_mark site x p y.
Proof.
intros Path;induction Path;intros p EQ.
{ destruct site;cbn[preceding]in EQ;rewrite H in EQ;discriminate EQ. }
all:cbn[preceding]in EQ;rewrite H in EQ.
all:destruct(account_mark _)eqn:E in EQ;[injection EQ as<-;eexists;econstructor;eassumption|now apply IHPath].
Qed.
Lemma YgeW(h x:S)ev bs site args p ls rt:mapped h ->YF x ev ->reached(creation_prefix false)h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->Yj x ev 112=Yj h ev 112 ->exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\YcL bs addr.
Proof.
intros M Ev At Here(vs&Av&Look&_) (pm&addr&Ptr&Safe&Old&Now&Key)Cell.
destruct YgZh as(Sp&Prev&Mark&Args).
assert(Site:account_mark site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgZg YXn _ Sp h x site(proj1 M)At Site)as Path.
destruct(YgeV _ _ _ _ Path _ Prev)as(y&To).
destruct(YUS _ _ _ _ _ _ _ _ To eq_refl)as(v&Read&Rest).
assert(X:x=set_var(strlit "msg")v y)by(inversion Rest;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate).
assert(Msg:Ya x(strlit "msg")pm).
{ rewrite X in Ev,Cell|-*.
change(YF y ev)in Ev;change(Yj y ev 112=Yj h ev 112)in Cell.
unfold Ygp,Ya9 in Read;cbn[eval]in Read;rewrite(YdC y _ _ _ Ev)in Read.
cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _)in Read;destruct(is_wf_shape _ _)in Read;try discriminate Read.
rewrite Ptr in Cell;unfold Yj in Cell;rewrite Cell in Read;injection Read as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite(YgZd _ _ _ _ _ Path)in Args.
assert(A:args=[YTF]).
{ destruct site;try discriminate Site;cbn[binding_args]in Args;rewrite Site in Args;try discriminate Args.
destruct Here as(_& <-);now injection Args. }
subst args.
assert(Actual:vs=[ValWord addr]).
{ cbn[extra.OPT_MMAP]in Av;unfold YTF in Av;cbn[eval]in Av;rewrite(Ybe _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yj in Now;rewrite Now in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QbdB.
Module QbdC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo QbbE QbcP QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QIy Q37 QNO QbXz QbY0 QTS QSP Qyq Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa QN QG QAs Qam QbRO Qau Qa5 Qbu QZ QaU QHs QYH QbcD Qgv Qd2 QCV Qby QbbV QbXy Q0E Qhy QmH QOZ Qad Qcx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgeX ev rec(x z:S):YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YIF x z ev ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w z/\record_words x z rec.
Proof.
intros Fr Gap Before After(G&D&B&W) ((Wa& ((Rows&Cache) &aa&ak&Linked) &Tx&Saved) &Bf&Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->Yj z ev i=Yj x ev i).
{ intros i Bound N1 N2 N3;unfold Yj;apply W;intros j J Eq.
apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
assert(High:Ypo x z ev).
{ intros a A;apply W;intros i I;apply YdFG;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->Yj z ev i=Yj x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ intros i I;unfold Yj;apply W;intros j J Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(w2n_lt ev);pose proof(w2n_lt rec);destruct Fr as(_&Top&_).
change(w2n ev+280<=2965299200)in Top;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);lia. }
split.
2:{ split.
- unfold Yad,Yaa in Bf|-*;unfold Yj in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold Y8,YaK;rewrite G;exact Ga. }
split.
- refine(proj1(YgSc s x bs tx msg fence first ev rec(ev+n2w 112)%w Fr Gap _ x z G D B _(conj Wa(YBX x x eq_refl)))).
+intros i I Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn[YjD List.In]in I;lia.
+intros a Away;apply W;intros i I;apply Away;cbn[YjD List.In]in*;tauto.
- split.
+split.
*split.
-- intros L Seed;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
*exists aa,ak;exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)D B Low Handles).
+split;[exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)D B Low)|].
exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End QbdC.
Module QbdD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qae QwR QdE Qsq QhF Qb5 QaI Qadl Q3d Qby Qas QZ QaF QY Qfh.
Open Scope N_scope.
Import Qcp Qad QbbV Qap Qhy Qa5 Qa3.
Import HostMemory.
Import Parameters.
Import finite_map.
Lemma YgeY {F}(s:state 64 F)hp ev a b:YeV s hp ev a b ->let tab:=Yaa(memory s)ev 168 in
tab=Yx a/\Yaa(memory s)tab 48=array_order(table_arrays_at a) /\
Yaa(memory s)tab 80=n2w(YcX(table_arrays_at a)).
Proof.
intros(Pa&_&_&_&Ra&_)tab.
destruct(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold tab;rewrite<-Pa;unfold Yaa;unfold Yj in Order,Cap;rewrite Order,Cap;repeat split;reflexivity.
Qed.
Lemma YgeZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b hp stop key:Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ydc t bs pl rows n bo arr tx log builder msg fence first ev a b ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->Yw7 s(Yaa(memory s)ev 168)key ->Yw7 t(Yaa(memory t)ev 168)key.
Proof.
intros(_& (p&R) &_)(_& (q&T) &_)H N Grow(x&X&K).
pose proof(Yc3 s hp x H X)as ->.
destruct(YgeY s p ev a b R)as(A&B&C).
destruct(YgeY t q ev a b T)as(D&E&Fld).
exists stop;split;[exact N|].
rewrite B,C,A in K;rewrite E,Fld,D.
destruct K as[[Low|(Hi&Al&Room)]|Outer];[left;now left|left;right;repeat split;auto;lia|now right].
Qed.
Lemma Ygea(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev a b:YH ev ->YIF s t ev ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ydc t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Fr(G&D&B&W)Link.
refine(YyR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link ltac:(intros;now rewrite G)D B _ _).
- intros addr Low;apply W;intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia].
- intros i J;unfold Yj;apply W;intros j Small Eq.
apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia.
Qed.
End QbdD.
