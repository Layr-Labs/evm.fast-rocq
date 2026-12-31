From Candidate Require Import ProofBatch0000 ProofBatch0058 ProofBatch0056 ProofBatch0121 ProofBatch0014 ProofBatch0007 ProofBatch0018 ProofBatch0001 ProofBatch0089 ProofBatch0090 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0035 ProofBatch0013 ProofBatch0057 ProofBatch0070 ProofBatch0067 ProofBatch0022 ProofBatch0063 ProofBatch0045 ProofBatch0046 ProofBatch0002 ProofBatch0092 ProofBatch0081 ProofBatch0003 ProofBatch0009 ProofBatch0073 ProofBatch0021 ProofBatch0006 ProofBatch0054 ProofBatch0004 ProofBatch0023 ProofBatch0043 ProofBatch0040 ProofBatch0047 ProofBatch0010 ProofBatch0011 ProofBatch0055 ProofBatch0085 ProofBatch0062 ProofBatch0086 ProofBatch0098 ProofBatch0096 ProofBatch0084 ProofBatch0036 ProofBatch0012 ProofBatch0103 ProofBatch0122 ProofBatch0100 ProofBatch0108 ProofBatch0077 ProofBatch0064 ProofBatch0082 ProofBatch0053 ProofBatch0091 ProofBatch0069 ProofBatch0065 ProofBatch0044 ProofBatch0116 ProofBatch0119 ProofBatch0117 ProofBatch0118 ProofBatch0120 ProofBatch0066 ProofBatch0034 ProofBatch0095 ProofBatch0059 ProofBatch0080 ProofBatch0028 ProofBatch0051 ProofBatch0083 ProofBatch0078 ProofBatch0099 ProofBatch0088 ProofBatch0072 ProofBatch0032 ProofBatch0038 ProofBatch0075 ProofBatch0026 ProofBatch0097 ProofBatch0107 ProofBatch0110 ProofBatch0037 ProofBatch0076 ProofBatch0101 ProofBatch0087 ProofBatch0008 ProofBatch0074 ProofBatch0019 ProofBatch0005 ProofBatch0041 ProofBatch0052 ProofBatch0029 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0049 ProofBatch0030 ProofBatch0061 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0071 ProofBatch0093 ProofBatch0102 ProofBatch0060 ProofBatch0111 ProofBatch0114 ProofBatch0094 ProofBatch0106.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Relations ZArith List Arith.Wf_nat.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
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
Import Parameters.
Import QT QDS Qoo QcLX QaF Qao Qbp Qah Q2F QNl Qqf QsJ QQ Qac Qai QcLY Qaq QJ QbD QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiBb input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi3B(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(has_room o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At(Ix&Fits)Enter Body Fl.
split;[exact(Yi3E input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi46 en z ev Fe Fits(Yi45 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body)).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi48 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body Fits).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi38 en z ex C Body).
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
Import Qb1 QT Qp0 QkW Q3j QLX QbZ QaF Qao Qcd QAE Qqe QQ QbO QjG Qai QcLY Qaq QJ QbD Qab Qaj QcNx QlC QY QN QG QBB QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiBc input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YgC op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydz(Yh f0))e(YoC op)z ->Ysf(YoC op)z P) ->Ydx Yic f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcQ(Ydz(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
refine(YiBb input ctxt s0 k lower a u e e ev rec YgO _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6G input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ YgO _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcNy.
Module QcNz.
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
Import QN9 QaD QZ QT QU QCV Qcq Qao QaU Qkt Qtp QsJ QQ Qbd Qac Qbn QcLY Qaq QJ Qab Qbv QB8 Qbl QN Qau Qc2 QiN Qae Qak QcI Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem warm_address_above {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yq r) ->YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybs.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s ev 168(Y8(memory s)ev 168)Ev D(Ybs s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeWS en fin hp r addr(n2w 1)rv(Yid s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiBd {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yp9 o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_above(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4D(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma YiBe {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiV x ev ->YiV z ev.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl Fits.
apply(Yi46 x z ev Fe Fits).
exact(YiBd root start o ev rec site args M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl).
Qed.
End QcNz.
Module QcO0.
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
Import QZ QT Qaa Qao QaU QNl Qqf QcLY QJ QbD QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition YiBf root(e o:S)ev rec site f args:=forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall addr,w2n ev<=w2n addr ->memory z addr=memory x addr.
Lemma YiBg root(e o:S)ev rec site f args:YH ev ->YiBf root e o ev rec site f args ->YcQ root e(has_room o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
exact(conj Iz(Yi46 x z ev Fe Fits High)).
Qed.
Lemma YiBh root(e o:S)ev rec site f args:YH ev ->YiBf root e o ev rec site f args ->YcQ root e(Yi3C o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At(Ix&Slot)Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz&High).
split;[exact Iz|rewrite<-Slot;unfold Yj;apply High].
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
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
Import QcLP Qbf QT QU Qoo QaF Qao QbFD Qbp Qah QcLQ Qkt Qtp QsJ QQ QbO Qbd Qac Qai Qaq QJ QY Q2Z QaL QN Qb9q QkG QG Qak QcO0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiBi input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->forall a,w2n ev<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YS9 en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3g x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfXs input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
intros addr Bnd;apply High;lia.
Qed.
Lemma YiBj input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YiBf(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3l input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiBi input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(Yp9 o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcO1.
Module QcO2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcO1 QX4 Qwd Qzr Qb1 QT Qp0 QkW QLX QbZ QaF Qaa Qao Qcd QAE Qbp QfE Qtj Qqe QQ QbO QjG Q1D QRG Qai QcLY Qaf Qaq QJ QbD Qab Qaj QcNx QY QN QG QLi QhX Qas Qad QNl Qqf QZ QcO0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiBk(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->YiBf(before_mark Yb4(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiBj input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma YiBl input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->YcQ(before_mark Yb4(Yh f0))e(has_room e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Here.
apply YiBg;[exact Fe|].
exact(YiBk e input ctxt s0 k lower a u e f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb Here).
Qed.
Lemma YiBm input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Ydx Yic f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcQ(before_mark Yb4(Yh f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
refine(YiBb input ctxt s0 k lower a u e e ev rec Yb4 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6P input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma YiBn(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->Ydx Yic f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YcQ(before_mark Yb4(Yh f0))e(Yi3C o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YKG f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0(Ix0&Slot)Enter0 Body Fl.
assert(Result:rjbL o ev rec z0/\Yj z0 ev 112=Yj x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)). }
refine(Yi3D input ctxt s0 k lower a u e o ev rec Yb4 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi6P input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcO2.
Module QcO3.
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
Import QT Qoo QaF Qao Qbp Qah QS7 QsJ QQ Qac QT5 Qai QcLY Qaq QJ QbD QY QN QkG QG Qak QcNz QcO0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiBo input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))) ->YiBf(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yg9I input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
exact(YiBd _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma YiBp input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y8Y rec(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(has_room o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiBg;[exact Fe|].
exact(YiBo input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
Lemma YiBq input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8p(set_locals ls(dec_clock x))) ->YiBf(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3W input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(YsY a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yfo x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YJZ input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma YiBr input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Y8p(set_locals ls(dec_clock x))) ->YcQ(before_mark mark body)e(has_room o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply YiBg;[exact Fe|].
exact(YiBq input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
End QcO3.
Module QcO4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qblw QbYb Qzr QZ QT Qao Qcd Qbp QV6 QDV QsP QbO3 Qqf QcNv QQ QjG Qac Q5f QcLY Qaq QbD QN Qak Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YiBs {F}(e y:state 64 F)ev rec f0 bnd: ((f0=guestFn_op_call/\bnd=YE9) \/ (f0=guestFn_op_callcode/\bnd=cc_bnd)) ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,bnd f=true ->(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->YcQ(before_mark Yb4(Yh f0))e(has_room e ev rec)site f args) ->rjbL e ev rec e ->evaluate(before_mark Yb4(Yh f0),e)=(None,y) ->has_room e ev rec y.
Proof.
intros Kind M Fr Gap Writers.
refine(YiBW e ev rec Fr Gap e y _ bnd funds_extra Ynx _ _ M _ _).
- destruct Kind as[(-> & ->)|(-> & ->)];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;assert(C:YE9 f=true).
{ destruct Kind as[(_& ->)|(_& ->)];[exact B|unfold YE9;rewrite B;reflexivity]. }
clear B;rename C into B;unfold YE9,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args B[Wr|Ext]Here;[exact(Writers site f args B(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+exact(Writers site f args B(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+exact(Writers site f args B(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&Fits)En Body Flow.
split;[exact(Yfwz _ e e ev rec site args M Fr Gap Here x p ls rt r0 z At Ix En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QV6.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHw(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
apply(Y1e x z ev Fits);intros i I;unfold Yj;apply Keep;intros j J Eq.
apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- intros;congruence.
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
Import HostMemory.
Import QaD Qblw Q5O Qbfy Qbg6 Qbwa Qcz QbDx QrA Qzr QjN QZ QT QU QkW QlQ QbZ Qao Qcd Qbp QbI QGa QV6 QGP QDV QSL QbO3 Qkt Qqf QaN QQ QjG Qbd Qac QcO4 QcLY Qaq QJ QbD Qab Qaj QN QG Qas QcNS.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition paid_ready(h:S)f0:=forall pre u tgt,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) ->caller_path Yb4 tgt u(Yh f0)h ->Yx pre=Yx u ->YghH pre u.
Theorem YiBt(start e t:S)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) ->paid_ready e guestFn_op_callcode ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) -> (YdL e t ev rec/\Yad t ev) \/ (exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\ has_room e ev rec en/\YiAA e en ev/\YA8 en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(Yg9 _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiBs e pre ev rec guestFn_op_callcode cc_bnd(or_intror(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YGx start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhEy start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre&Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaE _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdL e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YOh m last e ev rec QGa.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ys7 QGa.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx _)Exit).
exact(conj(Ysc e last t ev rec Et Bl)(proj2(Ytn last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfwu u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Yfy6 cc_pay _ _ _ _(or_introl eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGa.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yx en=Yx pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiAC e u en ev 242 _(or_intror eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y5j _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(Y1e pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(Yfwi en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfQV en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx _)SFm).
apply Tail;split.
*apply(Ysc e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ytn mid m ev rec Em Pm)).
Qed.
Theorem YiBu(start e t:S)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(has_room e ev rec)site f args) ->paid_ready e guestFn_op_call ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) -> (YdL e t ev rec/\Yad t ev) \/ (exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid/\ has_room e ev rec en/\YiAA e en ev/\YA8 en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
destruct(Yg9 _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(YiBs e pre ev rec guestFn_op_call YE9(or_introl(conj eq_refl eq_refl))M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Body Fl.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YGx start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(YhEy start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre&Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaE _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdL e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YOh m last e ev rec QGa.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ys7 QGa.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx _)Exit).
exact(conj(Ysc e last t ev rec Et Bl)(proj2(Ytn last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfx5 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Yfy6 YvG _ _ _ _(or_intror eq_refl)(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGa.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:Yx en=Yx pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj(YiAC e u en ev 241 _(or_introl eq_refl)M Fe(proj1(proj1 Sx))Path Addresses) (Y5j _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(Y1e pre en ev Fpre);intros;unfold Yj;now rewrite(f_equal fst MGp:memory en=memory pre).
+left.
destruct(Yfwi en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfQV en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx _)SFm).
apply Tail;split.
*apply(Ysc e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ytn mid m ev rec Em Pm)).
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
Import HostMemory.
Import Qbg6 QrA Qzr QT QU QbS3 QlQ QbZ QaF Qao Qcd Qbp QfE QbI QbF8 QbO3 Qkt Qqf QQ QjG Qbd QcO5 QcLY Qaq QJ QbD Qab Qaj QB8 QgM QY QN QG QdY Qas QcNS.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiBv(s z:S)ev rec:=exists en mid,reached Yz s(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ YA8 en/\YiAA s en ev/\qbb s ev rec en/\YiV en ev/\Yx z=Yx mid.
Theorem YiBw(start s t:S)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 242)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(has_room e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_callcode)e ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->Yl e=Yl(YaY s(n2w 242)) ->paid_ready e guestFn_op_callcode) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,YiBv s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(Yix Yz s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 242))(strlit "op")(n2w 242)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 242))=Yi)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(Yg9B s t ev rec(n2w 242)(fun z=>YiBv s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 242)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx _)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXQ _ s _ z 242 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiBt start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiAB s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXR _ s _ z 242 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfwx start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytn t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
Theorem YiBx(start s t:S)ev rec:panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 241)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(rjbL e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(has_room e ev rec)site f args) -> (forall e,reached Yz s(Yh guestFn_op_call)e ->reached QG.entry_call start(Yh guestFn_op_call)e ->Yl e=Yl(YaY s(n2w 241)) ->paid_ready e guestFn_op_call) ->evaluate(Yz,s)=(None,t) -> (YdL s t ev rec/\Yad t ev) \/(exists z,YiBv s z ev rec/\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(Yix Yz s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w 241))(strlit "op")(n2w 241)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w 241))=Yi)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(Yg9B s t ev rec(n2w 241)(fun z=>YiBv s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,Yl h=Yl(YaY s(n2w 241)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx _)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(YfXQ _ s _ z 241 rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(YiBu start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw&Pt)|(en&mid&Inner&CallG&SFm& (Ien&Fits) &Operand&Rows)].
+left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(Yey t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(Yed t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(YiAB s h en ev MGh Operand)|split]]].
*destruct Ien as((St&Obs) &Buf&_).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
*split;[exact Fits|exact(f_equal(@Yx _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfXR _ s _ z 241 exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
change(Yax 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
destruct(Yfx8 start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
left.
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx _)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(Ytn t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End QcO6.
Module QcO7.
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
Import Qg8 QqZ Qg1 QaJ Qai QJ QN QG Qmo QcMA QT Qab QS7 QaF QbS4 Qah QQ Qac QcNu QcNw QcNy QcNY QcNX.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QSl Qhr Qqe QaI Qbr QaR Qa5 FrameIterationWork QcM QaA Qap QbU QCO Qcn BBCopy Qam QjO QbZ Qao.
Import ListNotations.
Import QlX Q3j QLX QbSE Qcs.
Import QcMB.
Import BBCall QbSA BBCopy QqZ QcM Qg1 QbS4 Qsd QaF Qcn FrameIterationWork Qa5 QbU Qam QcJn Qbr QaR QaI QjO Qai QaA QCO QG Qap Qmo Qq3 Qas.
Import Qac QQ Qah QN QJ Qab QbZ Qao QcK8 QbI QqA QbR QbF Qkt QcNR QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbSA BBCall Qzr QWy QRG.
Import QcMD QcMF QNU QcMH QcMM Q0Q QfE QaG QT5 QVb QbWm QdU QgS Q1E QcMN.
Import Qji.
  Import QlQ Qq3 QcO2 QcO3 QcO5 QcO6 Qbg6.
Definition YiBy(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaI x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->qbb a ev rec u \/YWx start a a u ev rec tail lower/\YiAV a u.
Definition YiBz(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->List.In(w2n op)[241;242] ->forall ev rec tail root stack,YaI x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl(YaY a(n2w(w2n op))) ->QcO5.paid_ready h(Yax(w2n op)).
Theorem YiC0 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi7n start lower ->Ym4 start lower ->Yi7q start lower ->YiBz start lower ->YiBy start lower ->YiBU start lower.
Proof.
intros D start U P B AWH GS Ready Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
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
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Use:(YdL a u ev rec/\Yad u ev) \/(exists z,YiBv a z ev rec/\u=set_locals(locals a)z) ->qbb a ev rec u \/YWx start a a u ev rec tail lower/\YiAX a u(w2n op)).
{ intros[Ok|(z& (en&mid&Reach&ReturnG&Rows&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiAY(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest(proj1(proj1 Live))(proj2 Live)Fits(proj2(proj1 Live))(or_intror Rows)ReturnG(N.le_trans _ _ _ Low Time)ltac:(rewrite Exit;exact End)ltac:(cbn[List.In]in Two;intuition congruence)Ex ltac:(cbn[List.In]in Two;intuition congruence) (fun _=>Operand)). }
apply Use.
cbn[List.In]in Two;destruct Two as[E241|[E242|[]]].
- symmetry in E241.
assert(Fa:eval a Yar=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi7p a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_introl E241))as Core.
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiBx start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YSY input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9I input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6b input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3W input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi7m input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIy x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLY 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5M _(Yi6p input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(Yi6u input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6Q input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(YSY input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiBp input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6b input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiBr input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi7m input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIy x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLY 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5M _(Yi6p input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(YiBl input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiBm input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E241 in Fund;intros h AtH _ En;exact(Fund h AtH En).
- symmetry in E242.
assert(Fa:eval a Yar=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror E242)ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ).
destruct(Yi7p a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch(or_intror(or_introl E242)))as Core.
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiBw start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YSY input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(Yg9I input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6b input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(Yi3W input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi7m input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIy x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLY 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5M _(Yi6p input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(Yi6Q input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(YSY input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiBp input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6b input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiBr input ctxt s0 k lower a u e e ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi7m input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(YIy x a z ev bs tx msg fence first(pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep&Reg);exact(YLY 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x z addr Reg Key)))) |right No=>Yi5M _(Yi6p input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(YiBm input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E242 in Fund;intros h AtH _ En;exact(Fund h AtH En).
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
Import QcLP Qbf QT QU QcLR Qoo QaF Qao QFv Qbp Qah QbO4 Qtp QsJ QQ QbO Qbd Qac QT5 Qai Qaq QJ QfU QY Q2Z QaL QN QkG SiteTracker QG Qak.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Import alignment.
Theorem YiC1 saved input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yam en bs pl rows n bo arr tx log builder msg fence first ->forall key,YHl true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->Yi49 saved o ev rec en ->Yi49 saved o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec((Bs&Ps) &Fits).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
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
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YS9 en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi3g x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3T input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Y7K en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Y7K en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Y7K en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Y7K en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|apply(Yi4A saved en _ ev Fe Fits);intros addr Bnd;apply High;lia].
exact(Yp9 o last _ ev rec eq_refl(YDn o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma YiC2 saved input ctxt s0 k lower(a u h o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "is_account_alive")args ->YU3(before_mark mark body)h(strlit "is_account_alive")Y8p ->YhQ(before_mark mark body)h(Yi49 saved o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:Yi49 saved o ev rec(set_locals ls(dec_clock x)))by exact(Yi4B saved o x _ ev rec eq_refl Ix).
destruct(Yfo _ ev rec(proj1(proj1(proj1 Ien))))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiC1 saved input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcO8.
Module QcO9.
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
Import Qbca Qbcl Qbcj Qbcp Qb9i Qb9o QT Qa2 QU QcLf Qao QFv Qah QbO4 QQ QbO Qac Qai QhF QJ QgS Qab Qaj QY QaL QN QkG QqV QG Qae Qad QcLZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiC3 saved(o x z:S)ev rec:Yl z=Yl x ->Yi49 saved o ev rec x ->Yi49 saved o ev rec z.
Proof. intros E;exact(Yi4B saved o x z ev rec(f_equal Yx E)). Qed.
Theorem YiC4 saved input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yi49 saved o ev rec s ->Yi49 saved o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(YiC3 saved o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycr s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf3i x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YiC3 saved o s x ev rec Ex I)as Ix.
destruct(Yfo x ev rec(proj1(proj1(proj1 Ix))))as(sp&Sp&Floor&Cap).
assert(Iy:Yi49 saved o ev rec y).
{ destruct Ix as(Ix&Fits).
split.
2:{ refine(Yi4A saved x y ev Fr Fits _);intros addr Hi.
apply(Yf3D x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
refine(YDn o x y ev rec Fr Gap _ _(proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold YxK,frame_keys in*;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(Yf3D x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia. }
pose proof(YiC3 saved o y a ev rec Ea Iy)as Ia.
apply(YiC3 saved o b t ev rec Et).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4Q input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YxK ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold YxK;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct Ia as(Ia&Fits).
split.
2:{ refine(Yi4A saved a b ev Fr Fits _);intros addr Hi.
refine(YgZ9 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia. }
refine(YDn o a b ev rec Fr Gap _ _(proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name YgZI \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold YgZI;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(YbP _ _(@YnB _ name) (Yh guestFn_ws_storage_root_of) (All name InK)a b _(proj1 Ma)Read).
+rewrite Spa;exact(YgZH a b sp q Ma Spa Read).
- intros addr Hi;refine(YgZ9 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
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
Import Qbca QT QU QcLi QcLR QcLh QcO9 QaF Qao Qbp Qtp QsJ QQ QbO QfH Qac QT5 Qai Qaf Qaq QJ QgS QfU Qfn QnN QY QN QkG SiteTracker QG Qak.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YiC5 saved input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->Yi49 saved o ev rec en ->Yi49 saved o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr) (I&Fits).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycr en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YoG en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi4S input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target D Root U P ltac:(lia)Sponge Re Te(YoG en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(Yfo en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi3U input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(YhE o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Fit:parent_watch saved mid ev).
{ refine(Yi4A saved en mid ev Fr Fits _);intros addr H.
exact(YJZ input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
apply(YiC3 saved o last z ev rec Frame).
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(YiC4 saved input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycr mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(YiC3 saved o mid x ev rec eq_refl(conj Im Fit))).
Qed.
Lemma YiC6 saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "account_deployable")args ->YU3(before_mark mark body)h(strlit "account_deployable")deploy_seed ->YhQ(before_mark mark body)h(Yi49 saved o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(YiC5 saved input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yi4B saved o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl).
Qed.
End QcOA.
Module QcOB.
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
Import Qbf QBu QfK QkL Q7s QcLV Qyq QcLW Qao Qcd Qbp QDV Qbm QpX QAF QQ Qac Qaq Qaj QfU QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiC7(writers:funname->bool)f:=bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "charge_state_gas") ||writers f.
Definition YiC8(p:prog 64):=YfXC p||match p with panLang.Store a e=>Ywc[64;72;184]a e|_=>false end.
Definition YiC9 writers:=Yjs YiC8(YiC7 writers).
Example room_segments:YiC9 Y0V(before_mark gc_m1 YbT)=true/\ YiC9 YPa(before_mark gc_m2 Yhq)=true/\ YiC9 YUJ(before_mark Ytf Yc4)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YiCA {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=forall site f args,writers f=true ->YN site f args ->YhQ q s(qroom o ev rec)site f args.
Lemma YiCB {F}(s t o:state 64 F)ev rec stmt r writers:YiC9 writers stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiCA o ev rec stmt s writers ->qroom o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->qroom o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qroom o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Yi3y o x y ev rec E)).
assert(Calls:forall site f args,YFM(YiC7 writers)f=true ->YN site f args ->YhQ stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Yt8;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YiC7 in B;rewrite !Bool.orb_true_iff in B;destruct B as[[Lt|Cg]|Wg].
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yt8;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Yt8;exact(Yi3z stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(Yet5 stmt s Q(fun x y=>Yi3y o x y ev rec) (fun p=>YiC8 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Yi3y o x z ev rec(YdA _(Yb2 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold YiC8 in Sp;apply orb_true_iff in Sp as[Rc|Sp].
- apply YfXD in Rc;subst q.
exact(Yi40 x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
exact(Yi41 x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
End QcOB.
Module QcOC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcB QY8 QbcA QbeB Qcz Q6U QkL QcMc Qb3d Qbp QaN QQ Qbd QJ Qaj QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Import ListNotations.
Lemma YiCC(s w:S)k sh f args b:caller_path Yi87 Yhq w(DecCall k sh f args b)s ->exists pc ls rt v mid,QJ.entry_call s f args pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh/\shape_of v=rt/\ caller_path Yi87 Yhq w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;[reflexivity|eassumption]]]]. Qed.
Lemma YiCD(en w:S):mapped en ->reached YbT en Yhq w ->exists pre,evaluate(before_mark gc_m1 YbT,en)=(None,pre) /\Yx pre=Yx w.
Proof.
intros M At.
pose proof(sequence_spine_path Yi87 Yi89 warming_closed YbT warming_spine en w Yhq(proj1 M)At eq_refl)as Path.
rewrite YgXe in Path.
destruct(Qb3d.path_seq _ _ _ _ _ _ Path eq_refl)as(u&Guard&Rest).
destruct(YfPk _ _ _ _ _ _ _ _ Rest eq_refl)as(cd&E1&S1&P1).
destruct(YfPk _ _ _ _ _ _ _ _ P1 eq_refl)as(empty&E2&S2&P2).
destruct(Qb3d.path_seq _ _ _ _ _ _ P2 eq_refl)as(y&Clear&P3).
destruct(YfPk _ _ _ _ _ _ _ _ P3 eq_refl)as(m&E3&S3&P4).
destruct(YfPk _ _ _ _ _ _ _ _ P4 eq_refl)as(v&E4&S4&Last).
set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in*.
rewrite sender_binding in Last.
destruct(YiCC _ _ _ _ _ _ _ Last)as(p&ls&rt&rv&z&Enter&Run&Sh&Ty&Next).
rewrite YgXi in Next.
destruct(YiCC _ _ _ _ _ _ _ Next)as(b&l&ty&val&t&E&Call&Sh2&Ty2&Tail).
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in*.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qb3d.path_seq _ _ _ _ _ _ Tail eq_refl)as(q&Branch&End).
pose proof(Qb3d.YUh _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(YgXm _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as<-.
refine(YfM gc_m1 gc_t1(set_var(strlit "insufficient")val(set_locals(locals post)t))_ _ _).
rewrite YgXe;unfold post,x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
rewrite sender_binding.
eapply after_bind;[reflexivity|exact Enter|exact Run|exact Sh|exact Ty|].
rewrite YgXi.
eapply after_bind;[reflexivity|exact E|exact Call|exact Sh2|exact Ty2|].
apply at_mark;reflexivity.
Qed.
End QcOC.
Module QcOD.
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
Import Qcz QkL Q7s QcMh QcLV QcOB QOI Qyq QcLW QcOC Qao Qbp QQ Qac QJ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCE(en h w o:S)ev rec:mapped en ->YH ev ->w2n rec+104<=w2n ev ->qroom o ev rec en ->reached YbT en Yc4 h ->reached Yc4 h Yio w ->YiCA o ev rec(before_mark gc_m1 YbT)en Y0V -> (forall x,reached YbT en Yhq x ->YiCA o ev rec(before_mark gc_m2 Yhq)x YPa) ->YiCA o ev rec(before_mark Ytf Yc4)h YUJ ->qroom o ev rec w.
Proof.
intros M Fe Gap I Reach Site First Middle Last.
destruct room_segments as(K1&K2&K3).
destruct(Yi8S en h Yc4(proj1 M)Reach(or_intror eq_refl))as(x&Enter&Path).
destruct(YiCD en x M Enter)as(pre&Run&Data).
pose proof(Yi3y o pre x ev rec(eq_sym Data) (YiCB en pre o ev rec _ None Y0V K1 M Fe Gap First I Run Logic.I))as Ix.
destruct(YfM _ _ _ _ _ Path)as(mid&Run2&Data2).
pose proof(Yi3y o mid h ev rec(eq_sym Data2) (YiCB x mid o ev rec _ None YPa K2(path_mapped _ _ _ _ M Enter)Fe Gap(Middle x Enter)Ix Run2 Logic.I))as Ih.
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
destruct(YfM _ _ _ _ _(Yi91 _ _ _ start_spine_checked(proj1 Mh)Site))as(stop&Run3&Data3).
exact(Yi3y o stop w ev rec(eq_sym Data3) (YiCB h stop o ev rec _ None YUJ K3 Mh Fe Gap Last Ih Run3 Logic.I)).
Qed.
End QcOD.
Module QcOE.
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
Import QT QcLR Qoo QaF Qao Qbp Qkt Qtp QsJ QQ Qac QT5 Qai Qaq QJ QfU QY QN QkG SiteTracker QG Qak.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCF saved input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "get_account")args ->YU3(before_mark mark body)h(strlit "get_account")Y8p ->YhQ(before_mark mark body)h(Yi49 saved o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi3m input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Yp9 o x _ ev rec eq_refl Ix).
destruct(Yfo _ ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(Yi4A saved x z ev Fe Fits);intros addr A.
exact(YJZ input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Re RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Low).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcOE.
Module QcOF.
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
Import QWX Qbw QaD QZ QT QU QkL Q74 Qcq Qao Qbp QbO4 Qkt Qtp QsJ QQ Qbn Qkz Qaq Qab Qbv QfU Qbl QDj QjZ QaL QN QkG Qau SiteTracker Qc2 QiN Qae Q5V Qad.
Import QcLZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
  Theorem YiCG {F} saved(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yq r) ->Ybj s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybs.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s ev 168(Y8(memory s)ev 168)Ev D(Ybs s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YMN en fin hp r addr(n2w 1)rv(Yzp s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YYd en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YDn o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf&Pf).
intros Fit;apply(Yi4A saved s t ev Fr Fit).
intros a A;rewrite(f_equal memory FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiCH saved(s o:S)ev rec site args:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yi4e s ev ->YN site(strlit "warm_address")args ->YhQ(before_mark gc_m2 Yhq)s(Yi49 saved o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap(hp&row&Cell&Ready&Hp&Lim)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4g s o ev rec site args M Fe Gap(ex_intro _ hp(ex_intro _ row(conj Cell(conj Ready(conj Hp Lim)))))Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address") [Var Local(strlit "contract_address")])YXG)s site x)in Route.
assert(E:x=s).
{ destruct(Yew _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeNl _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
pose proof(proj1(proj1 Ix))as Ex.
destruct(Yfo s ev rec Ex)as(sp&_&Low&High).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiCG saved en z o ev rec row hp addr rv Fe Gap HL M(proj1(proj1 Ex))Cell(Yzp s en hp row eq_refl Ready)Hp Lim Addr(Yp9 o s en ev rec eq_refl Ix)Body Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4D en z ex(proj1 M)Body).
Qed.
End QcOF.
Module QcOG.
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
Import QkL Q7s QcMi QcLV Qyq QcLW QcO8 QcOA QcLa QcOD QcOE QcOF QaF Qao Qah QQ Qac Qai QJ QY QN QG Qri QcN0.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YiCI input ctxt s0 k lower(a u e:RunState)ev rec d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached Yz a(YfF d)e ->inputs92 d e ev rec -> (forall en,reached(YfF d)e YbT en ->qroom e ev rec en) ->forall h w,reached(YfF d)e Yc4 h ->reached Yc4 h Yio w ->qroom e ev rec w.
Proof.
intros D start U P Site Body Low Fr Gap Rd(G&T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros Seed h w Rh Rw.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rd))as Map.
destruct(Yi8T d e h(proj1 Map)Rh)as(en&At&Path).
destruct(G en At)as(Get&Inc&Others).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site R))as Me.
refine(YiCE en h w e ev rec Me Fr Gap(Seed en At)Path Rw _ _ _).
- intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
exact(YiCF None input ctxt s0 k lower a u en e ev rec gc_m1 YbT site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiCH None s e ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiC2 None input ctxt s0 k lower a u s e ev rec gc_m2 Yhq site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiC6 None input ctxt s0 k lower a u s e ev rec gc_m2 Yhq site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
- intros site f args Name Here;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
+exact(Yi4D None input ctxt s0 k lower a u h e ev rec site args D U P Site(reached_trans _ _ _ _ _ _ Rd Rh)Body Low(path_mapped _ _ _ _ Map Rh)Fr Gap Here(proj1(T h Rh))).
+exact(Yi4E None input ctxt s0 k lower a u h e ev rec Ytf Yc4 site args D U P Site(reached_trans _ _ _ _ _ _ Rd Rh)Body Low Fr Gap Here).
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
Import QbdG QBJ Qblw QTd Qbcx Qbcw Qbcs QcM5 Qan Qaa Qao Qcm Qqf QQ Qac QB8 QN Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc2 Yc1 YG).
Lemma YiCJ(x y o:S)ev rec hp stop:YH ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->rjbL o ev rec x/\YiV x ev ->rjbL o ev rec y/\YiV y ev.
Proof.
intros Fe Gap H(I&Fits).
split;[exact(Yi60 x y o ev rec hp stop Fe Gap H I)|].
refine(Y1e x y ev Fits _).
intros i[-> | ->];apply(fresh_high _ _ _ _ H);destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiCK(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y5X(creation_prefix second)h(fun x=>rjbL h ev rec x/\YiV x ev).
Proof.
intros M Layout Fe Gap.
apply YgZk;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(YiCJ x z h ev rec hp(Yac hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgaY h en second _ M Layout Visit)as ScratchE.
destruct(YgZn en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(YgZl x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn e(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgZm e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi5y e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi5z e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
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
Import Qbf Qbcr Qbww Qblw Qbcs QOi QBu QbFA Qao Qqf QcNv QAF QQ Qfd Qac Qaq QJ QbD QB8 QY QN.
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
Local Abbreviation Inv:=(fun x=>Entry x/\YiV x ev).
Lemma YiCL(h y:state 64 F)early second:mapped h -> (forall site f args,(f=strlit "extend_memory" \/second=false/\f=strlit "get_account") ->YN site f args ->YcQ(creation_cut early second)h Inv site f args) ->Y5X(creation_cut early second)h Inv ->Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,Yjs(pair_store second n)(effect_function(YgZV second)5)q=true ->Yea(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(YiBV o ev rec Fr Gap h(creation_cut early second) (YgZV second) (fun f=>negb second&&bool_decide(f=strlit "get_account"))_ _ Check _ M _ _).
all:try solve[intros f B;unfold YgZV in B;rewrite !orb_true_iff in B;destruct B as[[Core|Rd]|[Ex|Wr]]; [left;apply andb_true_iff in Core;exact(proj1 Core) |right;left;unfold YfXa in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity|apply bool_decide_spec in Ex;subst f;left;reflexivity|now right;right]].
all:try solve[intros site f args B W Here x p ls rt v z Visit;refine(Writers site f args _ Here x p ls rt v z Visit);unfold YgZV in B;destruct W as[W|Extra]; [rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;apply orb_true_iff in B as[R|R]; [unfold YfXa in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]] |];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(YgZX _ _ _ Sp Off)as(fuel&k&size&f&args&tail&Bad&_);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(YgZX _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
injection E as<-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(YhFS early second)as(key&sh&es&tail&Shape&Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YhFR,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in*.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YdA _(Yb2 8)YhFR ltac:(vm_compute;reflexivity)h e _(proj1 M)Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D&_&Bt&_).
pose proof(QcNv.entry_transfer o ev rec)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj1 Ie))as St.
refine(Ygu7 e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z(reached_trans _ _ _ _ _ _ Visit At)). }
assert(Here:YN stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx&Ox) &Bf&Ga).
split.
- exact(YkR _ e o ev rec stmt(strlit "stack_pop")es Me Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(Ywg _ e ev rec Me Fr stmt _ es(or_introl eq_refl)Here x p ls rt r z At(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.
End Prefix.
End QcOI.
Module QcOJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbwa QT QcLz QkL QcMY QcM8 QcOH QkW Qan QaF Qao Qcm Q4F QcOI Qqf QQ Qa9 Qac QcO3 Qai QJ Qab QB8 QY QN QG Qri.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiCM input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall en,reached(YfF d)e YbT en ->YiV en ev.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed en At.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(YZv d e en(proj1 M)At)as(pre&Run&Frame).
assert(Full:rjbL e ev rec pre/\YiV pre ev).
{ refine(YiCL e ev rec Fr Gap e pre false d M _(YiCK e ev rec d M Scratch Fr Gap) (proj1 Seed)Run).
intros site f args[-> | (-> & ->)]Here.
- intros x p ls rt r z At0(Ix&Fits)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At0)as Mx.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Root At0 Here)as(site' &Root' &Here').
split;[exact(YGx start x z e site' ev rec args p ls rt r C Root' Here' Mx Fr Gap Ix Enter Body Fl)|].
exact(YhEy start x z site' ev rec args p ls rt r C Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Body Fl Fits).
- refine(YiBr input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5W start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target Hit Here Enter). }
change(YiV(Yl en)ev);rewrite Frame;exact(proj2 Full).
Qed.
End QcOJ.
Module QcOK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QgP QbwZ QOi QBu QZ QT Qqn Qcq Qaa Qao Qcd QsP Qqf QAF QQ QjG QfH Qfd Qac Qaq QbD Qaj Qbv QlN QlC QN Qak Qa6 QkW QNl Qbm QzK Qir QiP QqN QaH QJ QkI QX5 QG Qab QaU Qbp QSI Qd3 QbZ QfJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
  Definition launch_cell {F}(o:state 64 F)ev rec base off(x:state 64 F):=rjbL o ev rec x/\Yj x base off=Yj o base off.
Definition YSL(ev base:word 64)off:= (base=ev/\off=112) \/w2n(base+n2w off)%w+8<=scratchStart.
Lemma YiCN {F}(x:state 64 F)ev rec base off:YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->YSL ev base off ->let a:=(base+n2w off)%w in YmL ev rec a/\Ye3 ev rec a/\cellP x ev rec a(memory x a).
Proof.
intros Fe Gap Live[(-> & ->)|Low].
- exact(Y8N x ev rec Fe Gap Live).
- exact(YWl x ev rec _ Fe Gap Live Low).
Qed.
Lemma YiCO {F} base off(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yj z base off=Yj x base off.
Proof.
intros Cs Root Here Mx Fe Gap Loc((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&Heap).
destruct Loc as[(-> & ->)|Low];[|exact(Heap _ Low)].
unfold Yj;apply Hz;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);rewrite !Yo in*by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiCP {F} base off(x z o:state 64 F)ev rec a e r:Ywc[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off ->rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->Yj z base off=Yj x base off.
Proof.
intros Sq Fe Gap Loc Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
unfold Yj;apply(proj2(proj2(YbS _ _ _ _ _ _ A V Run))).
change(scratchStart<=w2n ev)in Pf.
intro Same;apply(f_equal(@w2n 64))in Same.
destruct Loc as[(-> & ->)|Low];rewrite !Off in Same by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.
Theorem YiCQ base off(start e o:state 64 HostMemory.HostMemory)f0 ev rec mark bound special q:Yjs special(effect_function bound 5)q=true ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off -> (forall site f args,bound f=true ->Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall site f args,bound f=true ->Ytc f=false ->YN site f args ->YcQ(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall p,special p=true ->Ynx p=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->launch_cell o ev rec base off x ->launch_cell o ev rec base off z) ->Yea(before_mark mark(Yh f0))e(launch_cell o ev rec base off)p) ->Yea(before_mark mark(Yh f0))e(launch_cell o ev rec base off)q.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Extra.
set(Q:=launch_cell o ev rec base off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
refine(YBq _ e Q T _(YpQ _ _ Q T bound _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct(Ytc f)eqn:BaseCase.
2:{ exact(Other site f args B BaseCase Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Registered;rename BaseCase into B.
pose proof Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkR _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiCN x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YDv _ e ev rec _ _ M Fe Gap Clear site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkR _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(YiCN x ev rec base off Fe Gap Sx Loc)as(Clear&_&S).
exact(eq_trans(proj2(proj2(YDv _ e ev rec _ _ M Fe Gap Clear site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ rewrite<-Slot;unfold Yj;apply Mem;left;change(scratchStart<=w2n ev)in Pf.
destruct Loc as[(-> & ->)|Low];[rewrite Yo by lia;lia|lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Registered Wr Ne Here x p ls rt r0 z At Full Enter Body Fl)].
destruct(YgZ mark _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
split.
2:{ exact(eq_trans(YiCO base off start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Loc Ix Enter Body Fl)Slot). }
exact(YGx start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros part CheckPart;destruct(Ynx part)eqn:Sp;[|exact(Extra part CheckPart Sp T)].
intros x r0 z At(Ix&Slot)Body Fl;destruct part;try discriminate Sp.
split;[|exact(eq_trans(YiCP base off x z o ev rec _ _ r0 Sp Fe Gap Loc Ix Body Fl)Slot)].
exact(Yfwk x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Theorem YiCR base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r mark bound:Yjs Ynx(effect_function bound 5)(before_mark mark(Yh f0))=true ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off -> (forall site f args,bound f=true ->Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) -> (forall site f args,bound f=true ->Ytc f=false ->YN site f args ->YcQ(before_mark mark(Yh f0))e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(before_mark mark(Yh f0),e)=(r,y) ->YaZ r ->launch_cell o ev rec base off y.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Ie Run Flow.
refine(YiCQ base off start e o f0 ev rec mark bound Ynx _ Check Cs Root M Fe Gap Loc Writers Other _ e r y(reached_root _ _)Ie Run Flow).
intros part On Off;congruence.
Qed.
Theorem YiCS base off(start e y o:state 64 HostMemory.HostMemory)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off -> (forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(Ydz(Yh f0),e)=(r,y) ->YaZ r ->launch_cell o ev rec base off y.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yjs Ynx(effect_function Ytc 5)(Ydz(Yh f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YiCR base off start e y o f0 ev rec r YgO Ytc Check Cs Root M Fe Gap Loc(fun site f args _=>Writers site f args)_ Ie Run Flow).
intros site f args Yes No;rewrite Yes in No;discriminate No.
Qed.
End QcOK.
Module QcOL.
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
Import QbdG QBJ QTd Qbcx Qbcs QT QcM5 Qan Qaa Qao Qcm QNl QQ QJ QN Qae Qad QSI Qav Qc4 Qdn Qd4 Qdl QeZ.
Open Scope N_scope.
Definition YiCT(p:prog 64):bool:=match p with|panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_contract_address") ||bool_decide(f=strlit "compute_create2_contract_address") |_=>false end.
Lemma YiCU:forallb(YaG YiCT Qc4.writer_family)(functions guestAst)=true/\ forall second,YDZ(creation_prefix second)=true.
Proof. split;[vm_compute;reflexivity|intros[];vm_compute;reflexivity]. Qed.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc2 Yc1 YG).
Lemma YiCV(h en:S)second msg f args size b(hp:word 64):mapped h ->YhyN h msg ->output_callee f size b ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Yn en(Yac hp size) ->w2n hp<=w2n Yy ->w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:Yj9(Ylb(w2n msg+176))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiCT(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(YpF YiCT _ h en _ _(proj1 YiCU) (proj1 M)(proj2 YiCU second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yn in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yy)with 2952790016 in*.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
unfold Yac in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
End QcOL.
Module QcOM.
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
Import Qbf QbdG Qbcr QBJ QTd Qbcx Qbcw Qbcs QBu QZ QT QcM5 QbFA Qan Qaa Qao Qcm Q4F Qbm QNl Qqf QAF QQ Qfd Qac Qaq QJ QbD QcOK QN QG Qae Qad QcOL QSI.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc2 Yc1 YG).
Definition YiCW(h:S)ev base off:= (base=ev/\off=112) \/ (YhyN h base/\off=32).
Lemma YiCX(h:S)ev rec second base off:YiCW h ev base off ->mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y5X(creation_prefix second)h(launch_cell h ev rec base off).
Proof.
intros Loc M Layout Fe Gap.
apply YgZk;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgaY h en second _ M Layout Visit)as ScratchE.
destruct(YgZn en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yn e(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yac hp size)).
{ refine(YgZl x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(YgZm e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi5y e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi5z e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi60 x z h ev rec hp(Yac hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yj.
destruct Loc as[(-> & ->)|(Root& ->)].
- apply(fresh_high _ _ _ _ Post).
destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->.
destruct(YiCV h en second base f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi).
exact(fresh_low _ _ _ _ Post _ Lo Hi).
Qed.
Lemma YiCY(h:S)ev rec second:mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y5X(creation_prefix second)h(Yi3C h ev rec).
Proof. exact(YiCX h ev rec second ev 112(or_introl(conj eq_refl eq_refl))). Qed.
Lemma YiCZ base off(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:YSL ev base off ->panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,second=false/\f=strlit "get_account" ->YN site f args ->YcQ(creation_prefix second)e(launch_cell o ev rec base off)site f args) ->Y5X(creation_prefix second)e(launch_cell o ev rec base off) ->launch_cell o ev rec base off e ->evaluate(creation_prefix second,e)=(r,y) ->YaZ r ->launch_cell o ev rec base off y.
Proof.
intros Loc Cs Root M Fe Gap Writers Pair Ie Run Flow.
assert(Scan:forall n q,Yjs(pair_store second n)(effect_function(YgZV second)5)q=true ->Yea(creation_prefix second)e(launch_cell o ev rec base off)q).
{ intros n;induction n using lt_wf_ind;intros q Check.
refine(YiCQ base off start e o _ ev rec Yjy _ _ _ Check Cs Root M Fe Gap Loc _ _ _).
3:{ intros part Sp Off Same.
destruct(YgZX _ _ _ Sp Off)as(fuel&k&size&f&args&tail&E& -> &Fill&Next).
exact(Pair k size f args tail Fill Same(H fuel ltac:(lia)tail Next)). }
all:intros site f args B;unfold YgZV in B.
- intros W Ne Here;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
+unfold YfXa in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;contradiction|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
- intros No Here;rewrite No in B;cbn[andb]in B;rewrite orb_false_l in B.
apply orb_true_iff in B as[R|R].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YfXa in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity. }
refine(reader_invocation _ e(launch_cell o ev rec base off)f Ar _ M site args Here).
intros x z E _ _(Live&Slot);split;[exact(rjbL_data o x z ev rec E Live)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
+apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;subst f;discriminate No|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args(conj Off Eq)Here)].
}
exact(Scan 2%nat _(YgZW second)e r y(reached_root _ _)Ie Run Flow).
Qed.
Lemma YiCa(start e y o:state 64 HostMemory.HostMemory) (second:bool)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh(if second then guestFn_op_create2 else guestFn_op_create))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,second=false/\f=strlit "get_account" ->YN site f args ->YcQ(creation_prefix second)e(Yi3C o ev rec)site f args) ->Y5X(creation_prefix second)e(Yi3C o ev rec) ->Yi3C o ev rec e ->evaluate(creation_prefix second,e)=(r,y) ->YaZ r ->Yi3C o ev rec y.
Proof. exact(YiCZ ev 112 start e y o second ev rec r(or_introl(conj eq_refl eq_refl))). Qed.
End QcOM.
Module QcON.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ QT QcLz QcM8 Qan QaF Qao Qcm Q4F Qbm QNl QQ Qa9 QcO3 Qai QJ QcO0 QcOM QY QN QG Qri.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiCb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Yi3C e ev rec pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
refine(YiCa start e pre e d ev rec r C Root M Fr Gap _(YiCY e ev rec d M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here.
refine(YiBh _ e e ev rec site _ args Fr _).
refine(YiBq input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I& (Idx&Target) &_).
exact(Yi5W start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap I Idx Target Hit Here Enter).
Qed.
End QcON.
Module QcOO.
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
Import QaD QHU QZ QT Qsp QBY QlQ QbZ Qcq Qao QaM Qam QaG Q6L QbDu QaU Qqf QQ Quz Qac Qbn QcOK Qaa Qa60 QbDr QN QkI Qld QbDz Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YiCc ev base off i:YH ev ->YSL ev base off ->i<=232 ->i<>112 -> (base+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros(Floor&Roof&_) [(-> & ->)|Low]I Ne E.
- apply Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia.
- change(scratchStart<=w2n ev)in Floor;change scratchEnd with 2965299200 in Roof.
rewrite E,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiCd {F} base off(s t:state 64 F)ev:mapped s ->YH ev ->YSL ev base off ->YE s ev ->evaluate(Yqy,s)=(None,t) ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Ev Run.
rewrite evaluate_eqn in Run;cbn[Yqy evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXs s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycm s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay4 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybs entry ev 64)(Ybs entry ev 72)(Ybs entry ev 192)Call)as(_&_&_&Other).
unfold Yj;apply Other;apply(YiCc ev base off _ Fr Loc);lia.
Qed.
Lemma YiCe {F} base off(s t:state 64 F)ev rec r:mapped s ->YH ev ->YSL ev base off ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(YRO,s)=(r,t) ->Yah r ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Gap Stack Run Flow.
assert(Is:YdL s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
assert(Parts:exists u v w,evaluate(Yvj 64 "gas",s)=(None,u) /\ evaluate(Yvj 72 "reservoir",u)=(None,v) /\evaluate(Yqy,v)=(None,w) /\ evaluate(YJ0,w)=(r,t)).
{ destruct r as[[| | | |rv|tag rv|evt]|];try contradiction Flow.
- destruct(YaE(Yvj 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE(Yvj 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaE Yqy _ _ _ _ eq_refl End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YGH(Yvj 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGH(Yvj 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGH Yqy _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))). }
destruct Parts as(u&v&w&A&B&Cond&Push).
pose proof(Yfwe s u s ev rec(YfK(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfwe u v s ev rec(YfK(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfwf v w s ev rec Mv Fr Gap Iv Cond)as Iw.
destruct(YiCN w ev rec base off Fr Gap(proj1 Iw)Loc)as(Cls&_&Words&Apart&_).
assert(Ptr:Yj t base off=Yj w base off)by exact(Yf8X _ w t ev rec 2 _ _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap Words Apart Cls Push ltac:(destruct r;exact Flow||contradiction)).
rewrite Ptr.
rewrite(YiCd base off v w ev Mv Fr Loc(proj1(proj1(proj1 Iv)))Cond).
destruct(Yaoe _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(Yaoe _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YE in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybl _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yj;rewrite Other,Keep by(apply(YiCc ev base off _ Fr Loc);lia);reflexivity.
Qed.
Theorem YiCf {F} base off(s t:state 64 F)ev rec flag:mapped s ->YH ev ->YSL ev base off ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->Yj t base off=Yj s base off.
Proof.
intros M Fr Loc Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfQL s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdL s u ev rec).
{ apply(Yfwd s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykb List.In]in*;tauto. }
pose proof(YiCe base off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch Logic.I)as K.
unfold Yj in*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),K.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiCc ev base off _ Fr Loc);lia.
Qed.
End QcOO.
Module QcOP.
Import QcOK QcOO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBu QZ QT Qpa QU Qao QaH Qcd QV6 QGP QDV Qbm QbO3 Qkt Qtp QQ Qus Qac QJ Qaj QlN QN QkI Qak Qaz Qaq.
Import QAF Qbf QfK QpX QfU SiteTracker.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YiCg {F} base off(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaZ r ->Yj z base off=Yj x base off.
Proof.
intros Mx Fe Gap Loc((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEe F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YA0 _(YnQ 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qaz.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbM _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9k entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
unfold Yj;apply Keep;intros i In.
apply(YiCc ev base off i Fe Loc);cbn in In;intuition lia.
Qed.
Definition YLU(p:prog 64):bool:=YfXC p||match p with panLang.Store a e=>Ywc[64;72;184]a e|_=>false end.
Definition Y1T {F} base off(s o:state 64 F)ev rec(x:state 64 F):=qbb o ev rec x/\Yj x base off=Yj s base off.
Lemma YiCh {F} base off(s t o:state 64 F)ev rec stmt r bound:Yjs YLU bound stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off ->qbb o ev rec s -> (forall site f args,bound f=true ->YfXU f=false ->YN site f args ->YhQ stmt s(Y1T base off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Y1T base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x/\Yj x base off=Yj s base off).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _(H&Slot);split;[exact(Yp9 o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,Yx z=Yx x ->Q x ->Q z)by(intros x z E(H&Slot);split;[exact(Yp9 o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,YFM bound f=true ->YN site f args ->YhQ stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Yt8;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(YfXU f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route(Ix&Slot)Enter Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
unfold YfXU in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+split;[exact(YXn _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
destruct(YiCN x ev rec base off Fe Gap(proj1(proj1 Ix))Loc)as(Cls&_&Cell).
exact(eq_trans(proj2(proj2(YDv _ s ev rec _ _ M Fe Gap Cls site f args Stack Here x p ls rt r0 z At Cell Enter Body Fl)))Slot).
+apply bool_decide_spec in Credit;subst f.
split;[exact(Yfx0 _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXL Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YHw(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(YiCc ev base off i Fe Loc);cbn in I;intuition lia.
}
refine(Yet5 stmt s Q Same(fun p=>YLU p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yaa _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(YdA _(Yb2 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix&Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YLU in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfXD in Rc;subst q.
exact(conj(YfxF x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(YiCg base off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+destruct q;try discriminate Sp.
split;[exact(YfxG x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite<-Slot;unfold Yj.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev dst w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbS _ _ _ _ _ _ A V Body)));apply(YiCc ev base off i Fe Loc);cbn in In;intuition lia.
Qed.
Lemma YiCi {F} base off(s t o:state 64 F)ev rec stmt r: (stmt=YzV \/stmt=YCK) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Yj t base off=Yj s base off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:Yjs YLU YfXU stmt=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(YiCh base off s t o ev rec stmt r YfXU Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.
Definition YiCj {F}(s o:state 64 F)ev rec:=Y1T ev 112 s o ev rec.
End QcOP.
Module QcOQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QBu QZ QkL Qaa Qao Qbp QV6 QGP Qbm Qkt Qtp QAF QQ Qac Q5f Qaq QcOP QN Qak.
Import QfU Q7s SiteTracker QcOK.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YiCk:Yjs YLU(YGn Y0V)(before_mark gc_m1 YbT)=true/\ Yjs YLU(YGn(fun _=>false))YfXf=true/\ Yjs YLU(YGn YPa)(before_mark gc_m2 Yhq)=true/\ Yjs YLU(YGn YRb)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiCl {F} base off(s t o:state 64 F)ev rec stmt r writers:Yjs YLU(YGn writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off ->qbb o ev rec s -> (forall site f args,writers f=true ->YN site f args ->YhQ stmt s(Y1T base off s o ev rec)site f args) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Y1T base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Writers Run Flow.
refine(YiCh base off s t o ev rec stmt r(YGn writers)Check M Fe Gap Loc Init _ Run Flow).
intros site f args B Ex Here.
unfold YfXU in Ex;apply orb_false_iff in Ex as[Stack Credit].
unfold YGn in B;rewrite Stack,Credit in B;rewrite !orb_true_iff in B.
destruct B as[[[[Bad|Lt]|Cg]|Bad]|Wr];try discriminate Bad.
- apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Yt8;refine(reader_invocation stmt s(Y1T base off s o ev rec)_ Ar _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(Yp9 o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- apply bool_decide_spec in Cg;subst f.
apply Yt8;intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(YfxE _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QV6.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YHw(set_locals ls(dec_clock x))z ev _ YbO0 r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;destruct Fe as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Loc as[(-> & ->)|Low].
+apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+assert(H:w2n ev<=w2n(ev+n2w i)%w)by(destruct I as[<-|[<-|[<-|[]]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
apply(f_equal w2n)in E;lia.
- exact(Writers site f args Wr Here).
Qed.
End QcOQ.
Module QcOR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcz QjN QBu QZ QkL Qao Qbp QaU QDn Qbm Qkt Qtp QaN QQ Qac Qaq QJ Qab QcOQ QcOP QN QTF QfU Q7s QcOK.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Creation.
Context {F:Type} (base:word 64) (off:N)(en o:state 64 F)(ev rec:word 64).
Local Abbreviation Inv:=(Y1T base off en o ev rec).
Definition YiCm p(s:state 64 F) (writers:mlstring->bool):=forall site f args,writers f=true ->YN site f args ->YhQ p s(Y1T base off s o ev rec)site f args.
Definition YiCn:=YiCm(before_mark gc_m1 YbT)en Y0V/\ (forall s,reached YbT en gc_col s ->YiCm gc_col s YRb) /\ (forall s,reached YbT en Yhq s ->YiCm(before_mark gc_m2 Yhq)s YPa).
Hypotheses(M:mapped en)(Fe:YH ev)(Gap:w2n rec+104<=w2n ev)(Loc:YSL ev base off).
Lemma YiCo s t p r writers:Yjs YLU(YGn writers)p=true ->mapped s ->YiCm p s writers ->Inv s ->evaluate(p,s)=(r,t) ->YaZ r ->Inv t.
Proof.
intros Check Ms Sites(Bank&Slot)Run Flow.
destruct(YiCl base off s t o ev rec p r writers Check Ms Fe Gap Loc Bank Sites Run Flow)as(Q&E).
exact(conj Q(eq_trans E Slot)).
Qed.
Lemma YiCp p mark c a b(s t:state 64 F)r first arm:prefix_target mark[]p=Some(Seq(If c a panLang.Skip)b) ->Yjs YLU(YGn first)(before_mark mark p)=true ->Yjs YLU(YGn arm)a=true ->YiCm(before_mark mark p)s first ->(forall u,reached YbT en a u ->YiCm a u arm) ->reached YbT en p s ->Inv s ->evaluate(p,s)=(r,t) ->Yah r ->Inv t \/exists m last,reached YbT en b m/\Inv m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros Cut K L Start ArmSites Root Is Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c a panLang.Skip)b)u p s/\ reached YbT en(Seq(If c a panLang.Skip)b)u/\evaluate(Seq(If c a panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YEy _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaZ v ->Inv y).
{ intros y v E G;exact(YiCo s y _ v first K Ms Start Is E G). }
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
assert(Iu:Inv u).
{ split;[exact(Yp9 o pre u ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c a panLang.Skip,u)=(v,m) ->YaZ v ->Inv m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiCo u m _ v arm L(path_mapped _ _ _ _ M Site) (ArmSites u SiteB)Iu E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;destruct(Arm last r Test Go)as(Bank&E).
split;[exact(YhE o last t ev rec Exit Bank)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact E.
Qed.
Theorem YiCq t r:YiCn ->qbb o ev rec en ->evaluate(YbT,en)=(r,t) ->Yah r ->Inv t \/exists m last,reached YbT en Yc4 m/\Inv m/\ evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros(Get&Inc&Reads)Seed Run Flow.
destruct YiCk as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct(YiCp _ _ _ _ _ en t r _(fun _=>false)C1 K1 K2 Get(fun x _ site f args N=>False_rect _(Bool.diff_false_true N)) (reached_root _ _)(conj Seed eq_refl)Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct(YiCp _ _ _ _ _ m last r _ _ C2 K3 K4(Reads m Visit)Inc Visit Im Rest Flow)as[(B&Slot)|(u&z&Hit&Iu&Body&Final)].
- left;split;[exact(YhE o last t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact Slot.
- right;exists u,z;exact(conj Hit(conj Iu(conj Body(eq_trans Exit Final)))).
Qed.
End Creation.
Definition YiCr {F}(en o:state 64 F)ev rec M Fe Gap:=YiCq ev 112 en o ev rec M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcOR.
Module QcOS.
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
Import QT QkL Q7s QcLR QB0 QcLS QcO8 QcOA QcLa QcOE QcOF QaF Qao QaU Qkt Qtp QsJ QQ QbO QfH Qac Qai Qaq QJ Qab QcOR QcOP QfU QY QN SiteTracker QG QcN0 Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiCs input ctxt s0 k lower(a u h o:S)ev rec body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "increment_nonce")args ->YU3(body)h(strlit "increment_nonce")Yi3r ->YhQ(body)h(YiCj h o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route(Ix&Slot)Enter Body Fl.
split;[exact(Yi3t input ctxt s0 k lower a u h o ev rec body site args D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(Yaa _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd At)(YO5 x site _ args p ls rt Here Enter))as Rp.
pose proof(Ya7 _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(Yi4C(Some h)input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap(Seeds site args x _ ls rt Here Route Enter)(Yp9 o x _ ev rec eq_refl Ix)Slot).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl).
Qed.
Theorem YiCt input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yi8r ev en ->qbb o ev rec en ->evaluate(YbT,en)=(r,t) ->Yah r ->YiCj en o ev rec t \/exists m last,reached YbT en Yc4 m/\YiCj en o ev rec m/\ evaluate(Yc4,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R Body Low Me Fr Gap(Get&Inc&Others)Init Run Flow.
refine(YiCr en o ev rec Me Fr Gap t r _ Init Run Flow).
split;[|split].
- intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
exact(YiCF(Some en)input ctxt s0 k lower a u en o ev rec gc_m1 YbT site args D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold YRb in Name;apply bool_decide_spec in Name;subst f.
exact(YiCs input ctxt s0 k lower a u s o ev rec gc_col site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low(path_mapped _ _ _ _ Me Rs)Fr Gap Here(Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm&Alive&Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(YiCH(Some s)s o ev rec site args Ms Fr Gap Warm Here).
+apply bool_decide_spec in A;subst f.
exact(YiC2(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 Yhq site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Alive).
+apply bool_decide_spec in B;subst f.
exact(YiC6(Some s)input ctxt s0 k lower a u s o ev rec gc_m2 Yhq site args D U P Site(reached_trans _ _ _ _ _ _ R Rs)Body Low Ms Fr Gap Here Deploy).
Qed.
End QcOS.
Module QcOT.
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
Import Qcz QjN Qku QBu QZ QkL Q7s QcLR QcLS Qyq QcLW QcLa QaF Qao Qbp QaU QDn Qbm Qkt Qtp QaN QQ Qac Qai QJ Qab QcOQ QcOS QcOP QY QN QG QTF QcN0 QcOK QcOR.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Ytf Yc4).
Lemma YiCu:Yjs YLU(YGn YUJ)prefix=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiCv(w last:S)ret:evaluate(Yio,w)<>(Some(panSem.Return ret),last).
Proof.
unfold Yio;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock w=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]z];[destruct res|];try discriminate.
destruct(negb _);discriminate.
Qed.
Definition YiCw base off(en o t:S)ev rec r:=exists h z w last v,reached YbT en Yc4 h/\qbb o ev rec h/\Yl t=Yl z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yio w/\Y1T base off en o ev rec w/\ evaluate(Yio,w)=(v,last) /\Yl t=Yl last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Definition YiCx(en o t:S)ev rec r:=YiCw ev 112 en o t ev rec r.
Theorem creation_launch_cell base off(en o t:S)ev rec r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off -> (Y1T base off en o ev rec t \/exists h z,reached YbT en Yc4 h/\Y1T base off en o ev rec h/\ evaluate(Yc4,h)=(r,z) /\Yl t=Yl z) -> (forall h,reached YbT en Yc4 h ->YiCm base off o ev rec prefix h YUJ) ->Yah r ->Y1T base off en o ev rec t \/YiCw base off en o t ev rec r.
Proof.
intros Me Fr Gap Loc Step0 Sites Flow.
destruct Step0 as[Done|(h&z&At& (Bank&Slot) &Rest&Exit)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaZ v ->Y1T base off en o ev rec pre).
{ intros pre v Prefix Good.
assert(Step:Y1T base off h o ev rec pre).
{ refine(YiCl base off h pre o ev rec _ v YUJ YiCu Mh Fr Gap Loc Bank(Sites h At)Prefix Good). }
exact(conj(proj1 Step)(eq_trans(proj2 Step)Slot)). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Ytf(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w Yc4 h/\ reached YbT en(Seq Yio(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq Yio(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yg9 _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YEy _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(Check z r Early Go)as(B&E);split;[exact(YhE o z t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory z);exact E. }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Check pre None Exec Logic.I)as(Ipre&Saved).
assert(Iw:Y1T base off en o ev rec w).
{ split;[exact(Yp9 o pre w ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory w);exact Saved. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;unfold YiCw;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiCv w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
Theorem YiCy input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yi8r ev en -> (forall h,reached YbT en Yc4 h ->YU3 prefix h(strlit "increment_nonce")Yi3r) ->qbb o ev rec en ->evaluate(YbT,en)=(r,t) ->Yah r ->YiCj en o ev rec t \/YiCx en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Sources Tail Init Run Flow.
refine(creation_launch_cell ev 112 en o t ev rec r Me Fr Gap(or_introl(conj eq_refl eq_refl)) (YiCt input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low Me Fr Gap Sources Init Run Flow)_ Flow).
intros h At.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(path_mapped _ _ _ _ Me At)as Mh.
intros site f args Name Here;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Yi4D(Some h)input ctxt s0 k lower a u h o ev rec site args D U P Site Rh Body Low Mh Fr Gap Here(Tail h At)).
- exact(Yi4E(Some h)input ctxt s0 k lower a u h o ev rec Ytf Yc4 site args D U P Site Rh Body Low Fr Gap Here).
Qed.
End QcOT.
Module QtP.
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
Import QBJ QZ QkL QcMY QcLc Qyq QcLW QaF Qao QaU Qbm Qtp QNl QQ Qac Qai QJ Qab QcOT QcOP QY QN QG Qri QcN0 Qkt.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YJH(d:bool)(e:S)ev rec:=inputs92 d e ev rec/\ (forall h,reached(YfF d)e Yc4 h ->forall w last ex,tail_active h ->reached Yc4 h Yio w ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yi4I w) /\ (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->Yi3C e ev rec pre).
Definition YiCz d(e t:S)ev rec r:=r=Some(panSem.Return(ValWord(n2w 1))) /\ exists h z w last,reached(YfF d)e Yc4 h/\qbb e ev rec h/\Yl t=Yl z/\ evaluate(Yc4,h)=(r,z) /\reached Yc4 h Yio w/\YiCj e e ev rec w/\ evaluate(Yio,w)=(None,last) /\Yl t=Yl last.
Theorem YiD0 input ctxt s0 k lower(a u e en t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->reached(YfF d)e YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YJH d e ev rec ->evaluate(YbT,en)=(r,t) ->Yah r ->YiCj e e ev rec t \/YiCz d e t ev rec r.
Proof.
intros D start U P Site Handler At Body Low Me Fr Gap((G&Tail) &Seeds&Setup)Run Flow.
destruct(YZv d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
pose proof(YhE e pre en ev rec Eq(conj Banks Buffer))as Init.
assert(Slot:Yj en ev 112=Yj e ev 112).
{ unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact Entry. }
pose proof(reached_trans _ _ _ _ _ _ Handler At)as R.
destruct(YiCy input ctxt s0 k lower a u en e t ev rec r D U P Site R Body Low(path_mapped _ _ _ _ Me At)Fr Gap(G en At) (fun h V=>proj1(Tail h(reached_trans _ _ _ _ _ _ At V)))Init Run Flow)as[(Bt&End)|(h&z&w&last&v&V&Hbank&Zframe&Rest&Call& (Bw&Ptr) &Test&Exit&Cases)].
{ left;exact(conj Bt(eq_trans End Slot)). }
pose proof(reached_trans _ _ _ _ _ _ At V)as Rh.
destruct Cases as[(-> &Ret)|(-> &ex& ->)].
- right;split;[exact Ret|];exists h,z,w,last.
exact(conj Rh(conj Hbank(conj Zframe(conj Rest(conj Call(conj(conj Bw(eq_trans Ptr Slot))(conj Test Exit))))))).
- destruct(Yi4M input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ Rh Call))Body Low Fr Gap(Seeds h Rh w last ex(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Hbank))))Call Test)Bw Test)as(B&Keep).
left;split;[exact(YhE e last t ev rec Exit B)|].
unfold Yj;rewrite(f_equal memory Exit:memory t=memory last);exact(eq_trans Keep(eq_trans Ptr Slot)).
Qed.
End QtP.
Module QcOU.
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
Import QcLc QcLW.
Import Qhr QbSE Qg8 BBCall BBCopy QdU QcM QZ QkL QcLw QcMg QcM0 QcMi QcMq QcMn QcMr QcMt QcMf QcLm QcMd Q74 Qg1 Qaw QbZ Qan QaF Qcn FrameIterationWork Qa5 Qao QbU Qam Qah QaJ Qcs QyX QbEz QbF0 Qcm Qtj Qqf Qbr QaR QQ QaI QjO Qac Qai QaA QJ Qaj QY QN QCO QG Qap Qmo Qri QcN0 QcN2 QcN3.
Import QT Qbp QfE QcN4 QcLR QcLS Qyq Qab Qkt Qas QbS4 QbSA QqZ QsQ QiK QcNM QqA QbR QbF QcO7 QbI QcN6 QAB QcOG QcOJ QcMY QB8 Qtp QcNX.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import QBa QcNW QcON QtP QZ.
Definition YiD1(watch:option(word 64))(a w:RunState):=forall anchor,watch=Some anchor ->Ywk w anchor/\Yj w anchor 32=Yj a anchor 32.
Definition YiD2(track:bool) (watch:option(word 64)) (a u:RunState)ev rec:=exists w mid,YiD1 watch a w/\(track=true ->Yj w ev 112=Yj a ev 112) /\reached Yz a Yio w/\qbb a ev rec w/\YiV w ev/\ Yi9B w/\(forall anchor,YiAT a u anchor ->Ywk w anchor) /\ (exists b,reached Yz a(nonce_tail false)b/\ FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr")) /\ evaluate(Yio,w)=(None,mid) /\Yl u=Yl mid.
Definition YiD3:=YiD2 false None.
Definition YiD4(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaI x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall z,Yi9z a z ev rec(w2n op) ->u=set_locals(locals a)z ->YiD3 a u ev rec ->YWx start a a u ev rec tail lower/\YiAV a u.
Theorem YiD5 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->Y7 a ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->reached QG.entry_call start(YfF d)e ->Yl e=Yl a ->(pair_ready d e ev rec/\ forall h,reached(YfF d)e Yc4 h ->YU3(before_mark Ytf Yc4)h(strlit "increment_nonce")Yi3r/\ (forall w,reached Yc4 h Yio w ->YiV w ev)) /\ YJH d e ev rec/\ (forall h,reached(YfF d)e Yc4 h ->tail_active h ->forall w last v,reached Yc4 h Yio w ->evaluate(Yc4,h)=(Some(panSem.Return v),last) ->Yi9C h w).
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Yi9x input ctxt s0 k lower D M U P AWH Src)as H100.
pose proof(Yi9w start lower M H100)as H99.
pose proof(Yi9u input ctxt s0 k lower D M U P H99)as H98.
pose proof(Yi9s start lower M H98)as GS.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Sites).
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi8t a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
destruct(H100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(b1&p1&rows1&n1&bo1&arr1&tx1&log1&builder1&msg1&fence1&first1&_&_&_&Both).
intros d e Op Handler Root Ea.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(Yi8G input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix&Sender).
destruct(Sites d e Op Handler Ea)as(G&T).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(YfF d)e YbT en ->reached YbT en Yhq w ->Yi4e w ev/\Yi4h w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0&Warm&Transport&ca&Arg&Owned).
destruct(Yi8D input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y6F a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(YfF d)e YbT en ->reached YbT en branch t -> (branch=gc_col \/branch=Yc4) ->Yi8Z t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi8h input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi8i w s ev(path_mapped _ _ _ _ Men Rw) (proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit) (Nonce en t gc_col AtG Hit(or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi4m w ev Mw Seed)|]].
exact(Yi5K input ctxt s0 k lower a u w ev D U P Site(reached_trans _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc&Seeds);split.
{ destruct(Yi8T d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH) (Nonce en h Yc4 AtG Hit(or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi4N input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))Body Low Fr Gap(Seeds w last ex ActiveTail R Fault)Iw Fault). }
split.
2:{ split;[|exact(proj2(Both d e Op Handler Ea))].
split;[exact Inputs|split].
- intros h AtH;exact(proj2(T h AtH)).
- exact(YiCb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
split.
- split;[exact Prefix|exact(Yi8s input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs)].
- intros h AtH;split;[exact(proj1(proj2 Inputs h AtH))|].
intros w Sc.
refine(proj2(YiCI input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs _ h w AtH Sc)).
intros en R.
destruct(YZv d e en(proj1 Me)R)as(pre&RunP&Eq).
pose proof(Prefix e None pre(reached_root _ _)I RunP Logic.I)as Ip.
split.
+exact(YhE e pre en ev rec Eq(conj(proj1 Ip)(proj1(proj2 Ip)))).
+exact(YiCM input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))en R).
Qed.
Theorem YiD6 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->YiD4 start lower ->YiBy start lower.
Proof.
intros D start U P AWH Src Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Eop:w2n op=240 \/w2n op=245)by(cbn[List.In]in I;intuition congruence).
clear I;assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[K V];exact(Skip(conj(or_intror K)V))).
pose proof(YiD5 input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb)as Ready.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Start:forall d,w2n op=(if d:bool then 245 else 240) ->forall z,Yi9z a z ev rec(if d then 245 else 240) ->u=set_locals(locals a)z ->YiD3 a u ev rec).
{ intros d Op z(e&value&t&h&last&Handler&Ea&Hrun&Ez&AtH&Ih&Rlast&Et)Exit.
assert(Decl:Yh(Yax(if d then 245 else 240))=YfF d)by(destruct d;reflexivity).
rewrite Decl in Handler,AtH.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
pose proof(proj2(proj1(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea))h AtH)as(SeedN&Fits).
destruct(Yi8v input ctxt s0 k lower a u h last a ev rec _ D U P Site Reach Body Low Fr Gap SeedN Ih Rlast)as(w&mid&Sc&Iw&Call&Last).
pose proof(proj2(proj2(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea))h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiAT a u anchor ->Ywk w anchor).
{ intros anchor Seed.
assert(Final:Yl u=Yl last)by(rewrite Exit;change(Yl z=Yl last);now rewrite Ez).
pose proof(Seed d e h ev rec w last Handler Ea AtH Ih Sc Rlast Final)as Contract.
exact(YiAS anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Bad;discriminate Bad|];refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj Iw(conj(Fits w Sc)(conj Index(conj Row(conj _(conj Call _))))))).
{ exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
rewrite Exit;change(Yl z=Yl mid);now rewrite Ez,Et. }
destruct Eop as[E|E].
- assert(Fa:eval a Yar=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiA0 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start false E z Hit Exit))].
- assert(Fa:eval a Yar=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(YiA1 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe)))Body)as[Ok|(z&Hit&Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start true E z Hit Exit))].
Qed.
End QcOU.
Module QcOV.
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
Import QZZ QrA QZ QU QWZ QaF Qao QGa QaU QSL Qbm Qtp Qqf QQ Qbd Qac Qai QJ Qab QtP QcOP QX5 QN QG QkI Qri.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiD7 input ctxt s0 k lower(a u e t:S)d ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YJH d e ev rec ->evaluate(YfF d,e)=(r,t) ->Yah r ->YiCj e e ev rec t \/ ((exists v,r=Some(panSem.Return v)) /\YiCz d e t ev rec(Some(panSem.Return(ValWord(n2w 1))))).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRe e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as((B&Pl&_) &Ptr);exact(conj(conj B Pl)Ptr). }
set(en:=set_locals ls(dec_clock caller))in*.
pose proof(fun result=>YiD0 input ctxt s0 k lower a u e en mid d ev rec result D U P Site Handler At Body Low Me Fe Gap Ctx)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(B&Ptr)|(Bad&_)];[|discriminate Bad].
left;split;[exact(YhE e mid t ev rec Back B)|].
unfold Yj;rewrite(f_equal memory Back:memory t=memory mid);exact Ptr.
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWZ.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(Eq&h&z&v&last&Visit&Hbank&Zframe&Rest&Reach&W&Test&Exit)].
+left;pose proof(YhE e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
split.
*apply(YhE e w t ev rec Back).
split;[exact(YOh post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)|].
exact(proj2(Ys7 _ post w ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)Tail Go)).
*destruct(Y8N post ev rec Fe Gap(proj1 Bp))as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(Yf8X _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact Ptr.
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t post w _ Hs Tail)as(ret& ->).
right;split;[exists ret;reflexivity|].
split;[reflexivity|];exists h,z,v,last.
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QGa.started_skip post w ret Hs Tail);exact F. }
exact(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj W(conj Test(eq_trans Final Exit)))))))).
Qed.
End QcOV.
Module QcOW.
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
Import QZ QT QU QbFB QfX QbZ QaF Qao QfE Qah QQ Qbd Qac Qai QaA QJ Qab Qaj QcOV QtP QX5 QgM QN QG Qap Qf0 Qri.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiD8 input ctxt s0 k lower(a u:S)op ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=240 \/op=245) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec -> (forall(d:bool)h,op=(if d then 245 else 240) ->reached Yz a(YfF d)h ->Yl h=Yl a ->YJH d h ev rec/\ (YiCz d h u ev rec(Some(panSem.Return(ValWord(n2w 1)))) ->Yj u ev 112=Yj h ev 112)) ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfF d)by(rewrite Kind;destruct d;reflexivity).
pose proof(Yix Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(Y8N a ev rec Fe Gap Sx)as(_&Hand&_).
destruct(YaD YF Yz a)as(kk&W).
destruct(YgS a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfXi _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(Ctx&Normal).
assert(Back:Yl(set_locals(locals a)z)=Yl t')by exact HEnd.
assert(Slot:Yj h ev 112=Yj a ev 112)by(unfold Yj;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
destruct(YiD7 input ctxt s0 k lower a _ h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap Ctx HRun Logic.I)as[(_&Eq)|(_&Live)].
+unfold Yj;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t');exact Eq.
+apply Normal.
destruct Live as(Ret&b&y&w&last&At&Bh&Ez&Hit&Bw&Start&Test&End).
split;[exact Ret|];exists b,y,w,last.
exact(conj At(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(YfXj _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiD7 input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)as[(((St&_) &_) &Keep)|((v&Bad) &_)];[|discriminate Bad].
assert(Slot:Yj z ev 112=Yj a ev 112).
{ unfold Yj in Keep|-*;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),Keep,(f_equal(@memory 64 _)En:memory h=memory a);reflexivity. }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
pose proof(YI _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOW.
Module QcOX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfE QlR QT QU Qam QDp QAI QJ Qab QN Qa1 QIb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiD9(s t:S)ret parent prev msg:YYQ s parent prev msg(n2w 2) ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists en last z,reached(Yh guestFn_start_child)s Yfw en/\ YYQ en parent prev msg(n2w 2) /\evaluate(Yfw,en)=(Some(panSem.Return ret),last) /\ Yl t=Yl last/\ reached(Yh guestFn_start_child)s YgJ(Yi0 s) /\ evaluate(YgJ,Yi0 s)=(None,z) /\en=z/\Y9s s en.
Proof.
intros Bind Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in Body end.
assert(B:YYQ u parent prev msg(n2w 2)).
{ destruct Bind as(C&Ev&Rec&Msg&Kind);unfold YYQ,u,Ya;cbn[set_var set_locals code globals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct start_setup_checked as(A&N).
destruct(Yd9r _ _ _ _ _ _ _ _ _ A B Body)as(u1&Step1&B1&T1).
destruct(YNV _ _ _ _ _ _ _ T1)as(Guard&T2).
destruct(Yd9r _ _ _ _ _ _ _ _ _ N B1 T2)as(en&Step3&B3&T3).
exists en,z,u1;split.
2:{ refine(conj B3(conj T3(conj eq_refl(conj _(conj Step1 _))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run].
- change(evaluate(panLang.Skip,u1)=(None,en))in Step3;rewrite evaluate_eqn in Step3;injection Step3 as<-.
split;[reflexivity|].
change(evaluate(YgJ,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,u1))in Step1.
apply Ygfm;[exact(proj2(proj2(proj2(proj2 Bind))))|].
rewrite evaluate_eqn in Step1;cbn[YgJ Yh guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,(proj2(proj2(proj2(proj2 Bind))))in Step1;exact Step1. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Step1)]|apply(seq_right_run _ _ u1 u1);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;change(evaluate(panLang.Skip,u1)=(None,u1));rewrite evaluate_eqn;reflexivity]|exact(seq_right_run _ _ _ _ Step3)].
Qed.
End QcOX.
Module QcOY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfR QlR Qhg QT QU QE8 QcLc Qyq QbZ QcOX QDp Qya QAI QJ Qab Qbl QY QN QIb QcN6 QdU QgW Qb3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDA(s t:S)ev rec:code s=Yi ->Yi9B s ->YaB s ev rec ->evaluate(Yio,s)=(None,t) ->exists msg en z caller last rv,(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\ Yi9B en/\Ya en(strlit "kind")(n2w 2) /\ (forall key,key=strlit "cm" \/List.In key YfT ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\ reached Yio s YgJ en/\Yl en=Yl s/\ evaluate(YgJ,en)=(None,z) /\caller=z/\ reached Yio s Yfw caller/\YYQ caller ev rec msg(n2w 2) /\ evaluate(Yfw,caller)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\YiX caller(strlit "csnap"::YfT).
Proof.
intros C(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&From&Read&Ms&Fs&Room&Sp&Fp) ((Ev&Rec&_) &_)Run.
destruct(Ydi s t None _ _ Run)as(p&ls&rt&rv&fin&Entry&Body&Exit&_).
assert(At:reached Yio s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs&A&L&_).
pose proof(Yb6E s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)QbfR.create_args=Some vs)in A.
cbn[QbfR.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(Yh guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Bind:YYQ entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(YiD9 entry fin rv ev rec m Bind Body)as(caller&last&z&Hit&B&RunO&End&Pre&RunP&Data&Snap&Names).
assert(Keys:YiX caller(strlit "csnap"::YfT)).
{ intros key[<-|In];[exact Snap|].
destruct(Sc key In)as(w&H);exists w;unfold Ya;rewrite Names by auto;exact H. }
exists m,(Yi0 entry),z,caller,last,rv.
split.
{ intros key[-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(YoA s(Yi0 entry)bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts&Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(Ycf s(Yi0 entry)_ _ _ _ _ _(Ya3 s(Yi0 entry)bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(reached_trans _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data(conj(reached_trans _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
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
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import QgW Qb3 QZ QE8 QcN6 Qab QcNV QBa QN.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiDB(s en:S)anchor:Yl en=Yl s ->Yi9B en ->Ywk s anchor ->Ywk en anchor.
Proof.
intros Frame(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&sp&fp&_&_&_&Cm&_&_&_&_&Ms&Fs&Room&Sp&Fp) (bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&cm&ca&sender&_&_&T&J&Floor&_&Addr&New&Sent&Read&_&_&_&Ptr&_).
pose proof(f_equal globals Frame:globals en=globals s)as G.
pose proof(f_equal memory Frame:memory en=memory s)as W.
rewrite<-G,Sp in Ptr;injection Ptr as<-.
destruct(YoA s en bs pl rows n bo arr tx log builder anchor fence first ca Frame T New)as(Te&Ke).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Te(conj _(conj Floor(conj Cm(conj _(conj Ke(conj _(conj _(conj Ms(conj Fs(conj Room(conj Sp Fp)))))))))))).
- now rewrite G.
- unfold Yj;rewrite W;exact Addr.
- unfold Yj;rewrite W;exact Sent.
- destruct Read as[Sep|R];[now left|right].
exact(Ycf s en _ _ _ _ _ _(Ya3 s en bs tx anchor fence first Frame)R).
Qed.
End QcOZ.
Module QcOa.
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
Import Qbfh Qbfe Qhg QT QU QE8 QcOU QaF Qao Qah Qkt Qtp QQ QcOY Qac Qai QAI QJ Qab QY QN QG QIb Qas QAB Qyq QcN6 QB8 QBa QcNW QcOZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiDC(a caller:S) :=exists b w,reached Yz a(nonce_tail false)b/\reached Yz a Yio w/\ FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr") /\ FLOOKUP(globals w)(strlit "frame_mem_ptr")=FLOOKUP(locals w)(strlit "child_mem_mark") /\ (forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals w)key).
Import QZ.
Definition YiDD(track:bool) (watch:option(word 64)) (a u:S)ev rec:=exists msg caller last rv,YiD1 watch a caller/\(track=true ->Yj caller ev 112=Yj a ev 112) /\ reached Yz a Yfw caller/\YYQ caller ev rec msg(n2w 2) /\ YiDC a caller/\(forall anchor,YiAT a u anchor ->Ywk caller anchor) /\ Yi9B caller/\Y7 caller/\qbb a ev rec caller/\YiV caller ev/\ evaluate(Yfw,caller)=(Some(panSem.Return rv),last) /\Yl u=Yl last/\ exists entry opened frame ready,reached Yz a(Yh guestFn_frame_open)entry/\ Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yl entry=Yl caller/\ evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\ reached Yz a Ynp ready/\Yl ready=Yl opened/\ YiX ready(strlit "csnap"::YfT) /\locals ready=locals caller/\ evaluate(Ynp,ready)=(Some(panSem.Return rv),last).
Definition YiDE:=YiDD false None.
Theorem YiDF track watch input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YiD2 track watch a u ev rec ->YiDD track watch a u ev rec.
Proof.
intros D start U P Root DRun Cut Fe Gap(w&mid&Tracked&Slot&Rd&Iw&Fits&Index&Tagged& (b&Rb&Fb) &Call&End).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDA w mid ev rec(proj1 Mw)Index(proj1(proj1 Iw))Call)as(msg&en&z&caller&last&rv&Same&Seed&Kind0&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
subst z.
assert(Fit:YiV en ev)by(change(YiV(Yl en)ev);rewrite Frame;exact Fits).
destruct(proj1(YiAM en)Seed)as(orig&Initial).
pose proof(YiAO orig input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit Initial Kind0 Names(YhE a w en ev rec Frame Iw)Pre Fit)as(ForOrig&Room&_).
pose proof(proj2(YiAM caller)(ex_intro _ orig ForOrig))as Launch.
assert(Base:Yi4F en).
{ destruct Seed as(bs&pl&rows&n&bo&arr&tx&log&builder&m&fence&first&cm&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,m,fence,first,cm,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind0(conj Cell K)))))). }
pose proof(Yi4G input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Base(YhE a w en ev rec Frame Iw)Pre)as(Iz&Keep).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite DRun).
assert(Origin:YiDC a caller).
{ exists b,w;refine(conj Rb(conj Rd(conj Fb(conj _ Same)))).
destruct Index as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&fp&_&_&_&_&_&_&_&_&_&Fp&_&_&FpG).
rewrite FpG,Fp;reflexivity. }
assert(AtCaller:forall anchor,YiAT a u anchor ->Ywk caller anchor).
{ intros anchor H.
pose proof(YiDB w en anchor Frame Seed(Tagged anchor H))as StartRows.
exact(proj1(YiAO anchor input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit StartRows Kind0 Names(YhE a w en ev rec Frame Iw)Pre Fit)). }
exists msg,caller,last,rv;split.
{ intros anchor Pick.
destruct(Tracked anchor Pick)as(Row&Saved).
pose proof(YiDB w en anchor Frame Seed Row)as StartRows.
destruct(YiAO anchor input ctxt s0 k lower a u en caller a ev rec D U P Root(reached_trans _ _ _ _ _ _ Rd R)DRun Cut Fe Gap(path_mapped _ _ _ _ Mw R)Visit StartRows Kind0 Names(YhE a w en ev rec Frame Iw)Pre Fit)as(Final&_&WordKeep).
split;[exact Final|rewrite WordKeep;unfold Yj;rewrite(f_equal memory Frame:memory en=memory w);exact Saved]. }
split.
{ intro Yes;rewrite Keep;change(Yj(Yl en)ev 112=Yj a ev 112);rewrite Frame;exact(Slot Yes). }
refine(conj Visit(conj Bind(conj Origin(conj AtCaller(conj Launch(conj(YZj input ctxt s0 k lower _ a caller D U P Root Visit Time) (conj Iz(conj Room(conj RunO(conj(eq_trans End Exit)_)))))))))).
destruct Bind as(C&_&_&Cm&Kind).
destruct(Ygge _ _ _ _ _ _ C Cm Kind Visit RunO)as(entry&opened&frame&ready&Ro&Msg&K&F&E&Rr&Fr&L&Rest).
exists entry,opened,frame,ready.
refine(conj Ro(conj Msg(conj K(conj F(conj E(conj Rr(conj Fr(conj _(conj L Rest))))))))).
unfold YiX,Ya;rewrite L;exact Keys.
Qed.
Definition YiDG:=YiDF false None.
End QcOa.
Module QcOb.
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
Import Qbtd QZ Qhg QT Qa2 QU Qc1 QaF Qao Qkt QQ Qac QAI QJ Qab Qaj Qnb QcOa QN QkG QIb Qas QcN6 QB8 QBa QcNW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QZ QcOU.
Definition YiDH(track:bool) (watch:option(word 64)) (a u:S)ev rec:=exists msg caller last rv,YiD1 watch a caller/\(track=true ->Yj caller ev 112=Yj a ev 112) /\ reached Yz a Yfw caller/\YYQ caller ev rec msg(n2w 2) /\ YiDC a caller/\(forall anchor,YiAT a u anchor ->Ywk caller anchor) /\ Yi9B caller/\Y7 caller/\qbb a ev rec caller/\YiV caller ev/\ evaluate(Yfw,caller)=(Some(panSem.Return rv),last) /\Yl u=Yl last/\ exists entry opened frame ready,reached Yz a(Yh guestFn_frame_open)entry/\ Ya entry(strlit "msg")msg/\Ya entry(strlit "kind")(n2w 2) /\Yl entry=Yl caller/\ evaluate(Yh guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\ reached Yz a Ynp ready/\Yl ready=Yl opened/\ YiX ready(strlit "csnap"::YfT) /\locals ready=locals caller/\ evaluate(Ynp,ready)=(Some(panSem.Return rv),last) /\ exists sp child cr mark mark2 entry0 final out,FLOOKUP(globals caller)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec/\ frame=ValWord child/\YH child/\w2n child+280<=w2n sp/\ FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr) /\ Ya ready(strlit "child_mark")mark/\Ya ready(strlit "child_mem_mark")mark2/\ reached Yz a(Yh guestFn_frame_start)entry0/\mapped entry0/\ globals entry0=globals opened/\(forall addr,~YJ4 cr addr ->memory entry0 addr=memory opened addr) /\ Yjd entry0 cr ev rec(n2w 2)msg/\ Yj entry0 cr 48=panSem.Word mark/\Yj entry0 cr 56=panSem.Word mark2/\ evaluate(Yh guestFn_frame_start,entry0)=(Some(panSem.Return out),final) /\ Yx u=Yx final.
Theorem YiDI track watch(a u:S)ev rec:mapped a ->YH ev ->w2n rec+104<=w2n ev ->YiDD track watch a u ev rec ->YiDH track watch a u ev rec.
Proof.
intros Ma Fe Gap(msg&caller&last&rv&Tracked&Slot&Visit&Bind&Origin&Tagged&Launch&Arena&Q&Room&Run&Exit&en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed).
exists msg,caller,last,rv;split;[exact Tracked|];split;[exact Slot|];refine(conj Visit(conj Bind(conj Origin(conj Tagged(conj Launch(conj Arena(conj Q(conj Room(conj Run(conj Exit _)))))))))).
exists en,opened,frame,ready;refine(conj Ro(conj M(conj K(conj F(conj Open(conj After(conj AF(conj Scalars(conj L(conj Resumed _)))))))))).
destruct Bind as(C&Ev&Prev&_).
destruct Arena as(hp&fp&sp& (_&Fe0&Se0) &_&_&Floor&Low&_).
destruct(Yfo caller ev rec(proj1(proj1 Q)))as(top&H&_&Le).
rewrite Se0 in H;injection H as<-.
pose proof(f_equal globals F:globals en=globals caller)as G.
rewrite<-G in Ev,Prev,Fe0,Se0.
pose proof(path_mapped _ _ _ _ Ma Ro)as Me.
destruct(Y7x en opened ev fp sp frame(proj1 Me)Ev Fe0 Se0 Floor Low ltac:(lia)Fe Open)as(child& -> &Fr&End&_).
destruct(Y5h en opened ev rec(n2w 2)msg _(proj1 Me)Ev Prev K M Open)as(c&cr& [= <-] &_&Cur&OldLink).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Lready:Yjd ready cr ev rec(n2w 2)msg)by(change(Yjd(Yl ready)cr ev rec(n2w 2)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark&W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2&W2).
destruct(Yh98 Yz a ready last cr ev rec(n2w 2)msg mark mark2 rv After(path_mapped _ _ _ _ Ma After)CurR Lready W1 W2 Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Keep&Link&A&B&Body&Fin).
exists sp,child,cr,mark,mark2,entry,final,out.
rewrite G in Se0.
refine(conj Se0(conj Le(conj eq_refl(conj Fr(conj End(conj Cur(conj W1(conj W2(conj LocalStart(conj Men _)))))))))).
refine(conj _(conj _(conj Link(conj A(conj B(conj Body _)))))).
- rewrite Ge;exact(f_equal globals AF).
- intros addr Away;rewrite Keep by assumption;rewrite(f_equal memory AF:memory ready=memory opened);reflexivity.
- change(Yx(Yl u)=Yx final);rewrite Exit;exact Fin.
Qed.
Definition YiDJ:=YiDI false None.
End QcOb.
Module QcOc.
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
Import QcNU QgW Qbg8 QdU QE2 QZ QU Qvg QcN6 QN Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDK(s en:S)msg hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") -> (forall off,off<=168 ->Yj en msg off=Yj s msg off) ->Ya s(strlit "cm")msg ->Yi9B s ->Yghp en msg/\exists key,YiAG en msg key.
Proof.
intros Frame J Cells Cm(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&m&recipient&sender&sp&fp& (R&Ix&Fld&Links) &Log&Mark&Name&Recv&B&Send&A&_).
unfold Ya in Cm,Name;rewrite Cm in Name;injection Name as<-.
pose proof(Ysn s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Ycf s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxq s en bs tx anchor fence first hp hp Frame X Y)). }
split.
2:{ exists recipient;split;[rewrite Cells by lia;exact Recv|].
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender.
split;[exact Tables|split;[now rewrite J|split;[exact Mark|split;[rewrite Cells by lia;exact Send|split;[exact(Lift sender A)|]]]]].
refine(Ycf s en _ _ _ _ _ _ _ B).
intros X Y;exact(proj1(Yxq s en bs tx anchor fence first hp hp Frame X Y)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact Tables|].
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj(Lift sender A) (Lift recipient(or_intror B)))))).
Qed.
End QcOc.
Module QcOd.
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
Import Qc18 Qc0r QAB Qc12 QZ QU Qyq QaF Qaa Qao QaG QbI QAI QJ QaW Qab Qbv QcOa QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDL(start d t s last:S)ev(rec:word 64)child cr sp fp rv lower:reached QG.entry_call start Yz d ->evaluate(Yz,d)=(None,t) ->lower<=clock t ->reached Yz d Yfw s ->evaluate(Yfw,s)=(Some(panSem.Return rv),last) ->Yl t=Yl last ->YiDC d s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->Yj t cr 48=panSem.Word sp ->Yj t cr 56=panSem.Word fp -> (forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YhMP t child cr ->YhMh start d t ev lower.
Proof.
intros Root Run Time Visit Call Exit(b&w&Rb&Rw&Fbw&W&Names)Fr Gap(p&Ptr&Base&Len&Fit)Fp Sm Fm Cur S48 S56 Upper Ready _ r Cr.
rewrite Cur in Cr;injection Cr as<-.
unfold Ya in Sm,Fm.
rewrite Names in Sm,Fm by auto.
rewrite Fm in W;rewrite W in Fbw;rewrite Fp in Ptr;injection Ptr as<-.
assert(Cut:forall q y,reached Yz d q y ->clock t<=clock y).
{ intros q y Hit;pose proof(YaP _ _ _ _ Hit)as L;rewrite Run in L.
destruct(evaluate(q,y))as[o v]eqn:E;exact(N.le_trans _ _ _ L(evaluate_clock _ _ _ _ E)). }
split.
- exists(nonce_tail false),b,Yfw,s,last,rv.
pose proof(YaP _ _ _ _ Visit)as TL;rewrite Run,Call in TL.
refine(conj(or_intror eq_refl)(conj Rb(conj(N.le_trans _ _ _ Time(Cut _ _ Rb)) (conj(or_intror eq_refl)(conj Visit(conj Call(conj(N.le_trans _ _ _ Time TL)(conj(f_equal globals Exit:globals t=globals last)_)))))))).
assert(Mark:Y8(memory t)cr 56=fp)by(change(theWord(Yj t cr 56)=fp);now rewrite S56).
rewrite Mark;split;[exact Fbw|split;[exact Fp|]].
assert(Fields:forall i,i<=40 ->Y8(memory t)ev i=Y8(memory s)ev i).
{ intros i Bound;unfold Y8;rewrite Upper;[reflexivity|].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YhM3;rewrite !Fields by lia;auto.
- split.
+refine(YhMg start d t t cr _ _ _(reached_root _ _)Run eq_refl _).
exists sp,fp;split;[exact S48|split;[exact S56|]].
exists Yio,w,YfxB;refine(conj(reached_trans _ _ _ _ _ _ Root Rw)(conj _(conj(Cut _ _ Rw)(conj Sm Fm)))).
split;reflexivity.
+intros c A;pose proof(proj1(proj1 Ready))as B;unfold YE in A,B;rewrite B in A;now injection A as<-.
Qed.
End QcOd.
Module QcOe.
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
Import QMf Qc1d Qbg9 Qbg8 QZ QT Qag Qa2 QU QcOc Qgi Qhv Qcq Qc1 QaF Qaa Qaid QbL Qao Qjt Qbj QaG QbI Qah QbK Qkt QQ QbO Qjq QgE Qx2 QpT Qac Qai QAI QJ Qps QcOb Qjm Qk6 QY QN QG QdY Qxp Qae Qas QgW QcOd Qc12 Qc18 Qab QB8 QcNX QcNU QcNV QBa QcNW Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDM track watch input ctxt s0 k lower(d t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz d ->mapped d ->YH ev ->w2n rec+104<=w2n ev ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Yz,d)=(None,t) ->YiDH track watch d t ev rec -> (track=true ->Yj t ev 112=Yj d ev 112) /\ (forall anchor,watch=Some anchor ->Yj t anchor 32=Yj d anchor 32) /\ YhMh(set_clock k s0)d t ev lower/\Yd9 d t ev rec/\ (exists caller,reached Yz d Yfw caller/\qbb d ev rec caller/\YiV caller ev/\ (forall i,i<280 ->Yj t ev i=Yj caller ev i)) /\ YiAV d t/\exists child cr msg,YE t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\w2n cr+104<=w2n child/\w2n child+280<=w2n rec/\ Yjd t cr ev rec(n2w 2)msg/\Yad t child.
Proof.
intros D Root Md Fr0 Gap0 U Pairs Time Run(msg&s&last&rv&Tracked&Slot&Visit& (Cs&Ev&Old&Cm&_) &Origin&Tagged&Launch&Arena&Q&Fits&Call&Exit&en&opened&frame&ready&Ro&M&K&F&Open&After&AF&Scalars&L&Resumed&sp&child&cr&mark&mark2&entry&final&out&Sp&Le& -> &Fr&End&Cur&W1&W2&LocalStart&Men&Gentry&Keep&Link&Cell48&Cell56&Body&Final).
pose proof(path_mapped _ _ _ _ Md Visit)as Ms.
pose proof(path_mapped _ _ _ _ Md Ro)as Me.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&m&_&_&top&_&_&_&_&Name&_&_&_&_&_&_&Size&Sc&_).
unfold Ya in Name;rewrite Cm in Name;injection Name as<-.
rewrite Sp in Sc;injection Sc as ->.
destruct Arena as(hp&fp&st& (Hp&Fp&St) &Ord).
rewrite Sp in St;injection St as<-.
pose proof Ord as(_&Limit&Floor&Low&_).
pose proof(f_equal globals F:globals en=globals s)as Gen.
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen;auto).
pose proof P as(_&Fe&Se).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt top);lia).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite Gen).
assert(Cont:Yq0 en)by(exists rec;now rewrite Gen).
assert(Em:empty_word en).
{ destruct Q as((((_&_&Emp&_) &_) &_) &_);unfold empty_word;rewrite Gen;exact Emp. }
pose proof(YHr en opened ev msg fp msg _(ValWord child)Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)Open)as CodeRoom.
pose proof(YHW en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVx en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr0& [= <-] &Act&Cur0&Bottom&Gap&Placed&_).
rewrite Cur in Cur0;injection Cur0 as<-.
destruct(YVa en opened ev(n2w 2)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom(Ybs en msg 40)(Ybs en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YWT en opened ev(n2w 2)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[reflexivity|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal memory F:memory en=memory s);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj s msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Ev':YE entry child)by(unfold YE;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(Registered:forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
{ intros key In.
pose proof(proj1(forallb_forall _ _)opening_registered key In)as Qr;apply andb_true_iff in Qr as[C H].
rewrite Gentry,(Yap key _ C(Yh guestFn_frame_open,en) (proj1 Me)H _ _ Open);exact(f_equal(fun g=>FLOOKUP g key)Gen). }
assert(TableFrame:table_heap_frame s entry hp hp).
{ constructor.
*exact Hp.
*unfold Yn;rewrite Gentry;exact Ho.
*exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
*exact(conj(N.le_refl _)Limit).
*exact(Registered _(or_intror(or_introl eq_refl))).
*exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
*now rewrite(proj2 Men),(proj2 Ms).
*rewrite(reached_byte_order _ _ _ _ LocalStart),(reached_byte_order _ _ _ _ Visit);reflexivity.
*intros a Small;rewrite Keep,(Heap a ltac:(lia)),(f_equal memory F:memory en=memory s);[reflexivity|].
intros(i&I& ->);rewrite Yo in Small by lia;lia. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal")).
{ assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbP _ _(YbL _ 10)_ Check en opened _(proj1 Me)Open),Gen;reflexivity. }
pose proof(YiDK s entry msg hp TableFrame Journal(fun i I=>Fields i ltac:(lia))Cm Launch)as Seeds.
destruct Seeds as(Rows&key&Seed).
assert(Paid:Yzn entry child cr msg).
{ split;[exact Rows|]. split.
2:{ destruct(YfR5 en opened ev(n2w 2)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuq opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbV4 en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open)as(ch&cr0&base0& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Yghu input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Paid Body)as(Ef&CurF&Watch&_&Pointer).
assert(Upper:forall a,w2n rec<=w2n a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal fst Final:memory t=memory final),Watch;[apply HighCell;lia|].
split;[right;lia|intro Bad;subst a;rewrite Yo in H by lia;lia]. }
pose proof(proj1(proj2 Fr0))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
{ intro Yes;unfold Yj;rewrite Upper by(rewrite Off by lia;lia);exact(Slot Yes). }
assert(Posted:forall anchor,Ywk s anchor -> (exists bs tx fence first,Yci t bs tx anchor fence first key) /\Yj t anchor 32=Yj s anchor 32).
{ intros anchor AtLaunch.
pose proof(YiAL s msg anchor Cm AtLaunch)as StartRows.
pose proof(YiAI s entry msg anchor hp TableFrame Journal(fun i I=>Fields i ltac:(lia))StartRows)as RowsAtEntry.
pose proof(YiAJ input ctxt s0 k lower d t entry final child cr msg key out anchor D U Pairs Root Run Time LocalStart Ev' Cur' Fr Bottom Gap Ptr(proj1(proj2 Paid)) (proj2(proj2 Paid))RowsAtEntry(proj1 Seed)Body Final)as(Key&WordKeep).
split;[exact Key|exact(eq_trans WordKeep(YiAK s entry msg anchor hp TableFrame StartRows))]. }
split.
{ intros anchor Pick;destruct(Tracked anchor Pick)as(Row&Saved).
exact(eq_trans(proj2(Posted anchor Row))Saved). }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YhMS input ctxt s0 k lower en opened entry final ev(n2w 2)msg fp msg _ child cr out D Init(reached_trans _ _ _ _ _ _ Root Ro)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Gentry Keep(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr(or_intror Paid)U Pairs(N.le_trans _ _ _ Time Cl)Body)as Bank.
unfold Ya in W1,W2;rewrite L in W1,W2.
pose proof Launch as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&saved&_&_&_&_&_&_&_&_&_&Mk&_&_&Fm).
unfold Ya in Mk;rewrite W2 in Mk;injection Mk as<-.
refine(YiDL _ d t s last ev rec child cr mark mark2 rv lower Root Run Time Visit Call Exit Origin Fr0 Gap0(proj2 Q)Fm W1 W2 _ _ _ Upper(YhMR final t child cr Final Bank)).
- rewrite(f_equal snd Final:globals t=globals final);exact CurF.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y6W child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell48.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y6W child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia)));exact Cell56. }
split.
{ intros a H;rewrite Upper;[exact(proj2(proj1 Q)a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Off by lia;lia|lia]. }
split.
{ exists s;refine(conj Visit(conj Q(conj Fits _)));intros i I;apply Upper;rewrite Off by lia;lia. }
split.
{ exists child,cr,msg,key.
split;[unfold YE;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split.
{ unfold Yj;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y6W child cr cr 16 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj1(proj2(proj2 Link))). }
split.
{ change(Yj t child 112=panSem.Word msg).
unfold Yj;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
assert(High:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite Yo by lia;lia).
split.
- unfold Yj;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y6W child cr cr 40 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(proj2(proj2(proj2 Link))).
- split.
+unfold Yj;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact(proj1 Seed)|].
split;[now right|intro Bad;rewrite Bad,Yo in High by lia;lia].
+split;[exact High|].
intros anchor Site.
exact(proj1(Posted anchor(Tagged anchor Site))). }
exists child,cr,msg.
split;[unfold YE;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i I Ne;unfold Yj;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(Y6W child cr cr i Gap(or_introl eq_refl)I Ne)). }
unfold Yjd;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by lia;lia.
- destruct(YdZ9 en opened ev(n2w 2)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
assert(Buf:Yad entry child).
{ refine(Yjm opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold Ynv in I;apply Above;rewrite Yo by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))as Emp.
refine(Yed final t child Final _).
assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(proj2(proj2(YhNR input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body))Body Buf))).
Qed.
End QcOe.
Module QcOf.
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
Import QcLP Qbw Qlt QbcE QHE QVL QgW QxL QJb QdU Qb3 QeB QT QU QcLe QkL QcMl QcNC QcN9 QcMh QcMq Qb3d Qan QaF Qaa Qao QaG Qvg Qgy Qtj QQ QbO Qa9 Qbd Qac QyU Q0p Qai QJ QcNW QY QN Qdm QG Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi dispatcher guestAst.
Import extra.
Import ListNotations.
Definition YiDN msg(d s:S):=exists bs pl rows n bo arr tx log builder fence first ca sender ev sp,w2n YG<=w2n bs/\Yd2 s bs pl rows n bo arr tx log builder msg fence first/\ Yci s bs tx msg fence first ca/\Ya s(strlit "contract_address")ca/\ Yal bs tx/\YH ev/\YE s ev/\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\ Ybw s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).
Lemma YiDO msg(d s t:S)ev:YiDN msg d s ->YE s ev ->gas_step s t ev ->Y1j s t ->YiDN msg d t.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J)Act(G&D&B&W)Names.
unfold YE in Act,Ev;rewrite Act in Ev;injection Ev as<-.
assert(Outer:Yi59 s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yo in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YCY s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(YTI s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first s t(conj Act Ix)(proj1(proj2(proj2 Outer)))ltac:(rewrite G;reflexivity)D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold Ya;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+unfold YE;rewrite G;exact Act.
+rewrite G;exact Sp.
+unfold Ya;rewrite Names by(right;reflexivity);exact Sender.
+exact(Ymg bs tx msg fence first s t sender Pass Key).
+pose proof(proj1 I)as(hp&old&fresh&warm&Ptr&Align&Lim&_).
destruct I as(R&Reads&Fields&Links).
refine(Ysn s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold Yn;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply(proj2(proj2(proj2 Outer)));left.
assert(H:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
Lemma YiDP msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiDN msg d s ->QJ.entry_call s(strlit "is_account_alive")QVL.YoW b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->YiDN msg d(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4P input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created)Addr)as(Post&Pass&Scratch).
pose proof(Ycf en z bs tx msg fence first ca Pass(Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(YfE z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post) (conj(Ycf z q bs tx msg fence first ca(Ya3 z q _ _ _ _ _ eq_refl)Cz) (conj _(conj Order(conj Fr(conj _(conj(Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(YE z ev);unfold YE.
rewrite(Y7K en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(Ymg bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(Ya3 z q _ _ _ _ _ eq_refl X(Pass X(Ya3 s en _ _ _ _ _ eq_refl X R))).
- refine(Yeg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(Yi9N input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Ycf s en bs tx msg fence first ca(Ya3 s en _ _ _ _ _ eq_refl)Created)Addr(Yeg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
Lemma YiDQ msg input ctxt s0 k lower(d s z:S)b ls rt val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->mapped s ->YiDN msg d s ->QJ.entry_call s(strlit "account_deployable")QVL.YoW b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->exists child,YIZ(set_var(strlit "deployable")val(set_locals(locals s)z))child msg.
Proof.
intros D start U P At M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&Floor&Ix&Created&K&Order&Fr&Ev&Sp&Low&Sender&Key&I&J) (vs&Args&Look&_)Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya3 s en bs tx msg fence first eq_refl)as Enter.
destruct(Yi8X input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Ycf s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az&Post&Move).
pose proof(Yi9H input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Ev Sp Low Floor Order Addr(Ycf s en bs tx msg fence first ca Enter Created) (YfE s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (Yeg s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qlt.Yfk s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y&Ry&Keep).
exists Y;exact(conj(Ya3 z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(Yeg z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj(eq_trans Jz J)(conj Floor(conj _(YTI s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(Ymg bs tx msg fence first s q sender MoveQ Key).
- unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.
Theorem YiDR msg input ctxt s0 k lower(a u en t:S)branch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->reached YbT en branch t ->(branch=gc_col \/branch=Yc4) -> (forall w s,reached YbT en Yhq w ->evaluate(Yuy,w)=(None,s) ->YiDN msg a s) ->exists child,YIZ t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(Yi8S en t branch(proj1 M)At Arms)as(w&Enter&Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite YgXz,YgY3 in E,Path.
destruct(Qb3d.path_seq _ _ _ _ _ _ Path eq_refl)as(s&Warm&Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(YI _ _ _ _ Warm Mw)as Ms.
destruct(Ye3X _ _ _ _ _ _ _ Tail)as(b&ls&rt&v&z&Call&Body&Sh&Ty&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(YiDP msg input ctxt s0 k lower a s z b ls rt v D U P(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in*.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(YI _ _ _ _ Body Ms).
pose proof Post as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&ev&sp&_&_&_&_&_&_&Active&_).
destruct(Yi8g ev q t Mq Active Rest)as(x&Reach&Gas&Names&PathX).
pose proof(YiDO msg a q x ev Post Active Gas Names)as X.
unfold YG7 in PathX,Reach.
destruct(Ye3X _ _ _ _ _ _ _ PathX)as(p&l&ty&val&last&Inp&Check&Shape&Ty2&End).
pose proof(Qb3d.YUh _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Q Reach) (continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(YiDQ msg input ctxt s0 k lower a x last p l ty val D U P(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach)X Inp Check ltac:(lia)_).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After(proj1 journal_globals_fixed)).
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
Import QjC Qbw QY8 QVL QgW QUl QbeB QbgH QdU Qb3 Qku QZ QT QU QkL QcM2 Q4Z QFk QcNE QcM0 QcMi QcMb Qyq QcLl QcMc Q74 Qla Qlf Qan Qcq QaF Qaa Qao QSf QFv QaG Qah Qvg Qgy Qkt Qtj QsJ QQ QbO Qa9 Qac QyU QVb QT5 Q0p Qai Qbn QJ Qab Qaj QcNW QcOf Qbv QY QN Qdm QG Qae Qbs Qri Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YiDS msg(a s:S)ev:=exists bs pl rows n bo arr tx log builder fence first ca,YH ev/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yj s ev 168=Yj s msg 152/\Ykv s msg 152/\ Ya s(strlit "contract_address")ca/\Yci s bs tx msg fence first ca/\ Yd2 s bs pl rows n bo arr tx log builder msg fence first/\w2n YG<=w2n bs/\Yal bs tx/\ exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp/\ Ya s(strlit "sender_address")sender/\Ycv bs tx msg fence first s sender/\ Ybw s bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Lemma YiDT msg(a s t:S)ev:mapped s ->YiDS msg a s ev ->evaluate(Yuy,s)=(None,t) ->YiDN msg a t.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&Fields&J)Run.
destruct(Y9u s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)as(Names&KeyT&It&Move).
destruct(Yi4c s t ev(Y8(memory s)ev 168)ca M K Ev(conj(Ycm s ev 168 M Fr ltac:(lia)eq_refl)(Ybs s ev 168))Run)as(en&fin&rv&Entry&Exit&_&_&_&_&Call).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
pose proof(Yi9X s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _(conj(Ymg bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold Ya;rewrite Names;exact K.
- unfold YE;rewrite(f_equal globals Exit:globals t=globals fin), (YYd en fin _(proj1 Me)Call _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin), (YYd en fin _(proj1 Me)Call(strlit "scratch_ptr")ltac:(unfold frame_keys;cbn[List.map List.In];tauto)), (f_equal globals Entry:globals en=globals s);exact Sp.
- unfold Ya;rewrite Names;exact Name.
Qed.
Theorem YiDU input ctxt s0 k lower(a u h w:S)ev bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YKN a h ev bs tx msg fence first ->reached YbT h Yhq w ->Yi4e w ev/\ (forall ca,Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->Ykv h msg 152 ->YiDS msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&J)Rw.
destruct(warming_origin h w M Rw)as(x&p&ls&rt&rv&z&Path&Enter&Body&Frame&LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
assert(Phase:YHl true x tx addr).
{ destruct(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygl x bs tx addr(proj2(proj2 Ix))(Yi5L x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:Ycv bs tx msg fence first c addr).
{ refine(Ymg bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(Ya3 x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(Yi5r input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move&Post&Cells&Linked).
pose proof(YfE z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:Yj w ev 168=Yj w msg 152).
{ split;[exact(Yi4f w ev bs pl rows n bo arr tx log builder msg fence first(proj1 Iw)W)|].
intros ca Ca Created Init.
assert(Tr:Ykv w msg 152).
{ apply(Y6F z w msg Frame);apply Linked;apply(Y6F x c msg eq_refl).
refine(Yi5Z h x bs pl rows n bo arr tx log builder msg fence first hp(proj1 Idx)(proj1 Ix)Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(YtR c z _(proj1 Mc)Body _(or_introl eq_refl)).
change(YE x ev);unfold YE;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path Yi87 Yi89 warming_closed YbT warming_spine h w Yhq(proj1 M)Rw eq_refl)as Route.
unfold Ya;rewrite(YejA(strlit "contract_address")_ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(Ycf z w bs tx msg fence first ca(Ya3 z w _ _ _ _ _ Frame) (Ycf c z bs tx msg fence first ca Move(Ycf x c bs tx msg fence first ca(Ya3 x c _ _ _ _ _ eq_refl) (YTI h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(YMm c z sp rv(path_mapped _ _ _ _ M Child)Spx Body).
+split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
*unfold Ya;rewrite LocalSender;exact KeyAt.
*refine(Ymg bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(Ya3 z w _ _ _ _ _ Frame X(Move X R)).
*assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(Yn x hp);unfold Yn;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm&Reads&Fields&Links).
pose proof(Ysn h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(Yeg z w _ _ _ _ _ _ _ _ _ _ _ _(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)_).
destruct Kc as[Sep|Contract].
-- exact(Yi3X input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(Y0W input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(Yj(Yl w)ev 168=Yj(Yl w)msg 152);rewrite Frame.
change(Yj z ev 168=Yj z msg 152);rewrite(Cells 152 ltac:(lia)).
change(Yj z ev 168=Yj x msg 152).
assert(MsgX:Yj x msg 152=Yj h msg 152).
{ unfold Yj;apply Writes;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G&_&_&Keep).
transitivity(Yj x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo&Roof&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(YJZ input ctxt s0 k c z rv(ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Spx ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
- unfold Yj;apply Keep;intros i In E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Definition YiDV(a u:S)msg:=forall(second:bool)e h ev rec w last,reached Yz a(YfF second)e ->Yl e=Yl a ->reached(YfF second)e Yc4 h ->qbb a ev rec h ->reached Yc4 h Yio w ->evaluate(Yc4,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->Yl u=Yl last ->forall en,reached(YfF second)e YbT en ->reached YbT en Yc4 h ->exists owner bs tx fence first ca,YKN a en owner bs tx msg fence first/\ Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152.
Theorem YiDW input ctxt s0 k lower(a u:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YiDV a u msg ->YiAT a u msg.
Proof.
intros D start U P Site Run Low Sender second e h ev rec w last handler Handler Ea AtH Ih Sc Rlast Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
change(reached(YfF second)e Yc4 h)in AtH.
destruct(Yi8T second e h(proj1 Me)AtH)as(en&Entry&Path).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler Entry)as Gc.
destruct(Sender second e h ev rec w last Handler Ea AtH Ih Sc Rlast Final en Entry Path)as(owner&bs&tx&fence&first&ca&Tables&Addr&K&Link).
assert(Warm:forall b s,reached YbT en Yhq b ->evaluate(Yuy,b)=(None,s) ->YiDN msg a s).
{ intros b s Hit Body.
pose proof(proj2(YiDU input ctxt s0 k lower a u en b owner bs tx msg fence first D U P Site Gc Run Low Men Tables Hit)ca Addr K Link)as Index.
exact(YiDT msg a b s owner(path_mapped _ _ _ _ Men Hit)Index Body). }
destruct(YiDR msg input ctxt s0 k lower a u en h Yc4 D U P Site Gc Run Low Men Path(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1(proj1(proj1 Ih))))as Ev;unfold YE in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact Contract.
Qed.
End QcOg.
Module QcOh.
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
Import QjC QbYO QGC Qbhz QT QU Qan Qah Qni Qgy QQ QbO Qac Qai QJ QnN QY Qbi QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YiDX {F}(s:state 64 F)bs tx key:=YcL bs key \/ (Yfr s tx 8 20 key/\Yfr s bs 72 20 key).
Theorem YiDY input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDX s bs tx key ->Ya s(strlit "addr")key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->YHo bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yec s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YpH s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygl s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YgPh input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Tx Bl Ka(proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YNH input ctxt initial k(Yh guestFn_get_account)s s t ret(YHo bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(YgPc bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y4d bs pl rows n bo arr tx log builder msg fence first s u v A(YgPc bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y4d bs pl rows n bo arr tx log builder msg fence first s u v A(YgPd bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(Y4d bs pl rows n bo arr tx log builder msg fence first s en last A(Ygn7 input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit At)U P Opt ltac:(lia)Sponge key(YoG s en tx 8 20 key Fr TxKey) (YoG s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
End QcOh.
Module QcOi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QbYO Qwd QbOP QdU QNU Qzr Qb1 QZ QT QU Qoo QbZ Qan QaF Qao QaG QfE QbI Qgy QaU Qqe QsJ QEZ QQ Qac QWy Q1E QVb Qai Qaq QJ Qab QcOh QnN QY QaL QN QG Qak QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiDZ input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs ->Yd2 x bs pl rows n bo arr tx log builder msg fence first -> (YiDX x bs tx key \/Yec x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiT x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct Query as[Query|K].
2:{ destruct(Ygl en bs tx key(proj2(proj2 Ien)) (YCn x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(proj1(proj2(YgPh input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Tx Bl Arg(proj1 Ien)))). }
assert(Q:YiDX en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YoG x en _ _ _ _ eq_refl Tx)(YoG x en _ _ _ _ eq_refl Bl)). }
destruct(YiDY input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Q Arg Ien)as(_&Kept&_).
exact Kept.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiDa input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs -> (op=241 \/op=242) ->mapped h ->YH ev ->YE h ev ->reached(YeD op)h site x ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd2 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yj h ev 112=panSem.Word pm/\ Yfxz ev(pm+n2w 32)%w/\ Yj h pm 32=panSem.Word addr/\ (op=241 ->Yj x pm 32=panSem.Word addr) /\ Ycv bs tx msg fence first x addr) ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi5N op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiDZ input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma YiDb input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->sender_site site=true ->YN site(strlit "get_account")args ->forall x p ls rt r z,reached(YeD op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YsY a u e x z Yb4 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiDa input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Reg Key)).
Qed.
End QcOi.
Module QcOj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBJ Qbfz QdU QT QcLz QcLy QcM8 Qan QaF Qao Qcm Q4F Qbm QsJ QQ Qa9 Qac QyU QcO3 QVb Q0p Qai QJ QcOM QcOK QSI QcOi QY QN QG Qri.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiDc input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yal bs tx ->Yb5 e Yc2 Yc1 YG ->QcM8.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:YhyN e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
refine(YiCZ msg 32 start e pre e d ev rec r(or_intror(YhyP e msg Msg))C Root M Fr Gap _(YiCX e ev rec d msg 32(or_intror(conj Msg eq_refl))M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiBq input ctxt s0 k lower a u e e ev rec Yjy(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi5W start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(YsY a u e x z Yjy(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi5V start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YCY e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YLY 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymg bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YghI e x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
exact(YiDZ input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcOj.
Module QcOk.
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
Import QdU QZ QcNJ QcNG QcM0 Qaw QbZ Qla Qan QaF Qao QbI Qah QyX Qgy QbEz QbF0 Qcm Qtj Qqf QQ Qac Qai QJ Qab Qaj QcNW QcOg QY QN Qdm QG QdS QkR Qa0 Qas QBJ QkL Q4Z QgW QU Qbm QcOj QcOK Qri.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma YiDd input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y7 a ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->forall d e,reached Yz a(YfF d)e ->Yl e=Yl a -> (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre) /\ (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb5 e Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yeg a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(YiDc input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
intros en AtG.
pose proof(Yi9k input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(Yi9e input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(YfE a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (YfD bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yj e ev 168=Yj e msg 152).
{ change(Yj(Yl e)ev 168=Yj(Yl e)msg 152);rewrite Ea;exact Link. }
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned(Transport(Y6F a e msg Ea Init))))].
Qed.
Lemma YiDe input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->Y7 a ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Yj a ev 168=Yj a msg 152 ->Ykv a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb6 a tx -> (forall spec,List.In spec tx_rows ->Ygq a tx spec) ->YiAT a u msg.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
refine(YiDW input ctxt s0 k lower a u msg D U P Site Body Low _).
intros d e h owner r w last Handler Ea AtH Ih Sc Rlast Final en AtG Hit.
destruct(proj2(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links d e Handler Ea)en AtG)as(Seed&ca&Rest).
exists ev,bs,tx,fence,first,ca;exact(conj Seed Rest).
Qed.
End QcOk.
Module QcOl.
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
Import QgW QzQ QU QkL Q4Z Qyq QbZ Qla QaF QaG QQ Qac Qai QJ QcNW QcOf QBa QcOg QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiDf input ctxt s0 k lower(a u en h w t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->reached YbT en Yc4 h ->YaB h ev rec ->reached Yc4 h Yio w ->evaluate(Yc4,h)=(r,t) ->Yq1 r ->Ywk w msg.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached YbT en Yhq w ->YiDS msg a w ev).
{ intros w0 At;exact(proj2(YiDU input ctxt s0 k lower a u en w0 ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbT en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YIZ h child msg).
{ intros branch h0 At Kind;refine(YiDR msg input ctxt s0 k lower a u en h0 branch D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(YiDT msg a w0 s ev(path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH(or_intror eq_refl))as(child&Packet).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Named&_).
pose proof(proj1(proj1 Stack))as Active.
unfold YE in Named,Active;rewrite Active in Named;injection Named as<-.
exact(YiAR msg input ctxt s0 k lower a u h w t ev rec r D U P Site(reached_trans _ _ _ _ _ _ R AtH)Body Low Packet Stack Sc Run Flow).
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
Import Qbw Qbf QVL QgW Qb3 Qbhz QZ QT QU QkL QcLj QcLm Q74 Qoo QaF Qao Qbp Qtj QsJ QQ Qac Qai Qkz Qaq QJ QcOP QcOg QfU Qfn QnN QjZ QY Q2Z QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiDg msg(a s:S)ev:YiDS msg a s ev ->Yi4h s ev.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fr&Ev&Link&Tr&K&Key&I&Floor&Order&sp&sender&Sp&Low&Name&Read&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
do 9(split;[assumption|]). exists sp,sender;exact(conj Sp(conj Low(conj Name Read))).
Qed.
Lemma YiDh msg input ctxt s0 k lower(a u s o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiDS msg a s ev ->YN site(strlit "is_account_alive")args ->YhQ(before_mark gc_m2 Yhq)s(Y1T msg 32 s o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi4W input ctxt s0 k lower a u s o ev rec gc_m2 Yhq site args D U P Site R DRun Low M Fr Gap Here(Yi4m s ev M(YiDg msg a s ev Seed))x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Ygf _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct(YiDT msg a s w ev M Seed Warm)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yin(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(YfE w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Ycf w en bs tx msg fence first ca(Ya3 w en _ _ _ _ _ eq_refl)Created)as Cx.
destruct(YlT en bs tx msg fence first ca Cx(proj2(proj2 Index)))as(Tx&Bl).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
cbn[Yh body guestFn_is_account_alive]in V,Body.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ V Body)as(values&b&l&ty&val&mid&last&Eval&Lk&AtB&Read&Tail&Post&Frame&ClockEq).
cbn[extra.OPT_MMAP eval]in Eval;assert(Ka:Ya en(strlit "addr")ca)by exact Addr;rewrite Ka in Eval;injection Eval as<-.
assert(Fo:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
assert(C:panSem.code en=Yi)by exact(proj1 Mx).
unfold lookup_code in Lk;rewrite C,Fo in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Read with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(evaluate_clock _ _ _ _ Post)as Ct;cbn[set_var set_locals clock]in Ct.
assert(Tm:lower<=clock mid).
{ lia. }
pose proof(Ygn7 input ctxt s0 k y mid val lower bs pl rows n bo arr tx log builder msg fence first D AtB U P Read Tm Floor ca(YoG en y _ _ _ _ eq_refl Tx) (YoG en y _ _ _ _ eq_refl Bl)eq_refl(YS9 en y _ _ _ _ _ _ _ _ _ _ _ _(proj1 Index)eq_refl eq_refl eq_refl))as G.
lazymatch type of Post with evaluate(?q,?st)=_=>set(tail:=q)in Post;set(sx:=st)in Post end.
pose proof(YI _ _ _ _ Read Mx)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check sx last _(proj1 My)Post)as Data.
unfold Yj;rewrite(f_equal memory Frame:memory z=memory last),(f_equal fst Data:memory last=memory mid).
exact(proj1(proj2 G)).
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
Import QBZ QqG QZ QT QkL Q7s QcLU Qyq QcLW QkW Qaw QaF Qao Qbp Qah QaU Qkt QQ QfH Qac Qai Qgq Qaq QJ QcOT QcOR QcOP QfU QY QN SiteTracker QG Qox.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDi msg input ctxt s0 k lower(a u h o:S)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->w2n(msg+n2w 32)%w+8<=scratchStart ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->YhQ(before_mark mark body)h(Y1T msg 32 h o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Below Fe Gap Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi3x input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yw5 _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdM8 start a Yz lower site' x args Map(Qaw.Yab _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YKv(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YXU(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
rewrite<-Fits;unfold Yj;apply Outside;left;lia.
Qed.
Theorem YiDj msg input ctxt s0 k lower(a u en o t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->YiCn msg 32 en o ev rec -> (forall h,reached YbT en Yc4 h ->forall site args,YN site(strlit "increment_nonce")args ->YhQ(before_mark Ytf Yc4)h(Y1T msg 32 h o ev rec)site(strlit "increment_nonce")args) ->qbb o ev rec en ->evaluate(YbT,en)=(r,t) ->Yah r ->Y1T msg 32 en o ev rec t \/YiCw msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Below Writers Inc Init Run Flow.
refine(creation_launch_cell msg 32 en o t ev rec r Me Fr Gap(or_intror Below) (YiCq msg 32 en o ev rec Me Fr Gap(or_intror Below)t r Writers Init Run Flow)_ Flow).
intros h At site f args Name Here;unfold YUJ,YRb in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc h At site args Here).
- exact(YiDi msg input ctxt s0 k lower a u h o ev rec Ytf Yc4 site args D U P Site(reached_trans _ _ _ _ _ _ R At)Body Low Below Fr Gap Here).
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
Import HostMemory.
Import extra.
Import Qbw QbcE QVL QgW Qb3 QT QkL QcLi QcMl QcLw QcLv QcLm Q74 QaF Qao Qbp Qtj QsJ QQ QbO QfH Qac Qai Qkz Qaq QJ QcOm QcOf QcOP QcOg QfU QjZ QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiDk msg input ctxt s0 k lower(a u s o:S)ev rec site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yhq s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YiDS msg a s ev ->YN site(strlit "account_deployable")args ->YhQ(before_mark gc_m2 Yhq)s(Y1T msg 32 s o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split;[exact(Yi4U input ctxt s0 k lower a u s o ev rec gc_m2 Yhq site args D U P Site R DRun Low M Fr Gap Here(Yi5K input ctxt s0 k lower a u s ev D U P Site R DRun Low M(YiDg msg a s ev Seed))x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite<-Slot.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(YsY a u s x z gc_m2 Yhq site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Mx.
change(lreach(Seq Yuy YXG)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QVL.YoW Yi4l)w site x)in L.
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgXz,YgY3 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(YiDP msg input ctxt s0 k lower a w fin b l ty val D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M) (YiDT msg a s w ev M Seed Warm)E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
pose proof Post as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&f0&i0&ca0&sender0&child&sp0&_&_&_&_&_&_&Active&_).
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi5J child q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiDO msg a q x child Post Active G Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&owner&sp&Floor&Ix&Created&K&Order&Owner&Ev&Sp&SpLow&_).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QVL.YoW extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Ya3 x en bs tx msg fence first eq_refl)as Enter.
exact(proj1(Yi8W input ctxt s0 k en z owner sp ca rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Ev Sp SpLow Floor Order Addr(Ycf x en bs tx msg fence first ca Enter Created) (YfE x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))).
Qed.
End QcOo.
Module QcOp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw QY8 QbgH QdU QT QkL QcLR QcMb QcMf QcMd QaF Qbp QsJ QQ Qac QyU Q0p Qai Qaq QJ QcOP QcOi QfU QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiDl input ctxt s0 k lower(a u h o:S)ev rec bs tx msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y73 h ev bs tx msg fence first ->YN site(strlit "get_account")args ->YhQ(before_mark gc_m1 YbT)h(Y1T msg 32 h o ev rec)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Gap(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&_)Here x p ls rt r z Route(Ix0&Slot)Enter Body Fl.
split.
{ refine(Yi3m input ctxt s0 k lower a u h o ev rec gc_m1 YbT site args Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
rewrite<-Slot.
pose proof(Yaa _ _ _ _ Route)as At.
destruct(Yi85 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgiG h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi86 h x ev Fr Clear)as Outer.
destruct(YCY h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFy ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymg bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YsY a u h x z gc_m1 YbT site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
exact(YiDZ input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr Decl U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(Yw7 bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr).
Qed.
End QcOp.
Module QcOq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbw QZ QT QkL Q74 Qaa Qbp QsJ QQ Qbn Qkz Qaq QcOP QcOg QfU QjZ Q2Z QN Qar Qau SiteTracker Qbmz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma creation_warm_word a(s o:S)ev rec site args msg:mapped s ->w2n rec+104<=w2n ev ->YiDS msg a s ev ->YN site(strlit "warm_address")args ->YhQ(before_mark gc_m2 Yhq)s(Y1T msg 32 s o ev rec)site(strlit "warm_address")args.
Proof.
intros M Gap(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&Fe&Ev&Link&Tr&K&Key&I&_)Here x p ls rt r z Route(Ix&Fits)Enter Body Fl.
split;[exact(Yi4g s o ev rec site args M Fe Gap(Yi4f s ev bs pl rows n bo arr tx log builder msg fence first(proj1 I)Link)Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach(Seq(panLang.Call(Some(None,None))(strlit "warm_address") [Var Local(strlit "contract_address")])YXG)s site x)in Route.
assert(E:x=s).
{ destruct(Yew _ _ _ _ _ Route)as[[_ E]|[L|(u&_&L)]];[exact E| |].
- destruct(YeNl _ _ _ _ _ _ L)as[[_ E]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[exact E|discriminate Eq].
- exfalso;exact(Ygf _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs&_&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4D en z ex(proj1 M)Body). }
pose proof(YS9 s en _ _ _ _ _ _ _ _ _ _ _ _(proj1 I)eq_refl eq_refl eq_refl)as RM.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yj s msg 152=Word(Yq peer))in Slot.
assert(S168:Yj en ev 168=Word(Yq peer))by exact(eq_trans Link Slot).
assert(Member:List.In peer((old++fresh)++(peer::peers)))by(apply in_or_app;right;now left).
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Lo&Span&Top).
assert(Away:Yau(fun c len=>c=fence/\len=w2n first-w2n fence)peer).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ Member)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(Ygwe en z ev hp peer addr rv fence(w2n first-w2n fence)M Ev(conj(Ycm en ev 168 M Fe ltac:(lia)eq_refl)S168)Addr(proj1(proj1 Gr _ Member))Hp Lim Body Lo Span Top(proj1(YfH _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YA;rewrite Yo by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcOq.
Module QcOr.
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
Import QgW QU QkL Q7s Q4Z Qyq QcMd Qla QaF Qbp QaU Qkt QQ Qac Qai Qaq QJ QcNW QcOm QcOn QcOo QcOT QcOp QcOq QcOf QcOP QSI QcOg QfU QY QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiDm(en o:S)ev rec msg:=forall branch h root,(branch=gc_col/\root=gc_col \/branch=Yc4/\root=before_mark Ytf Yc4) ->reached YbT en branch h ->(exists child,YIZ h child msg) ->forall site args,YN site(strlit "increment_nonce")args ->YhQ root h(Y1T msg 32 h o ev rec)site(strlit "increment_nonce")args.
Theorem YiDn input ctxt s0 k lower(a u en o t:S)ev rec r bs tx msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YKN a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->Ykv en msg 152 ->YiDm en o ev rec msg ->qbb o ev rec en ->evaluate(YbT,en)=(r,t) ->Yah r ->Y1T msg 32 en o ev rec t \/YiCw msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Nonce Init Run Flow.
pose proof Seed as(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y73 en ev bs tx msg fence first).
{ exists pl,rows,n,bo,arr,log,builder,sp;do 10(split;[assumption|]);exact Aa. }
assert(Root:YhyN en msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Idx)Floor). }
assert(Ready:forall w,reached YbT en Yhq w ->YiDS msg a w ev).
{ intros w At;exact(proj2(YiDU input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbT en branch h ->(branch=gc_col \/branch=Yc4) ->exists child,YIZ h child msg).
{ intros branch h At Kind;refine(YiDR msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDT msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
refine(YiDj msg input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low M Fr Gap(YhyP en msg Root)_ _ Init Run Flow).
2:{ intros h At;exact(Nonce Yc4 h _(or_intror(conj eq_refl eq_refl))At(Contract _ _ At(or_intror eq_refl))). }
split;[|split].
- intros site f args Name Here;unfold Y0V in Name;apply bool_decide_spec in Name;subst f.
exact(YiDl input ctxt s0 k lower a u en o ev rec bs tx msg fence first site args D U P Site R Body Low M Gap Sender Here).
- intros h At site f args Name Here;unfold YRb in Name;apply bool_decide_spec in Name;subst f.
exact(Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At(Contract _ _ At(or_introl eq_refl))site args Here).
- intros w At site f args Name Here.
pose proof(path_mapped _ _ _ _ M At)as Mw.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rw.
unfold YPa in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+apply bool_decide_spec in W;subst f.
exact(creation_warm_word a w o ev rec site args msg Mw Gap(Ready w At)Here).
+apply bool_decide_spec in A;subst f.
exact(YiDh msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
+apply bool_decide_spec in B;subst f.
exact(YiDk msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap(Ready w At)Here).
Qed.
End QcOr.
Module QcOs.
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
Import Qbw QY8 QgW QdU Qb3 QZ QT QkL QB0 QcLS QcMm QLA Qyq QaF Qaa Qao Qtp QsJ QQ QbO QfH Qac Qai QJ QcNW QcOr QY QN Qar Qdm SiteTracker QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiDo input ctxt s0 k lower(a u en o:S)ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YbT en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->YiDm en o ev rec msg.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At(child&Packet)site args Here x p ls rt r z Route(Bank&Slot)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Yaa _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YO5 x site _ args p ls rt Here Enter)).
- exact(proj2(YsY a u h x z Ytf Yc4 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8Y h x child hit site args Mh Act L Here)as(Gas&Names& ->).
all:destruct(YiAP h x child msg Packet Gas Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&ca&sender&Owner&Active&Tables&Sender&Key&J&Floor&_);destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QY8.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjZ(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yeg x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:QdU.Ycv bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Ycf x c _ _ _ _ _ _(Qb3.Ya3 x c _ _ _ _ _ eq_refl)Created));split.
all:try solve[refine(Yi3s input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Yp9 o x c ev rec eq_refl Bank));right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender;exact(conj Tc(conj Addr(conj Kc(conj J Floor))))].
all:rewrite<-Slot;unfold Yj;refine(proj1(Yi98 input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Mx Tc Addr Kc J Floor Body Time)_ _);destruct(proj1 Tables)as(hp&_&_&_&_&_&_&_&_&_&Fit&_);unfold YA;rewrite Yo by(pose proof(w2n_lt first);lia);lia.
Qed.
End QcOs.
Module QcOt.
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
Import QBJ QZZ QgW QZ QU QkL Q4Z QWZ Qyq Qla QaF Qao QGa QaU QSL Qbm Qkt Qtp QQ Qbd Qac Qai QJ Qab QcOs QcOr QcOP QcOK QSI QY QN QG QkI Qri.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiDp d(e t:S)ev rec msg(r:option(result 64)):=exists en h z w last v mid,reached(YfF d)e YbT en/\reached YbT en Yc4 h/\ qbb e ev rec h/\Yl t=Yl z/\evaluate(Yc4,h)=(mid,z) /\ reached Yc4 h Yio w/\Y1T msg 32 e e ev rec w/\ evaluate(Yio,w)=(v,last) /\Yl t=Yl last/\ ((v=None/\mid=Some(panSem.Return(ValWord(n2w 1))) /\exists val,r=Some(panSem.Return val)) \/ (v=r/\mid=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Theorem YiDq input ctxt s0 k lower(a u e t:S)d ev rec r bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfF d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart -> (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre) -> (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152) ->evaluate(YfF d,e)=(r,t) ->Yah r ->Yj t msg 32=Yj e msg 32 \/YiDp d e t ev rec msg r.
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Below Setup Sender Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRe e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
{ left;exact(proj2(Setup t _ Early eq_refl)). }
set(en:=set_locals ls(dec_clock caller))in*.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Saved).
assert(Q:qbb e ev rec en)by exact(Yp9 e pre en ev rec(eq_sym Data)(conj Banks Buffer)).
assert(Msg:Yj en msg 32=Yj e msg 32).
{ unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory en);exact Saved. }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
pose proof(fun result=>YiDn input ctxt s0 k lower a u en e mid ev rec result bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link(YiDo input ctxt s0 k lower a u en e ev rec msg D U P Site Rh Body Low Men Fe Gap)Q)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- destruct(Step _ Throw eq_refl)as[(_&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;unfold Yj;rewrite(f_equal memory Back:memory t=memory mid);exact(eq_trans Ptr Msg).
+right;exists en,h,z,v,last,res,(Some(Exception(strlit "EvmErr")err)).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Back Zframe)(conj Rest(conj Reach(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Back Exit)_))))))))).
destruct Cases as[(_&Bad)|(E&_)];[discriminate Bad|right;split;[exact E|split;[reflexivity|exists err;reflexivity]]].
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QWZ.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B&Ptr)|(h&z&v&last&res&Visit&Hbank&Zframe&Rest&Reach& (Bw&Ptr) &Test&Exit&Cases)].
+left;pose proof(YhE e mid post ev rec F B)as(Bp&Pp).
assert(Mp:mapped post)by exact(YI _ _ _ _ Call Men).
assert(Go:YaZ r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(YWl post ev rec _ Fe Gap(proj1 Bp)Below)as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal memory Back:memory t=memory w).
rewrite(Yf8X _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact(eq_trans Ptr Msg).
+destruct Cases as[(-> &Eq)|(_&err&Bad)];[|discriminate Bad].
injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y4t post w _ Hs Tail)as(ret& ->).
assert(Final:Yl t=Yl mid).
{ rewrite Back,(QGa.started_skip post w ret Hs Tail);exact F. }
right;exists en,h,z,v,last,None,(Some(panSem.Return(ValWord(n2w 1)))).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Final Exit)_))))))))).
left;split;[reflexivity|split;[reflexivity|exists ret;reflexivity]].
Qed.
End QcOt.
Module QcOu.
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
Import QbfR QlR QZ QT QU QE8 QcLb Qyq QaF Qao QQ Qac Qai QJ Qab QY QN QG QBa QcLc Qar Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiDr msg input ctxt s0 k lower(a u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YgJ s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->Yi4J s msg ->Ya s(strlit "kind")(n2w 2) -> (forall m,Ya s(strlit "cm")m ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m)) ->evaluate(YgJ,s)=(None,z) ->Yj z msg 32=Yj s msg 32.
Proof.
intros D start U P Root Rd Body Cut M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&T&J&Floor&Cm&Cell&K)Kind Sp Pre.
pose proof(proj1(YiAN bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Rd Body Cut M T J Floor Cm Cell K Kind(Sp m Cm)Pre))as Words.
pose proof(proj1 T)as(hp&_&_&_&_&_&_&_&_&_&Fit&Bound&_).
pose proof(w2n_lt hp);unfold Yj;apply Words;unfold YA;rewrite Yo by lia;lia.
Qed.
Lemma YiDs msg input ctxt s0 k lower(a u w last:S)ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yio w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped w ->Ywk w msg ->evaluate(Yio,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Yj last msg 32=Yj w msg 32.
Proof.
intros D start U P Root Rd Body Cut Mw(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&m&ca&sender&sp&fp&T&J&Floor&Cm&Cell&K&_&_&_&_&_&Sp&_)Run.
assert(Seed:Yi4J w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi4K msg w last ex(proj1 Mw)Seed Run)as(s&z& (Ready&Kind&Name) &At&Frame&Pre&Data).
assert(Sp0:forall x,Ya s(strlit "cm")x ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord x)).
{ intros x H;unfold Ya in H;rewrite Name,Cm in H;injection H as<-.
rewrite(f_equal globals Frame:globals s=globals w);exact Sp. }
pose proof(YiDr msg input ctxt s0 k lower a u s z D U P Root(reached_trans _ _ _ _ _ _ Rd At)Body Cut(path_mapped _ _ _ _ Mw At)Ready Kind Sp0 Pre)as Saved.
unfold Yj in Saved|-*;rewrite(f_equal fst Data:memory last=memory z),Saved,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
End QcOu.
Module QcOv.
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
Import QBJ QgW QZ QT QU QkL QbFB Q4Z Qyq QfX QbZ Qla QaF Qao QfE Qah Qbm Qkt QQ Qbd Qac Qai QaA QJ Qab Qaj QcOl QcOV QcOt QtP QcOu QcOP QcOK QSI QgM QY QN QG Qap Qf0 Qri.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Definition YiDt d(e t:S)ev rec msg:=exists h z w last,reached(YfF d)e Yc4 h/\qbb e ev rec h/\Yl t=Yl z/\ evaluate(Yc4,h)=(Some(panSem.Return(ValWord(n2w 1))),z) /\reached Yc4 h Yio w/\ Y1T msg 32 e e ev rec w/\evaluate(Yio,w)=(None,last) /\Yl t=Yl last.
Lemma YiDu input ctxt s0 k lower(a u:S)op ev rec bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=240 \/op=245) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->w2n(msg+n2w 32)%w+8<=scratchStart -> (forall(d:bool)e,op=(if d then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec/\ (forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaZ r ->launch_cell e ev rec msg 32 pre) /\ (forall en,reached(YfF d)e YbT en ->YKN a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\Ykv en msg 152) /\ (YiDt d e u ev rec msg ->Yj u msg 32=Yj a msg 32)) ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Below Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfF d)by(rewrite Kind;destruct d;reflexivity).
pose proof(Yix Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(YWl a ev rec _ Fe Gap Sx Below)as(_&Hand&_).
destruct(YaD YF Yz a)as(kk&W).
destruct(YgS a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfXi _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&Normal).
assert(Back:Yl(set_locals(locals a)z)=Yl t')by exact HEnd.
destruct(YiDq input ctxt s0 k lower a _ h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap Below Setup Sender HRun Logic.I)as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw&Start&Test&End&Cases)].
+unfold Yj in Eq|-*;rewrite(f_equal(@memory 64 _)Back:memory(set_locals(locals a)z)=memory t'),Eq, (f_equal(@memory 64 _)En:memory h=memory a);reflexivity.
+destruct Cases as[(-> & -> &_)|(_&_&err&Bad)];[|discriminate Bad].
apply Normal;exists b,y,w,last.
exact(conj(reached_trans _ _ _ _ _ _ Path At)(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(YfXj _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Decl in AtH,HRun.
destruct(YiD7 input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low(path_mapped _ _ _ _ M AtH)Fe Gap(proj1(Ready d h Kind AtH En))HRun eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
destruct(Ready d h Kind AtH En)as(_&Setup&Sender&_).
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yj z msg 32=Yj a msg 32).
{ change(Yj(Yl z)msg 32=Yj(Yl a)msg 32);change(Yl h=Yl a)in En;rewrite HEnd,<-En.
destruct(YiDq input ctxt s0 k lower a u h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low Mh Fe Gap Below Setup Sender HRun eq_refl)as[Eq|(en&b&y&w&last&v&mid&Path&At&Bh&Ez&Hit&Bw& (Bank&Saved) &Test&End&Cases)].
- exact Eq.
- destruct Cases as[(_&_&val&Bad)|(-> & -> &_)];[discriminate Bad|].
destruct(Sender en Path)as(Seed&ca&Arg&Key&Link).
pose proof(reached_trans _ _ _ _ _ _ AtH Path)as R.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ R At)Bw)as Visit.
pose proof(YiDf input ctxt s0 k lower a u en b w y ev rec _ bs tx msg fence first ca D U P Root R Call Low(path_mapped _ _ _ _ Mh Path)Gap Seed Arg Key Link At(proj1(proj1 Bh))Bw Hit(or_intror(ex_intro _ exn eq_refl)))as Rows.
rewrite End;exact(eq_trans(YiDs msg input ctxt s0 k lower a u w last exn D U P Root Visit Call Low(path_mapped _ _ _ _ M Visit)Rows Test)Saved). }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
pose proof(YI _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End QcOv.
Module QcOw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg8 BBCopy Qab QcM QZ QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QbI Qah Qbr QaR QQ QbO QaI QjO Qac Qai QaA QJ QY QN QCO QG Qap Qas.
Import QcOU QiK QBa QcNW QcOa QcOb QcOe Qkt Qhr Qb1 Qcq Qan Qgy QdU QcOk QcOv QSI QcN2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiDv input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YAV start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->forall bs pl rows n bo arr tx log builder msg fence first,YmJ bs pl rows n bo arr tx log builder msg fence first a ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Ybi a ev msg ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Yj u msg 32=Yj a msg 32.
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena bs pl rows n bo arr tx log builder msg fence first Active Ix Target Links Journal Floor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
pose proof(YiD5 input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
destruct(Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&Ix0&_&_&_&Fields&Rows).
pose proof(proj1 Ix0)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof(proj1 Ix)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
fold a in Ts0;rewrite Ts in Ts0;injection Ts0 as<-.
assert(Link:Yj a ev 168=Yj a msg 152).
{ rewrite !Ybs,(proj1 Links);reflexivity. }
pose proof(Yi8t a ev rec msg bs pl rows n bo arr tx log builder msg fence first Active Ex Link)as Init.
assert(Root:YhyN a msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Ix)Floor)).
refine(YiDu input ctxt s0 k lower a u(w2n op)ev rec bs tx msg fence first D U P Site Body Low Lop Fa Fr Gap Ex(YhyP a msg Root)_).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler(reached_trans _ _ _ _ _ _ Site Handler)Ea)as((_&Tail) &Context&Both).
split;[exact Context|].
destruct(YiDd input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows d e Handler Ea)as(Setup&Sender).
split;[exact Setup|split;[exact Sender|]].
intros(h&last&w&mid&AtH&Ih&Final&Rlast&Sc& (Iw&Slot) &Call&End).
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t((St&Obs) &Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:Yj e msg 32=Yj a msg 32)by(unfold Yj;now rewrite Mem).
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index&b&Rb&Fb).
assert(Row:forall anchor,YiAT a u anchor ->Ywk w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH(Rebase _ Ih)Sc Rlast Final)as Contract.
exact(YiAS anchor input ctxt s0 k lower a u h w last ev rec _ D U P Site Reach Body Low Contract(proj1(proj1 Ih))Sc Rlast). }
assert(Contract:YiAT a u msg).
{ exact(YiDe input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows). }
assert(Start:YiD2 false(Some msg)a u ev rec).
{ exists w,mid;split.
{ intros other Eq;injection Eq as<-;exact(conj(Row msg Contract)(eq_trans Slot Ptr)). }
split;[intro Bad;discriminate Bad|].
refine(conj(reached_trans _ _ _ _ _ _ Reach Sc)(conj(Rebase _ Iw)(conj(proj2(Tail h AtH)w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(YiDF false(Some msg)input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(YiDI false(Some msg)a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(proj2(YiDM false(Some msg)input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume))msg eq_refl).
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
Import SourceSemantics Parameters.
Import Qwd QeB QT Qag QbZ QSf QQ Qai Qcj QJ Qaj QN QkG QG Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiDw(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")|_=>false end.
Lemma YiDx(start s:S)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_get_account)s ->lower<=clock s ->Y7 s.
Proof.
intros M B U P Site Time.
refine(Yld YiDw start s(Yh guestFn_get_account)lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.
Lemma YiDy {F} op(h pre:state 64 F): (op=241 \/op=242) ->mapped h ->evaluate(YeD op,h)=(None,pre) ->FLOOKUP(globals pre)(strlit "journal")=FLOOKUP(globals h)(strlit "journal").
Proof.
intros Op M Run.
refine(Yap _ _(proj2(proj1 journal_globals_fixed)) (YeD op,h) (proj1 M)_ _ _ Run).
destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
Local Opaque evaluate guestAst Yi.
Lemma YiDz(s t pre:S)ev rec rv:mapped s ->Y7 s ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->Yx pre=Yx t ->YaB pre ev rec ->w2n rec+104<=w2n ev ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n ev.
Proof.
intros M(hp&fp&sp& (_&_&Sp) &_)Run Data Ex Gap.
destruct(Yfo pre ev rec Ex)as(p0&Ptr&_&Cap).
rewrite(f_equal snd Data:globals pre=globals t)in Ptr.
pose proof(YMm s t sp rv M Sp Run)as Eq.
change(FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp))in Eq.
rewrite Eq in Ptr;injection Ptr as<-.
exists sp;split;[exact Sp|lia].
Qed.
End QcOx.
Module QcOy.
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
Import Qbf Qwd QNU QjN QT QbJW QsJ QaN QQ QbO Qa7W Qac Qaq QJ Qaj QN Qak.
Open Scope N_scope.
Import ListNotations.
Lemma YiE0 op:(op=241 \/op=242) ->exists sh args tail,prefix_target sender_site[] (YeD op)=Some(DecCall(strlit "sender")sh(strlit "get_account")args tail) /\ arithmetic_read_only(arithmetic_reader 12)tail=true.
Proof.
intros[->| ->];match goal with|- context[prefix_target sender_site nil(YeD ?op)] =>let t:=eval vm_compute in(prefix_target sender_site nil(YeD op))in lazymatch t with Some(DecCall _ ?sh _ ?args ?tail) =>exists sh,args,tail;split;vm_compute;reflexivity end end.
Qed.
Local Opaque evaluate guestAst Yi.
Lemma YiE1 {F} op(h pre:state 64 F): (op=241 \/op=242) ->mapped h ->evaluate(YeD op,h)=(None,pre) ->exists site x args ls rt rv z,reached(YeD op)h site x/\sender_site site=true/\YN site(strlit "get_account")args/\ QJ.entry_call x(strlit "get_account")args(Yh guestFn_get_account)ls rt/\ evaluate(Yh guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\ Yx pre=Yx z/\memaddrs pre=memaddrs z/\be pre=be z/\clock pre<=clock z.
Proof.
intros Op M Run.
destruct(YiE0 op Op)as(sh&args&tail&Target&Read).
destruct(YbAR _ _ _ _ Target _ _ _ _(reached_root _ h)Run)as(x&last&Path&At&_&Whole).
destruct(Ykm _ _ _ _ _ Path _ _ Whole)as(fin&Back&Frame).
rewrite Run in Back;injection Back as<-.
destruct(YfjK _ _ _ _ _ _ _ Whole)as(b&ls&rt&rv&z&next&Entry&Call&Edge&Tail&Exit).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Entry as(vs&_&Lookup&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))as Mt.
pose proof(YdA _(Yb2 12)_ Read _ _ _(proj1 Mt)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
pose proof(reached_child _ _ _ _ _ _ At(YO5 x(DecCall(strlit "sender")sh(strlit "get_account")args tail) (strlit "get_account")args _ ls rt(conj eq_refl eq_refl)Entry))as Hit.
exists(DecCall(strlit "sender")sh(strlit "get_account")args tail),x,args,ls,rt,rv,z;refine(conj At(conj eq_refl(conj(conj eq_refl eq_refl)(conj Entry(conj Call _))))).
subst last.
refine(conj(eq_trans(f_equal(@Yx F)Frame)Data)(conj(eq_trans(f_equal(@memaddrs 64 F)Frame)D) (conj(eq_trans(f_equal(@be 64 F)Frame)B)_))).
exact(Ya7 _ _ _ _ _ _ _ _ Hit Run Call).
Qed.
End QcOy.
Module QcOz.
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
Import QjC QdU QT QU QcM2 Qan Qao Qgy Qa9 QcMN QVb QT5 Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiE2 input ctxt s0 k lower(s t:S)ev bs pl rows n bo arr tx log builder msg fence first addr ret sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Y0o s t ev bs tx msg fence first/\Yd2 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site U P Run Time Fr Sp Cap Floor Arg Key Ix Order.
assert(Phase:YHl true s tx addr).
{ destruct(Yw7 bs tx msg fence first s addr Key(proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygl s bs tx addr(proj2(proj2 Ix))(Yi5L s bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
assert(High:forall q,w2n ev+280<=w2n q ->memory t q=memory s q).
{ intros q H;destruct Fr as(Lo&_);change(scratchStart<=w2n ev)in Lo.
exact(YJZ input ctxt s0 k s t ret q sp lower bs pl rows n bo arr tx log builder msg fence first D Site(proj1 Ix)addr Phase Arg Sp ltac:(lia)ltac:(lia)U P Run Time). }
destruct(Yi5r input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret D Site U P Ix Arg Key Floor Order Run Time)as(Move&Post&Cells&_).
refine(conj(conj(conj(Cells 32 ltac:(lia))High)_)Post).
intros owns R;exists owns;exact(conj(Move owns R)(fun _ _ X=>X)).
Qed.
End QcOz.
Module QcP0.
Import QcOO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qwd Qzr QBu QZ QT Qao Qcd QfE QV6 QDV Qbm QsP QbO3 Qqf QAF QQ QjG Qfd Qac Q5f Qaq QJ QbD QcOK QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition YiE3 op:=if(op=?241)%N then YE9 else cc_bnd.
Lemma YiE4 base off(start e y o:state 64 HostMemory.HostMemory)op ev rec r: (op=241 \/op=242) ->panSem.code start=Yi ->reached QG.entry_call start(Yh(Yax op))e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->YcQ(YeD op)e(launch_cell o ev rec base off)site f args) ->launch_cell o ev rec base off e ->evaluate(YeD op,e)=(r,y) ->YaZ r ->launch_cell o ev rec base off y.
Proof.
intros Op Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:Yjs Ynx(effect_function(YiE3 op)5)(YeD op)=true)by(destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked]).
refine(YiCR base off start e y o _ ev rec r Yb4 _ Check Cs Root M Fe Gap Loc _ _ Ie Run Flow).
{ intros site f args _ W;exact(Writers site f args(or_introl W)). }
intros site f args B FalseBase Here.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/op=241/\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(YE9 f=true)in B||change(cc_bnd f=true)in B;unfold YE9,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1[->| ->]]]]].
- assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_is_zero")Az _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e(launch_cell o ev rec base off)(strlit "u256_lt")Al _ M site args Here).
intros x z E _ _(H&Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold Yj;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- exact(Writers site _ args(or_intror(or_introl eq_refl))ltac:(discriminate)Here).
- exact(Writers site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate)Here).
- intros x p ls rt r0 z At(Ix&Slot)Enter Body Fl.
split;[exact(Yfwz _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QV6.charge_lookup Look)as ->.
rewrite<-Slot;unfold Yj.
apply(YHw(set_locals ls(dec_clock x))z ev _ YbO0 r0(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I;apply(YiCc ev base off i Fe Loc);cbn in I;intuition lia.
Qed.
End QcP0.
Module QcP1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU QNU Qzr Qb1 QZ QT QbZ QaF Qao Qcd QaG QfE QbI Qbm Qqe QNl Qqf QQ QjG QWy QcO2 QcMD QcMF Q1E QcO3 QVb Qai Qaq QJ QbD Qab Qaj QcO0 QcP0 QY QaL QN QG QdY QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcOK QRG QaU.
Definition YiE5 {F}(e:state 64 F)op ev rec base off site f args:=forall x p ls rt r z,reached(YeD op)e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yj z base off=Yj x base off.
Lemma YiE6(e o:S)op ev rec base off site f args:YH ev -> ((base=ev/\off=112) \/(o=e/\YiE5 e op ev rec base off site f args)) ->YiBf(YeD op)e o ev rec site f args ->YcQ(YeD op)e(launch_cell o ev rec base off)site f args.
Proof.
intros Fr[(-> & ->)|(-> &WordKeep)]W.
- exact(YiBh _ _ _ _ _ _ _ _ Fr W).
- intros x p ls rt r z At(Ix&Slot)Enter Body Fl.
exact(conj(proj1(W x p ls rt r z At Ix Enter Body Fl)) (eq_trans(WordKeep x p ls rt r z At Ix Enter Body Fl)Slot)).
Qed.
Lemma YiE7(o:S)base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev -> (Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args -> ((base=ev/\off=112) \/(o=e/\YiE5 e op ev rec base off site f args)) ->YcQ(YeD op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply YiE6;[exact Fr|exact Mode|]. exact(YiBo input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi6b input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply YiE6;[exact Fr|exact Mode|]. exact(YiBq input ctxt s0 k lower a u e o ev rec Yb4 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi5O op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YLY op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a z addr Reg Key)))) |right No=>Yi5M _(Yi6p input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> &WordKeep)].
+exact(YiBn o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+intros x p ls rt r z At(Ix&Slot)Enter Run Fl.
exact(conj(Yi6Q input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl) (eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply YiE6;[exact Fr|exact Mode|].
exact(YiBk o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
Lemma YiE8 base off input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->evaluate(YeD op,e)=(r,pre) ->YaZ r ->YSL ev base off -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args -> (base=ev/\off=112) \/YiE5 e op ev rec base off site f args) ->rjbL e ev rec pre/\Yj pre base off=Yj a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(Yey a e ev rec Data Ex)as Se.
pose proof(Yed a e ev Data Pb)as Be.
assert(Ae:Y7 e)by(unfold Y7,YaH in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:Yj e base off=Yj a base off)by(unfold Yj;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite<-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(YiE4 base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(reached_trans _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(YiE7 e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.
Lemma YiE9 input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->evaluate(YeD op,e)=(r,pre) ->YaZ r ->rjbL e ev rec pre/\Yj pre ev 112=Yj a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(YiE8 ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End QcP1.
Module QcP2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU Qzr Qb1 QT Qaw QbZ QaF Qao QaG QfE QbI Qah Qgy Qtj Qqe QsJ QQ Qac QWy QcMN QcOx Q1E QcMO QVb QcOy QcOz Qai QJ Qab QcP1 QY QaL QN QG QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiEA input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->evaluate(YeD op,e)=(None,pre) ->Y0o a pre ev bs tx msg fence first/\ Yd2 pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(YiE1 op e pre Op Me Prefix)as(site&x&args&ls&rt&rv&z&At&Yes&Here&En&Run&Data&Dom&Byte&_).
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi7m input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(YsY a u e x z Yb4 _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz&Rp).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:YE e ev)by(unfold YE;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi5N op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt Op Me Fr Ev At Yes Here En Ix(YLY op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a x addr Reg Key)))as(addr&Key&Arg).
set(c:=set_locals ls(dec_clock x))in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YiDx start c lower M(Yab _ _ _ D)U P Hit(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(YiE9 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack&_) &_) &_).
destruct(YiDz c z pre ev rec rv(path_mapped _ _ _ _ M Hit)Ac Run Data Stack Gap)as(sp&Sp&Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(Ymg bs tx msg fence first x c addr(proj2 Enter)Key)as Kc.
destruct(YiE2 input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp D Hit U P Run Lz Fr Sp Cap(proj1 Lay)Arg Kc(YfE x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass&Tz).
split.
- exact(YIy a x pre ev bs tx msg fence first(conj Keep Reg) (YIy x c pre ev bs tx msg fence first Enter(YIy c z pre ev bs tx msg fence first Pass(Yi7D z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(YiT z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(YiDy op e pre Op Me Prefix),(f_equal(@globals _ _)Fe:globals e=globals a);exact Log.
Qed.
End QcP2.
Module QIp.
Import Qdm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU Qb1 QT QbZ QaF Qao QfE QbI Qah Qqe QQ Qac QVb QcP2 Qai QJ Qab Qbfy QY QaL QN QG QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiEB input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->Ybw pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YghG h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YiEA input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)as((Cells&Reg) & (R&_&Reads) &Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b&p&r&n' &bo' &ar&tx' &lg&tag&m&f&j&R' &_&Order&Linked).
assert(Tables:Ybw pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct R' as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts' &_).
rewrite Ts in Ts';injection Ts' as<-.
exact(conj R(conj Reads(conj Order Linked))). }
destruct(YLY 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Cells)(fun pm addr Ptr Field Key=>Ymg bs tx msg fence first a pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End QIp.
Module QcP3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites Qa6 RunInvCont QiQ.
Import Qo0 SiteEm.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition stmark(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _|panLang.Store32 _ _=>true|_=>false end.
Definition YiEC:=map strlit["alloc";"heap_release";"trap_with"].
Definition sf(f:funname):bool:=memb f YiEC.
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
Import QJ QN QT Qao Qaa ProtectedGlobal QcK Qj6 SiteTracker Qco QZ.
Import panSem.
Import Qj6 Qdu QG QpX.
Import QRT QQ3 QyY QN QT Qac QZ ProtectedGlobal Qat Qae Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN Qav Qch QcK Q2i QJ.
Import SiteTracker Qr6 Qjk QCz.
Import lemmas.
Import QT QN Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ Qaa Qac Qef.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3 Qbz Qco.
Import alignment.
Import alist.
Import QG QT QN QZ Qfx QaI QJ Qa5 QaR Qab.
Import Qao Qaa FrameIterationWork.
Import QaZ Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 Qco QcK Qac.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Qzs QZ QsH Qao Qef Qae QN QT QJ Qac Qab.
Import Qto Qj6 Qke Qav Qco.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN Qbz QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qac.
Import Qef Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg Qav Qbz.
Import Classical.
Import Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs.
Import QhT QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QbRI QEg.
Import QPR Qye QsH SiteTracker QbR1 Qzs ProtectedGlobal.
Import QaP QbRM QbRN Qto QRs QiV Qav.
Import Qeg.
Import Q73 Qae QbRb Qac Qaa Qbr QaR QaI QbF Qa3 QO2 QPC Qof Qsu QbJ Qao QBm.
Import Qr6 Qbz Qco Qj5 QUU Qjk QEN Qada.
Import FrameIterationWork Qa5 QZ Qab Qcw Qer QJ QN QG QT.
Import QaZ QaX.
Import ffi.
Import Qom QaMh Qjk QCy Qcw QAm.
Import ProtectedGlobal.
Import QjF QbJ QZ QrT Qa6.
Import MessageFields Qaa.
Import Qa2j QaA7 QaA6 Qw4 QaZ Qs2.
Import Qo0 SiteEm Qav.
Import Qa5.
Import Qco Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 QsH Qao QqB Qbb Qye QlW Qab.
Import QeN SiteTracker.
Import Qzs QaN QJ QN QT Qa3D.
Import Qch QbfW EndsPush QcP3 QPR QbRN QbRM QbRI Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition fd_if:=match Yef with Seq a _=>a|_=>panLang.Skip end.
Definition YiED:=match Yef with Seq _ b=>b|_=>panLang.Skip end.
Definition YiEE:=match fd_if with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YiEF:=match fd_if with If _ a _=>a|_=>panLang.Skip end.
Definition fd_msg:=match fd_if with If _ _ b=>b|_=>panLang.Skip end.
Definition YiEG:=match fd_msg with Seq a _=>a|_=>panLang.Skip end.
Example fd_shapes:Yef=Seq fd_if YiED/\fd_if=If YiEE YiEF fd_msg/\fd_msg=Seq YiEG Ys8.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example fd_ends:ends_push YiEF=true/\ends_push YiEG=true.
Proof. vm_compute;split;reflexivity. Qed.
  Definition sfm(f:funname):bool:=memb f[strlit "min"].
Example sfm_table:forallb(YaG stmark sfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiEH {F}(x z:state 64 F)args p ls rt r a:code x=Yi ->QJ.entry_call x(strlit "min")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->memory z a=memory x a.
Proof.
intros C En Run;pose proof(entry_body x _ _ p ls rt C En)as ->.
pose proof(YeL _ _ sfm_table _ _ _ _ _ _ C En eq_refl)as Xb.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
assert(Sep:Yfs(bodyof(strlit "min"))(set_locals ls(dec_clock x))a).
{ split.
- intros e value s dst v R;pose proof(YaS stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N.
- intros e value s dst R;pose proof(YaS stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N. }
exact(YhB _ _ a Ce Sep(bodyof(strlit "min"),set_locals ls(dec_clock x))(reached_root _ _)ltac:(vm_compute;reflexivity)r z Run).
Qed.
  Lemma YiEI(fin m w:state 64 HostMemory.HostMemory)child rec parent prev:YFf fin child rec parent prev ->lreach(Yh guestFn_finish_child)fin Ys8 m ->evaluate(Ys8,m)=(None,w) ->memory w(parent+n2w 16)%w=memory m(parent+n2w 16)%w.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)P E.
pose proof(path_mapped _ _ _ _ H1(Yaa _ _ _ _ P))as Mm.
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
assert(En:QJ.entry_call m(strlit "min")[Var Local(strlit "out_size");YlK 128]b ls rt)by exact(ex_intro _ vs(conj A(conj L Ck))).
assert(Kc:memory c(parent+n2w 16)%w=memory m(parent+n2w 16)%w)by exact(YiEH m z _ b ls rt _ _(proj1 Mm)En Run).
pose proof(lrs _ _ _ _ _ _ P(l_cont _ _ _ _ _ m b ls rt val z En Run ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)])))as Pc.
change(memory last(parent+n2w 16)%w=memory m(parent+n2w 16)%w);rewrite<-Kc.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(eval c _)as[[[g]| | ]|]eqn:G;try discriminate Body.
pose proof(lrs _ _ _ _ _ _ Pc(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,Body.
- destruct(YggO c last _ _ Body)as(vs2&b2&ls2&rt2&v2&u2&A2&L2&Ck2&Run2& ->).
assert(Cc:code c=Yi)by(unfold c;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mm))).
assert(En2:QJ.entry_call c(strlit "memcpy")_ b2 ls2 rt2)by exact(ex_intro _ vs2(conj A2(conj L2 Ck2))).
destruct(Yg6n c _ b2 ls2 rt2 Cc En2)as(d&src&n&Av).
destruct(Yg6p fin c copy_call _ rec parent prev fp H1 H3 H4 H7 H25 H26 H27 H28 H29 H9 H30 Pb ltac:(split;reflexivity)d src n Av)as(Bd&Nb&Db).
change(memory u2(parent+n2w 16)%w=memory c(parent+n2w 16)%w).
apply(Yg6d c u2 _ b2 ls2 rt2 _ prev prev d src n Cc En2 Av Nb Db Run2).
destruct H7 as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia.
- rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;reflexivity.
Qed.
  Theorem YiEJ(fin ds w:state 64 HostMemory.HostMemory)child rec parent prev:YFf fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8) ->lreach(Yh guestFn_finish_child)fin fd_if ds ->evaluate(fd_if,ds)=(None,w) ->exists sp cap,Yj fin parent 16=panSem.Word sp/\Yj fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\ Yj w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr P E.
destruct(YggP fin child rec parent prev EF Cr)as(sp&cap&S&C&Room&Site).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
destruct fd_shapes as(_&Fi&Fm).
rewrite Fi in P,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval ds YiEE)as[[[g]| | ]|]eqn:G;try discriminate E.
pose proof(lrs _ _ _ _ _ _ P(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,E.
- exact(YggL _ fin parent sp Site(YiEF,ds)Pb(proj1 fd_ends)w E).
- rewrite Fm in Pb,E.
destruct(Ya1 _ _ _ _ E)as(m1&Ea&Ec).
pose proof(YggL _ fin parent sp Site(YiEG,ds)(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))(proj2 fd_ends)m1 Ea)as Hm.
pose proof(lrs _ _ _ _ _ _ Pb(l_seqr _ _ _ _ Ea))as Pc.
unfold Yj in*;rewrite(YiEI fin m1 w child rec parent prev EF Pc Ec);exact Hm.
Qed.
End QcP4.
Module QcP5.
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
Import QGW.
Import Parameters.
Import QzX QPC Qye.
Definition YiEK:prog 64:=Seq(Call(Some(None,None))(strlit "pc_add")[Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition YiEL:=Y4h(strlit "scratch_release")(Yb5K(local_mark(strlit "child_mark"))).
Definition YiEM:=Y4h(strlit "frame_mem_release")(Yb5K(local_mark(strlit "child_mem_mark"))).
Example finish_arena_code:Yjx=Seq YiEL(Seq YiEM YiEK).
Proof. reflexivity. Qed.
End QcP5.
Module QcP6.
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
Import QJ QN QT Qao ProtectedGlobal Qag QcK Qj6 Qcl SiteTracker QZ QzX.
Import panSem.
Import Qj6 QcT Qdu QpX.
Import QRT QQ3 QU QN QT QZ ProtectedGlobal Qat Qae Qab Qao.
Import Qb5f Q9O QaP Q9u Qb5g Qb5h QaN Qag QcK Q2i QJ.
Import SiteTracker Qr6 Qjk QCz.
Import lemmas.
Import QT QN QU Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import QZ Qef.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul Qag CoreSites2 QcT SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QT QN QZ Qfx QaI QJ Qa5 QaR Qab Qaz QU.
Import Qao FrameIterationWork.
Import Qer Qag Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK.
Import extra.
Import QtQ.
Import QQ3 QzX.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qjk Qzs QZ Qao Qef Qae QN QT QJ QrP QU Qab Qag Qaz.
Import QSg Qto Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal Qae.
Import Qef Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb QcT SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG Qaz QKo QbJ QdA QrT Qcl QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 QcT SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 QcT Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qye SiteTracker QbR1 Qzs ProtectedGlobal.
Import QaP Qto QRs QiV.
Import Qeg.
Import Q73 Qae QbRb Qbr QaR Qag Qcl QaI QbF Qa3 QU QrP QO2 QzX QPC Qof Qsu QbJ Qao QBm.
Import Qr6 Qj5 QUU Qjk QEN Qada.
Import FrameIterationWork Qa5 Qaz QZ Qab Qcw Qer QJ QN QT.
Import QaX.
Import ffi.
Import Qom QaMh QCy QAm.
Import QbJ QrT.
Import MessageFields.
Import Qa2j QaA7 QaA6 QBk Qw4 Qs2.
Import Qo0 SiteEm.
Import Qa5.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 QqB Qbb Qab QeN Qzs QaN Qa3D.
Import EndsPush QPR.
Import Qag QDB.
Import QwG Qn5 Qro QDv QGM QdA QcT ProtectedGlobal.
Import QT QN QdP Qp5 Qa6 QlW.
Import QZ QjF QfC Qao Qcl QEN QrP Qsu QJ Qaz Qcw.
Import QCH Qjk QbRa QiV SiteTracker.
Import QbRb QUU Qr6 QGW.
Import QzX QPC Qye QU.
Import QN QT Qe3 QdP Q8U Qa6 Qa0e QfC QrT.
Import GasLimit.
Import Qag Qr6 QCH QcP4 QBA QcP5 QBk Qcl QSg QzX Qye.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition cr_ev:=match YNh with Seq a _=>a|_=>panLang.Skip end.
Definition cr_cur:=match YNh with Seq _(Seq b _)=>b|_=>panLang.Skip end.
Example cr_shape:YNh=Seq cr_ev(Seq cr_cur Yef) /\cr_ev=Assign Global(strlit "ev")(Var Local(strlit "parent")) /\ exists e,cr_cur=Assign Global(strlit "cur_cont")e.
Proof. vm_compute;split;[reflexivity|split;[reflexivity|eexists;reflexivity]]. Qed.
Example fh_checks:no_return cr_ev=true/\no_return cr_cur=true/\no_return fd_if=true/\keeps_key(strlit "ev")Ynd fd_if=true/\YiED=Yjx.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YiEN {F}(w t:state 64 F)rv parent:code w=Yi ->FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent) ->evaluate(YiED,w)=(Some(panSem.Return rv),t) ->memory t(parent+n2w 16)%w=memory w(parent+n2w 16)%w.
Proof.
intros C Ev E.
destruct fh_checks as(_&_&_&_&Tl);rewrite Tl,finish_arena_code in E.
destruct(YdE _ _ _ _ _(Ync YiEL eq_refl)E)as(u&S&Next).
destruct(YdE _ _ _ _ _(Ync YiEM eq_refl)Next)as(v&Fc&Tail).
destruct(Yb5I(strlit "scratch_release")(strlit "scratch_ptr")(Yb5K(local_mark(strlit "child_mark")))w u ltac:(vm_compute;reflexivity)C S)as(m1&_&G1&M1&_).
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C).
destruct(Yb5I(strlit "frame_mem_release")(strlit "frame_mem_ptr")(Yb5K(local_mark(strlit "child_mem_mark")))u v ltac:(vm_compute;reflexivity)Cu Fc)as(m2&_&G2&M2&_).
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Fc)Cu).
unfold YiEK in Tail.
destruct(Yre _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&value&z&Ar&Lr&Cr&Er).
assert(Lp:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lr;rewrite Cv,Lp in Lr;destruct(_&&_)%bool in Lr;[injection Lr as<- _ _|discriminate Lr].
assert(Evv:FLOOKUP(globals(set_locals ls(dec_clock v)))(strlit "ev")=Some(ValWord parent)).
{ change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord parent));rewrite G2,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|].
rewrite G1,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Ev]. }
destruct(YaT0 _ z parent value 16 ltac:(vm_compute;reflexivity)ltac:(discriminate)Evv Cr)as(Mz&_).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;[injection Er as _<-|discriminate Er].
cbn[memory set_locals empty_locals];rewrite Mz;change(memory v(parent+n2w 16)%w=memory w(parent+n2w 16)%w);rewrite M2,M1;reflexivity.
Qed.
  Theorem YiEO(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:YFf fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->exists sp cap,Yj fin parent 16=panSem.Word sp/\Yj fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\ Yj t parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr Run.
pose proof EF as(rd' &cp' &hp' &ew' &b' &sp' &cap' &fp' &_&M&_&Cur&_&G0&_).
destruct(Yg7h fin t rv rec parent Cur G0 Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymr(strlit "parent")YcA eq_refl _ _ _ Pre I);exact Hp).
destruct cr_shape as(Sh&Sev& (e8&Scur)).
destruct fh_checks as(Nev&Ncur&Nif&Kif&_).
rewrite Sh in Rest,Pmid.
destruct(YdE cr_ev _ mid _ _(fun a b x Bad=>no_return_sound(cr_ev,a)Nev _ _ Bad x eq_refl)Rest)as(a1&A1&R1).
destruct(YdE cr_cur _ a1 _ _(fun a b x Bad=>no_return_sound(cr_cur,a)Ncur _ _ Bad x eq_refl)R1)as(ds&A2&R2).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Pmid(l_seqr _ _ _ _ A1))(l_seqr _ _ _ _ A2))as Pds.
assert(Cds:code ds=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cm)).
rewrite Sev in A1;destruct(YfrZ _ _ _ _ A1)as((v1&V1&G1) &_).
cbn[eval]in V1;unfold Ya in Pm;rewrite Pm in V1;injection V1 as<-.
rewrite Scur in A2;destruct(YfrZ _ _ _ _ A2)as(_&K2).
assert(Evds:FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent))by(rewrite K2 by(intro X;vm_compute in X;discriminate X);exact G1).
rewrite(proj1 fd_shapes)in R2,Pds.
destruct(YdE fd_if YiED ds _ _(fun a b x Bad=>no_return_sound(fd_if,a)Nif _ _ Bad x eq_refl)R2)as(w&Ei&Et).
destruct(YiEJ fin ds w child rec parent prev EF Cr(lrs _ _ _ _ _ _ Pds(l_seql _ _ _))Ei)as(sp&cap&S&C&Room&Hw).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
assert(Cw:code w=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Ei)Cds).
assert(Evw:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite(Yap _ _(proj1 active_writer_table)(fd_if,ds)Cds Kif None w Ei);exact Evds).
unfold Yj in*;rewrite Mt,(YiEN w u rv parent Cw Evw Et);exact Hw.
Qed.
End QcP6.
Module Qwx.
Import QaP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qsi Qmt Qgc Qcw QdQ Qly QG.
Import QaX QJ Qac QQ QN QT FrameIterationWork.
Import QZ Qad Qab Qby Qbr QaR Qa5 QaG QbK Qah QoI Qag Qcl Qkd.
Import QY QaI Qao SiteTracker Qae Qr6 Qjk.
Import Qef QcP Ql3 QaZ Qn6 Qkc QvR Qto Ql8 QJ7 QbI QiV QbRU QBW QRs QyT Qs2 QqS Qxy QbS2 QadA Qjx QlG QuQ.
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
Lemma YiEP input ctxt s0 k lower head pre site fin a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->lower+1<=clock pre ->reached QG.entry_call start driver head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->reached QG.entry_call start YR(dec_clock pre) ->follows_route YwW YR(dec_clock pre)YmS site ->child_run YmS site Qcw.finish_body fin ->w2n Yy<=w2n a ->memory fin a=memory(dec_clock pre)a.
Proof.
intros D start(Live&Restore&_)Late H P On At Route Edge High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
assert(Fin:Yl fin=Yl site)by(inversion Edge;reflexivity).
destruct(classic(Y0B(dec_clock pre)))as[Same|Dirty].
- pose proof(YdCw _ site fin(proj1 Mi)Route Fin Same)as E.
change(memory(Yl fin)a=memory(Yl(dec_clock pre))a);rewrite E;reflexivity.
- destruct(YdCv _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact Mi).
change(memory(Yl fin)a=memory(Yl(dec_clock pre))a);rewrite Fin,End,<-Mid.
change(memory ep a=memory mid a).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
+pose proof(Ydwl mid ep(proj1 Mm)Zero Run)as Eq.
change(memory(Yl ep)a=memory(Yl mid)a);now rewrite Eq.
+destruct(YeQ input ctxt s0 k QG.entry_call YR(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child&Ev).
pose proof(Ydwm _ _ _ Route Step)as AtMid.
assert(F:YE fin child).
{ unfold YE;change(FLOOKUP(globals(Yl fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yap _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yl mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(YdG _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YDY mid child)by exact(YVv(dec_clock pre)mid child(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
exact(proj1(proj2(YgMa mid ep child Mm S(Yf1u _ _ child Mid(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))a High).
Qed.
Theorem Y0x input ctxt s0 k lower head(x:state 64 HostMemory.HostMemory)ep en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->lower+1<=clock x ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->reached QG.entry_call start YR(dec_clock x) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en -> (forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a) /\ (forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals en)key=FLOOKUP(globals(dec_clock x))key).
Proof.
intros D start Layout Late H Pre On Iter Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Visit.
split.
- intros a Hi;exact(YiEP input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Hi).
- intros key Key;destruct Key as[<-|[<-|[<-|[<-|[]]]]].
+exact(Ydxt _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ydxt _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ydxt _ _(strlit "cur_cont")ltac:(cbn;tauto)(proj1 Mx)Visit).
+exact(Ydxe _ _(strlit "ev")ltac:(left;reflexivity)(proj1 Mx)Visit).
Qed.
Theorem YiEQ input ctxt s0 k lower head(x en ep:state 64 HostMemory.HostMemory)child rec parent prev(rd cp base sp cap fp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->lower+1<=clock x ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->reached QG.entry_call start YR(dec_clock x) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd -> (((forall a,parent_watch parent prev a ->Yek(w2n a)(globals(dec_clock x))))) -> ((FLOOKUP(globals(dec_clock x))(strlit "ev")=Some(ValWord child))) -> ((FLOOKUP(globals(dec_clock x))(strlit "cur_cont")=Some(ValWord rec))) -> ((memory(dec_clock x)rec=Word parent)) -> ((Yj(dec_clock x)rec 0=panSem.Word parent)) -> ((YH child)) -> ((YH parent)) -> ((w2n child+280<=w2n prev)) -> ((w2n prev+104<=w2n parent)) -> ((scratchStart<=w2n prev)) -> ((Yg1(dec_clock x)parent)) -> ((Yj(dec_clock x)parent 144=panSem.Word rd)) -> ((Yj(dec_clock x)parent 216=panSem.Word cp)) -> (((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev))) -> ((Yj(dec_clock x)parent 8=panSem.Word base)) -> ((Yj(dec_clock x)parent 16=panSem.Word sp)) -> ((Yj(dec_clock x)parent 232=panSem.Word cap)) -> ((w2n sp<w2n cap)) -> ((w2n cap<=1024)) -> ((w2n base+32*w2n cap<=w2n parent)) -> (((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base))) -> ((holds(suspended_output parent rec)(memory(dec_clock x)))) -> ((Yad(dec_clock x)parent)) -> ((FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp))) -> ((w2n fp<=w2n prev)) -> (((forall ds a,lreach(Yh guestFn_finish_child)en Yef ds ->memory ds=memory en ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) -> (((forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16))) -> (((forall ds v a,lreach(Yh guestFn_finish_child)en Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) -> ((YqJ en child)) -> (((forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child))) -> (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev)))) ->YFf en child rec parent prev.
Proof.
intros D start Layout Late H Pre On Iter Route Edge Ven Rlo Rhi X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X18 X19 X20 X21 X22 X23 X24 X26 X27 X28 X29 X32 X33 X35 X36 X37 X38.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct(Y0x input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
assert(Pk:forall off,off<280 ->memory en(parent+n2w off)%w=memory(dec_clock x)(parent+n2w off)%w)by(intros off O;exact(Yg7k(dec_clock x)en parent rec Hi X7 Rlo Rhi off O)).
assert(R0:memory en(rec+n2w 0)%w=memory(dec_clock x)(rec+n2w 0)%w)by exact(Yg7l(dec_clock x)en rec Hi Rlo Rhi 0 ltac:(lia)).
assert(E0:((forall a,parent_watch parent prev a ->Yek(w2n a)(globals en))))by(intros a A;eapply Yg7p;[exact Keys|exact(X0 a A)]).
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
assert(E11:(Yg1 en parent))by exact(Yg7m(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X11).
assert(E26:(holds(suspended_output parent rec)(memory en)))by exact(Yg7o(dec_clock x)en parent rec Hi X7 Rlo Rhi X26).
assert(E27:(Yad en parent))by exact(Yg7n(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X27).
exact(Yg96 input ctxt s0 k en child rec parent prev rd cp base sp cap fp D Ven E0 Men E2 E3 E4 E5 X6 X7 X8 X9 X10 E11 E12 E13 X14 E18 E19 E20 X21 X22 X23 X24 E26 E27 E28 X29 X32 X33 X35 X36 X37 X38).
Qed.
Theorem YiER input ctxt s0 k lower(fin:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->lower<=clock fin ->reached QG.entry_call start Qcw.finish_body fin ->YE fin child ->YH child ->YqJ fin child.
Proof.
intros D start Layout Late Hit Ev Fc.
destruct(proj1(YgMb input ctxt s0 k lower fin child D Layout Hit Late Ev))as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yy,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdAy _ _ _ AR)(conj(YdAy _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yy)with scratchStart;destruct Fc as(L&_);lia.
Qed.
End Qwx.
Module QmJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qa6 RunInvCont.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ ProtectedGlobal.
Import SourceSemantics.
Import asm.
Import QT QjF QbJ QrT QlW Qao Qa6.
Import MessageFields.
Import Qab Qa3 Qa2j QaA7 QaA6 Qw4 Qj6 Qke.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX.
Import QRT QyY ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QT Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QTG Qab.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qr6 Qao SiteTracker QbR1 QJ QT Qzs ProtectedGlobal.
Import QaP QRs QiV Qbr QaX Qeg.
Import Q73 QbRb Qcw.
Import ffi.
Import QT QJ Qom QaMh Qzs Qao Qa3 QCy Qcw QAm.
Import SiteTracker.
Open Scope N_scope.
Lemma YiES(P:Prop){d:Decision P}:P ->bool_decide P=false ->False.
Proof. intros H E;rewrite(proj2(bool_decide_spec P)H)in E;discriminate E. Qed.
  Lemma YiET {F} p(s:state 64 F)q u:lchild p s q u ->forall rp zp rq zq,evaluate(p,s)=(rp,zp) ->evaluate(q,u)=(rq,zq) ->clock zp<=clock zq.
Proof.
intros C rp zp rq zq Ep Eq;destruct C.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
destruct(bool_decide _)eqn:B in Ep;[|exfalso;refine(YiES _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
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
destruct(bool_decide(tag=tag))eqn:B in Ep;[|exfalso;refine(YiES _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
rewrite H1 in Ep;rewrite H3 in Ep.
destruct(bool_decide(shape_of exn=sh))eqn:B2 in Ep;[|exfalso;refine(YiES _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep;rewrite Eq in Ep;injection Ep as _<-;apply N.le_refl.
- destruct H as(vs&A&L&Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(shape_of val=sh))eqn:B1 in Ep;[|exfalso;refine(YiES _ _ B1);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(bool_decide(shape_of val=rt))eqn:B2 in Ep;[|exfalso;refine(YiES _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep.
destruct(evaluate(q,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite<-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _<-;apply N.eq_le_incl;reflexivity.
Qed.
  Theorem YiEU {F} root(s:state 64 F)q u:lreach root s q u ->forall r z rq zq,evaluate(root,s)=(r,z) ->evaluate(q,u)=(rq,zq) ->clock z<=clock zq.
Proof.
intros R;induction R as[|p0 s0 q0 u0 R IH C];intros r0 z rq zq Er Eq.
- rewrite Er in Eq;injection Eq as _<-;apply N.le_refl.
- destruct(evaluate(p0,s0))as[rp zp]eqn:Ep.
pose proof(IH r0 z rp zp Er eq_refl)as A1.
pose proof(YiET _ _ _ _ C _ _ _ _ Ep Eq)as A2.
lia.
Qed.
End QmJ.
Module Qso.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbr QaX Qcw Qeg Qjk.
Import SourceSemantics.
Import lemmas.
Import asm.
Import QPR SiteTracker QE7 QeN QEQ Qr6 Qjk Qzs QJ.
Import QTG Qau QhS QT Qa6 Qao Qbb Qgv Qab Qa7.
Import alignment.
Import Qau QXi Qha QiV.
Import QT QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qa6 RunInvCont.
Import Qo0 SiteEm QiY PlacedSites Qro HandlerFam3 Qul QiQ CoreSites2 Qn5 CoreSites3 Qbb.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import QJ ProtectedGlobal.
Import QT QjF QbJ QrT QlW Qao Qa6.
Import MessageFields.
Import Qab Qa3 Qa2j QaA7 QaA6 Qw4 Qj6 Qke.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel QGO LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import Qau QEc.
Import Qiq QSz QaT QjZ QCy QRp.
Import Qj6 Qdu QpX.
Import QRT QyY ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 Qjk QCz.
Import QT Qao QaI FrameIterationWork QJ Qab.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QTG QEQ Qjk Qab.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel QGO.
Import QEg.
Import QPR Qr6 Qao SiteTracker QbR1 QJ QT Qzs ProtectedGlobal.
Import QaP QRs QiV.
Import Q73 QbRb Qcw.
Import ffi.
Import QT QJ Qom QaMh Qzs Qao Qa3 Qjk QCy Qcw QAm.
Import SiteTracker.
Import QiV.
Open Scope N_scope.
  Lemma prefix_child {F}(e sn:state 64 F):lreach(Yh guestFn_finish_child)e YcA sn ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcA<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfrv _ _ _ NW Rl)as ->.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- exfalso;refine(Yfrt _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
  End Qso.
Module QcP7.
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
Import QaG QJ QN QT Qao Qaa QQ.
Import SiteTracker QY QaU QZ Qac Qab QG.
Import QbL QU Qae Qad Qbv Qr6.
Import Qjk QaI FrameIterationWork Qef QcP Qa5 Qb8.
Import QaR QdQ Ql3 Qn6 Qcw Qkc QvR Qto Quz Qzs Ql8 QsH QrP Q4i Qah Qai QaX QwH Qye QJ7 QbI QiV QbRU QBW QRs Qbr Qgc QcX Qkd QbRZ QbRb QdP Qcn Qh7 QAm QBA QqS QBv QhA Qcs Qs2 Qjx QlG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Import Qwx QBA Qs2 QaP Qaa Qa5 QaR Qcw QY Qto.
Theorem YiEV input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev rd cp hp ew base sp cap fp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcw.finish_body fin -> (forall a,parent_watch parent prev a ->Yek(w2n a)(globals fin)) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->memory fin rec=Word parent ->Yj fin rec 0=panSem.Word parent ->YH child ->YH parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->Yg1 fin parent ->Yj fin parent 144=panSem.Word rd ->Yj fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->Yn fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->Yj fin parent 8=panSem.Word base ->Yj fin parent 16=panSem.Word sp ->Yj fin parent 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) -> (0<w2n(Y8(memory fin)rec 80) ->scratchStart<=w2n(Y8(memory fin)parent 24) /\ w2n(Y8(memory fin)parent 24)+w2n(Y8(memory fin)rec 72)<dimword 64) ->holds(suspended_output parent rec)(memory fin) ->Yad fin parent ->FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev -> (forall ds arm s len,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->YE ds parent -> (arm=Yke \/arm=YlQ) ->evaluate(arm,ds)=(None,s) ->lreach(Yh guestFn_finish_child)fin Ys8 s ->eval s(YlK 128)=Some(ValWord len) ->0<w2n len ->0<w2n(Y8(memory fin)rec 80) ->Yj s parent 24=Yj ds parent 24) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Yir,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)fin Yef ds ->memory ds=memory fin ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj fin parent 16) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Yir,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)fin Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->YqJ fin child -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child) -> (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev)) ->YM0 fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Time Site Order Run M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
destruct(Yg7R fin t rv Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(Wmid:YM0 fin mid parent prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K|NK].
- assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
split.
+intros a A;pose proof(proj1(Yg6f parent prev a FrP Gp A))as Up.
pose proof(Order a A)as Oa;rewrite<-Gsn in Oa.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Ev).
destruct(YgMf input ctxt s0 k lower fin sn mid child rec D Layout Site Ev Cur Rlo FrC(Yaa _ _ _ _ Psn)Fsn Child K Pre ltac:(lia))as(_&KeepMid&_).
rewrite(KeepMid a ltac:(lia)ltac:(right;lia)),Msn;reflexivity.
+exists ew;rewrite(Yg5l sn mid None Csn' Pre),Gsn;exact Emp.
- pose proof(YdCx sn mid NK Pre)as ->.
split;[intros a A;rewrite Msn;reflexivity|exists ew;rewrite Gsn;exact Emp]. }
pose proof(Yg7N fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB)as SW.
destruct(SW mid _ u Pmid Wmid Rest Logic.I)as(Wu& (ew' &Eu)).
split;[intros a A;rewrite Mt;exact(Wu a A)|exists ew';rewrite Gt;exact Eu].
Qed.
Lemma YiEW input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcw.finish_body fin ->YFf fin child rec parent prev ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->YM0 fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Low Reach(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Run.
exact(YiEV input ctxt s0 k lower fin t rv child rec parent prev rd cp hp ew base sp cap fp D Layout Rlo Rch U P Low Reach H0 Run H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38).
Qed.
Theorem YiEX input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory)rv child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start Qcw.finish_body fin ->mapped fin ->YE fin child ->YH child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yj fin rec 0=panSem.Word parent ->Yj fin rec 8=panSem.Word prev ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yek(w2n(rec+n2w 8)%w)(globals fin) ->evaluate(Yh guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev).
Proof.
intros D start Layout U P Low Reach M Act Fc Cur P0 P8 Rlo Rhi Ord Run.
destruct(Yg7h fin t rv rec parent Cur P0 Run)as(sn&mid&u&Psn&Msn&Gsn&Fsn&Csn&Pre&Pmid&Rest&Mt&Ct&Gt&Hr&Hp).
assert(Csn':code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Rm:Ya mid(strlit "rec")rec)by(unfold Ya;rewrite(Ymr(strlit "rec")YcA eq_refl _ _ _ Pre I);exact Hr).
assert(Pm:Ya mid(strlit "parent")parent)by(unfold Ya;rewrite(Ymr(strlit "parent")YcA eq_refl _ _ _ Pre I);exact Hp).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct Fc as(FcL&FcH&FcA).
assert(Mid:Yj mid rec 8=panSem.Word prev).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[K2|NK].
- assert(Ord':Yek(w2n(rec+n2w 8)%w)(globals sn))by(rewrite Gsn;exact Ord).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Csn;exact Act).
destruct(YgMf input ctxt s0 k lower fin sn mid child rec D Layout Reach Act Cur Rlo(conj FcL(conj FcH FcA))(Yaa _ _ _ _ Psn)Fsn Child K2 Pre ltac:(lia))as(_&KeepMid&_).
assert(Off:w2n(rec+n2w 8)%w=w2n rec+8)by(apply Yo;lia).
unfold Yj;rewrite(KeepMid(rec+n2w 8)%w ltac:(lia)ltac:(left;lia)),Msn;exact P8.
- pose proof(YdCx sn mid NK Pre)as ->.
unfold Yj;rewrite Msn;exact P8. }
destruct(Yg7i mid u rec parent prev rv Cm Rm Pm Mid Rest)as(Ev&Cu).
rewrite Gt;exact(conj Ev Cu).
Qed.
Theorem YiEY input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j ->lower<=clock y ->YH parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->Yj(dec_clock x)rec 8=panSem.Word prev ->w2n rec+104<=w2n child ->Yek(w2n(rec+n2w 8)%w)(globals(dec_clock x)) -> (forall mid ep en r z,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl(dec_clock x) ->evaluate(Ye2,YaX(dec_clock x))=(None,mid) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->YFf en child rec parent prev/\Yg7Z en/\ (forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8)) -> (forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)) /\YE y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)) /\ exists en z rv,evaluate(Yh guestFn_finish_child,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z/\ YFf en child rec parent prev/\(forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a).
Proof.
intros D start Layout U P H Pre On Run Ony Step Low FrP Gp Sc Rlo Rhi P8x Rch Ord8 Shared.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Ye8 x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Ymw y)by(destruct(Ye8 y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg7d(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&Out).
assert(Ven:reached QG.entry_call start Qcw.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct Out as[(rv&z&FRun&Fz&Cz)|(exn&z&Raised&_&Ck)]; [|exfalso;assert(Lz:lower<=clock z)by lia;destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before Raised eq_refl Lz)as(_&Room&_);exact(Yg7a en z exn Men Room Raised)].
assert(Lz:lower<=clock z)by lia.
destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before FRun I Lz)as(EF&_&Cr8).
destruct(YiEW input ctxt s0 k lower en z rv child rec parent prev D Layout Rlo Rch U P Lz Ven EF FRun)as(Wz& (ew&Ez)).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(destruct EF as(_&_&_&_&_&_&_&_&_&_&_&Cu&_);exact Cu).
destruct(Yg7j en z rec rv(proj1 Men)CurEn FRun)as(Fz3&Fz4).
assert(M56:memory en(rec+n2w 56)%w=memory(dec_clock x)(rec+n2w 56)%w).
{ apply(YiEP input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia. }
assert(M48:memory en(rec+n2w 48)%w=memory(dec_clock x)(rec+n2w 48)%w).
{ apply(YiEP input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia. }
assert(Rsp:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48))).
{ change(FLOOKUP(globals(Yl y))(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord(Y8(memory x)rec 48)));rewrite Fz4;unfold Y8;rewrite M48;reflexivity. }
assert(R3:FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56))).
{ change(FLOOKUP(globals(Yl y))(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)));rewrite Fz3;unfold Y8;rewrite M56;reflexivity. }
assert(Hi:forall a,w2n Yy<=w2n a ->memory en a=memory(dec_clock x)a)by(intros a Ha;exact(YiEP input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Ha)).
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(P8en:Yj en rec 8=panSem.Word prev).
{ assert(H8:w2n Yy<=w2n(rec+n2w 8)%w)by(rewrite Yo by lia;change(w2n Yy)with scratchStart;lia).
unfold Yj;rewrite(Hi _ H8);exact P8x. }
assert(OrdEn:Yek(w2n(rec+n2w 8)%w)(globals en)).
{ unfold Yek;rewrite(Ydxt _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
rewrite(Ydxt _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit);exact Ord8. }
pose proof EF as(_&_&_&_&_&_&_&_&_&_&EvEn&_&_&G0en&FcEn&_).
destruct(YiEX input ctxt s0 k lower en z rv child rec parent prev D Layout U P Lz Ven Men EvEn FcEn CurEn G0en P8en Rlo Rch OrdEn FRun)as(Evz&Cuz).
assert(R5:YE y parent)by(unfold YE;change(FLOOKUP(globals(Yl y))(strlit "ev")=Some(ValWord parent));rewrite Fz;exact Evz).
assert(R6:FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev))by(change(FLOOKUP(globals(Yl y))(strlit "cur_cont")=Some(ValWord prev));rewrite Fz;exact Cuz).
split.
- intros a A;pose proof(proj1(Yg6f parent prev a FrP Gp A))as Up.
change(memory(Yl y)a=memory(dec_clock x)a);rewrite Fz;change(memory z a=memory(dec_clock x)a);rewrite(Wz a A).
apply(YiEP input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge).
change(w2n Yy)with scratchStart;lia.
- split;[exists ew;change(FLOOKUP(globals(Yl y))(strlit "evm_empty")=Some(ValWord ew));rewrite Fz;exact Ez|split;[exact R3|split;[exact R5|split;[exact R6|split;[exact Rsp|exact(ex_intro _ en(ex_intro _ z(ex_intro _ rv(conj FRun(conj Fz(conj EF(conj Cr8 Hi)))))))]]]]].
Qed.
End QcP7.
Module QcP8.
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
Import QG QT QN QQ Qao QZ QaG QJ Qaf Qa5 QaR Qab QU Qcw Qkd Qjk Qah Qai Qto.
Import SiteTracker Qef Qae Qad QadA QiV Qcd.
Import QcP Qkc QmJ QbxL Qso Qjx QlG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import Qso Qkd Qao.
Theorem YiEZ input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall rec,YgR start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Qcw.finish_body fin ->evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->YE fin child ->YH child ->forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc sn mid Lsn Frame Run.
assert(Lmid:lower<=clock mid)by(pose proof(YiEU _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Lfin:lower<=clock fin)by(pose proof(evaluate_clock _ _ _ _ RunAll);lia).
pose proof(proj1(YgMb input ctxt s0 k lower fin child D Layout Hit Lfin Ev))as R.
pose proof(YVv fin sn child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
assert(NR:YDY mid child).
{ destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YdCx sn mid Other Run)].
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite(prefix_child fin sn Lsn);exact Ev).
exact(proj1(YgMf input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc(Yaa _ _ _ _ Lsn)Frame Child Kind Run Lmid)). }
destruct NR as(hp&a&b&_& (Ac&St&A20&S52&AR&SR&Ap1&Ap2&Ap3)).
right;exists Yy,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(YdAy _ _ _ AR)(conj(YdAy _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n Yy)with scratchStart;destruct Fc as(L&_);lia.
Qed.
Theorem YiEa input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory)r(child parent prev:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall rec,YgR start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Qcw.finish_body fin ->evaluate(Yh guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->YE fin child ->YH child ->YH parent ->w2n child+280<=w2n parent ->Yg1 fin parent ->YrO fin parent prev ->forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\ Yj mid parent 16=Yj fin parent 16/\Yj mid parent 232=Yj fin parent 232/\Yj mid parent 8=Yj fin parent 8.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc Fp Gap Placed Room sn mid Lsn Frame Ch Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
pose proof(Yaa _ _ _ _ Lsn)as Visit.
assert(Lmid:lower<=clock mid)by(pose proof(YiEU _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Csn:code sn=Yi)by(change(code(Yl sn)=Yi);rewrite Frame;exact(YJ _ _ C _ _ Hit)).
assert(Gsn:globals sn=globals fin)by exact(f_equal(@globals 64 _)Frame).
assert(Msn:memory sn=memory fin)by exact(f_equal(@memory 64 _)Frame).
pose proof Placed as(base&sp&cap&fp&top&C8&C16&C232&Le&Cap&Lb&Fit&Tp&Fpt&Lfp&Ord&Top).
pose proof Fp as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:parent_fields fin mid parent).
{ intros i I;pose proof(YfRF i I)as Small.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(YdCx sn mid Other Run);unfold Yj;rewrite Msn;reflexivity. }
assert(A:w2n(parent+n2w i)%w=w2n parent+i)by exact(Qto.frame_offset parent i Fp Small).
assert(O:Yek(w2n(parent+n2w i)%w)(globals sn))by(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]).
assert(High:w2n Yy<=w2n(parent+n2w i)%w)by(change(w2n Yy)with scratchStart;lia).
assert(After:w2n child+280<=w2n(parent+n2w i)%w)by lia.
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Ch;exact Ev).
destruct(YgMf input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc Visit Frame Child Kind Run Lmid)as(_&Keep&_).
unfold Yj;rewrite(Keep(parent+n2w i)%w ltac:(lia) (or_intror After)),Msn;reflexivity. }
destruct(YhGE sn mid(w2n parent)Csn ltac:(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]])Run)as(fp' &sp' &Fp' &Sp' &Ord').
pose proof Fp' as Fm;rewrite(YhGD sn mid None Csn Run),Gsn,Fpt in Fp';injection Fp' as<-.
destruct Ord' as(O1&O2).
split.
{ exists base,sp,cap,fp,sp';rewrite(Fields 8 ltac:(cbn;tauto)),(Fields 16 ltac:(cbn;tauto)),(Fields 232 ltac:(cbn;tauto)).
refine(conj C8(conj C16(conj C232(conj Le(conj Cap(conj Lb(conj Fit(conj Sp'(conj Fm(conj Lfp(conj O1 O2))))))))))). }
split;[exact(YfRP fin mid parent prev Fields Room)|].
split;[exact(YhGG input ctxt s0 k fin sn mid D Hit Lsn Run)|].
split;[exact(Fields 16 ltac:(cbn;tauto))|split;[exact(Fields 232 ltac:(cbn;tauto))|exact(Fields 8 ltac:(cbn;tauto))]].
Qed.
End QcP8.
Module QcP9.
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
Import QaG QJ QT Qao Qaa QQ SiteTracker.
Import QY QaU QZ Qac Qab QG QbL Qae Qad Qbv Qr6 Qjk QaI.
Import FrameIterationWork Qef QcP Qa5 Qb8 QaR QdQ.
Import Ql3 Qn6 Qcw Qkc QvR Qto Ql8 Qah Qai Qcq QaX Qj5 Qa3 QJ7 QbI QiV QbRU QBW QRs Qbr Qgc QcX QbF QgZ Qcn Qh7 QhA Qcs Qxy QaKC QbZ Qu3 QC1 QzM Qtn QdP QcM QcP6 QBC Qjy Qjx.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcP7 Qwx QcP8 QaP Qaa Qa5 QaR Qcw QY Qto.
Theorem YiEb input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j ->lower<=clock y ->YbX start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) -> (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Y8(memory x)rec 48)<=w2n prev) -> (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl(dec_clock x) ->evaluate(Ye2,YaX(dec_clock x))=(None,mid) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en Yef ds ->memory ds=memory en ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev)))))) ->exists child rec parent prev rest root stack fp,YaB x child rec/\nested_frames root stack((child,rec)::(parent,prev)::rest) /\ spill_chain x child rec((child,rec)::(parent,prev)::rest) /\launch_chain start x root rec stack/\parked_banks(memory x)((parent,prev)::rest)=true/\ Yad x child/\FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory x)fp((child,rec)::(parent,prev)::rest)=true/\ (forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y/\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(Y8(memory x)rec 56)) /\YE y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\Yu8 y parent prev/\Yg1 y parent.
Proof.
intros D start Layout U P H Pre On Run Ony Step Low Bx SO SM CB.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Ye8 x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Ymw y)by(destruct(Ye8 y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg7d(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&_).
assert(Ven:reached QG.entry_call start Qcw.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(Y0x input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YE in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YZZ start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yj x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yo by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yj in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yj in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg6i x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&PlP&B&S&C&Rm&Lim&Stop&End&PBp&Fpl&Rlo' &Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z ->YqJ en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0x input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YiER input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YE;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z ->forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0x input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEZ input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YE;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:Yek(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_&_&_& (b9&sp9&c9&fp9&top9&_&_&_&_&_&_&_&T9&F9&_&Fo9&_)) & (bb9&cc9&top8&_&_&T8&Le8&_) &_).
rewrite T9 in T8;injection T8 as<-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yo by lia;lia]]. }
assert(R216:Yj x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z -> (forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0x input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEa input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YE;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(Yg7m(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yj;rewrite(Yg7k(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybs x parent 144)as R144.
destruct(YiEY input ctxt s0 k lower head x y j child rec parent prev D Layout U P H Pre On Run Ony Step Low Fp Gp Sc Rlo Rhi R8 Rhi1 Ord8(fun mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz=>match CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz with conj Mg(conj CMg IC)=>let RC:=RcMake ep en r z Route Edge Ven FRun Lz in let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in let RF:=RfMake ep en r z Route Edge Ven FRun Lz in let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in let EF:=YiEQ input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(conj(YggH en child rec parent prev EF Cr2)Cr8)end))as(W&E&R3&R5&R6&Rsp& (en' &z' &rv' &FRun' &Fz' &EF' &Cr8' &Hi')).
destruct(YiEO en' z' rv' child rec parent prev EF' Cr8' FRun')as(sp0&cap0&S0&C0&Room0&Hz).
pose proof EF' as(_&_&_&_&_&sp1&cap1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&S1&C1&_&Lim1&_).
rewrite C0 in C1;injection C1 as<-.
assert(HBy:exists sp',Yj y parent 16=panSem.Word sp' /\w2n sp'<=w2n(Y8(memory x)parent 232)).
{ exists(sp0+n2w 1)%w;split.
- unfold Yj;change(memory(Yl y)(parent+n2w 16)%w=panSem.Word(sp0+n2w 1)%w);rewrite Fz';exact Hz.
- assert(H232:w2n Yy<=w2n(parent+n2w 232)%w).
{ pose proof Fp as(FpL&FpH&_);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;change(w2n Yy)with scratchStart;lia. }
assert(Cx:Y8(memory x)parent 232=cap0).
{ unfold Y8;change(theWord(memory(dec_clock x)(parent+n2w 232)%w)=cap0);rewrite<-(Hi' _ H232);unfold Yj in C0;rewrite C0;reflexivity. }
rewrite Cx,Yo by(assert(E1:1024<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(R9:Yu8 y parent prev).
{ exists base,cap,(Y8(memory x)rec 48).
split;[unfold Yj;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[unfold Yj;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[exact Rsp|split;[exact(SM rec prev Cr R8)|exact End]]. }
assert(R8p:Yg1 y parent).
{ destruct HBy as(sp' &S' &Le').
destruct SW as[Z|SWc];[exfalso;exact(K Z)|].
unfold Y0k,YcCn in SWc;rewrite !Bool.andb_true_iff,!N.leb_le in SWc.
destruct SWc as((_&_) & ((Lo56&Le56) &_)).
pose proof PlP as(b1&s1&c1&f1&t1&B1&_&_&_&_&Lb1&_).
rewrite B in B1;injection B1 as<-.
assert(Cx:Y8(memory x)parent 232=cap)by(unfold Y8;unfold Yj in C;rewrite C;reflexivity).
rewrite Cx in Le'.
pose proof(SM rec prev Cr R8)as Mp.
exists base,sp',cap,(Y8(memory x)rec 56),(Y8(memory x)rec 48).
split;[unfold Yj;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[exact S'|].
split;[unfold Yj;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[lia|split;[lia|split;[exact Lb1|split;[exact Stop|split;[exact Rsp|split;[exact R3|split;[lia|split;[lia|lia]]]]]]]]. }
exists child,rec,parent,prev,rest,root,stack,fp;repeat(split;[assumption|]);assumption.
Qed.
End QcP9.
Module QcPA.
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
Import QJ QT Qao QQ SiteTracker QaU.
Import QZ Qab QG Qae Qbv Qr6.
Import QaI FrameIterationWork Qa5 QaR QdQ Ql3.
Import Qn6 Qcw Qkc Qto Ql8 Qah Qai Qaw QaX QJ7 QbRU QBW QRs Qbr Qgc QcX Qcn QzM Qgi QdP QcM QA7 Qpf Qjx.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import QcP9 QaP Qa5 QaR Qcw Qto.
Theorem YiEc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(lower+1) ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j ->lower+1<=clock y ->YbX start x -> (forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\ (forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yj x rec 8=panSem.Word prev ->w2n(Y8(memory x)rec 48)<=w2n prev) /\ (forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->Yj x rec 8=panSem.Word prev -> (forall mid ep en r z,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl(dec_clock x) ->evaluate(Ye2,YaX(dec_clock x))=(None,mid) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z -> (((forall ds a,lreach(Yh guestFn_finish_child)en Yef ds ->memory ds=memory en ->evaluate(Ydl,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart))) /\ (((forall ds v a,lreach(Yh guestFn_finish_child)en Yef ds ->evaluate(Ydl,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\ (((forall x args body ls rt,lreach(Yh guestFn_finish_child)en Ydl x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->Yje(set_locals ls(dec_clock x))parent(Yz3 parent prev) /\Yvy x(Yz3 parent prev))))))) ->Yg4v start(lower+1).
Proof.
intros D start Layout U P Res head x y j H Pre On Run Ony Low Bx _ Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEb input ctxt s0 k(lower+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(B:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
pose proof(evaluate_clock _ _ _ _ Run)as Ck.
assert(Cy:clock y<=clock x)by(change(clock y<=clock(dec_clock x))in Ck;unfold dec_clock in Ck;cbn in Ck;lia).
assert(Lx:lower<=clock x)by lia.
assert(Obs:Yd9 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(R4:forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory x(parent+n2w i)%w).
{ intros i I;apply(W(parent+n2w i)%w);right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity]. }
exact(Yg97 start x y lower child rec parent prev rest root stack fp M B U P Lx N Ch L Pk Fm Buf Cy Obs R3 R4 R5 R6 E R8 R9).
Qed.
End QcPA.
Module QQr.
Import Qjx QcP9 QcPA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu Qve Qlt QgG Qe5 QcM QZ Qgi Qhv QaF Qcn FrameIterationWork Qa5 QbU Qam QbR Qbr QaR QaI QjO Qai QaA Qb9 QJ QjP QcKJ Qqg QN QG Qap QiA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
  Definition YiEd {F}(x:state 64 F):=exists child top tail p r,YaI x child top tail/\List.In(p,r)tail/\Yj x r 16=panSem.Word(n2w 2).
Lemma YiEe input ctxt s0 k cut head x y j bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x ->YbE(dec_clock x)y j -> (YiEd x ->Yfk x y bs tx msg fence first) ->YbX start y/\You bs tx msg fence first y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Keys Step Pass.
split;[exact(YiEc input ctxt s0 k cut D Layout U P Res head x y j H Pre On Run Ony Low Bx Cost Step)|].
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEb input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd9 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaI x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(classic(YiEd x))as[Yes|No].
- exact(Yi0N bs tx msg fence first start x y child rec parent prev rest Bx C R5 R6 Obs(Pass Yes)Keys).
- inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
assert(Ct:YaI y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T);injection T as<- <- <-.
exact(Yqp x y parent prev _ _ More(proj1(YqF _ _ _ _ _ Sub))Obs). }
apply(Yi0D bs tx msg fence first y parent prev rest Ct).
intros p r I Tag;exfalso;apply No.
exists child,rec,((parent,prev)::rest),p,r;split;[exact C|split;[exact I|]].
rewrite<-Tag;symmetry;apply Obs;exact(proj1(YqF _ _ _ _ _ Sub) (p,r)I 16 ltac:(cbn;tauto)).
Qed.
Definition YiEf {F}(start head:state 64 F)cut bs tx msg fence first:=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x ->YbE(dec_clock x)y j -> (YiEd x ->Yfk x y bs tx msg fence first) ->YbX start y/\You bs tx msg fence first y.
Definition YiEg {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x -> (YbE(dec_clock x)y j ->YiEd x ->Yfk x y bs tx msg fence first) /\ (~YbE(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->let a:=Ybg(YaX(dec_clock x))pc in ~Ye5 a b ->List.In(w2n b)YfP ->~Ym8 a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->YbX start y/\You bs tx msg fence first y).
Lemma YiEh {F}(start head:state 64 F)cut bs tx msg fence first Live:YiEf start head cut bs tx msg fence first ->YiEg start head cut bs tx msg fence first Live ->Yi0i start head cut bs tx msg fence first Live.
Proof.
intros Cleanup Effects x y j Pre On Run Next Lx Ly Time W Bank Keys Cases.
destruct(Effects x y j Pre On Run Next Lx Ly Time W Bank Keys)as(Pop&Dispatch).
destruct(classic(YbE(dec_clock x)y j))as[C|NC].
- exact(Cleanup x y j Pre On Run Next Time W Bank Keys C(Pop C)).
- destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
exact(Dispatch NC pc b Pc Fetch No Writer Bad Site u Call End).
Qed.
End QQr.
Module QpE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qeb BBCall QbSA QqZ Qlt QgW QZ QbS4 Qhv Qc1 QbR Qkt QqA QbF QjP Qa3 QiA.
Import QcNX QaG.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YiEi {F}(a u:state 64 F)bs tx msg fence first:=forall ev rec tail child fresh m,YaI a ev rec tail ->YaI u child fresh((ev,rec)::tail) ->Yjd u fresh ev rec(n2w 2)m ->exists key,Yj u m 32=panSem.Word key/\ w2n child+280<=w2n(m+n2w 32)%w/\Yci u bs tx msg fence first key.
  Definition YiEj {F}(a u:state 64 F)bs tx msg fence first:=forall key,YiAU a u key ->Yci u bs tx msg fence first key.
Lemma YiEk {F}(a u:state 64 F)bs tx msg fence first:YiAV a u ->YiEj a u bs tx msg fence first ->YiEi a u bs tx msg fence first.
Proof.
intros(c&r&cm&key&Act&Cur&_&_&Slot&Addr&Above&Trace)Hold ev rec tail child fresh m Ca Cu Link.
pose proof Cu as(E&R&_);unfold YE in Act.
rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
rewrite(proj2(proj2(proj2 Link)))in Slot;injection Slot as<-.
exists key;split;[exact Addr|split;[exact Above|]].
exact(Hold key Trace).
Qed.
Lemma YiEl(start a u:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec tail root stack:YaI a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->qbb a ev rec u \/YWx start a a u ev rec tail lower/\YiEi a u bs tx msg fence first ->Yfk a u bs tx msg fence first ->You bs tx msg fence first a ->You bs tx msg fence first u.
Proof.
intros C Nest[((Out&Obs) &_)|((Obs&_&_&child&fresh&kind&m&Et&Ct&_&_&_&NZ&Link&_) &New)]Pass Keys.
- pose proof(proj1 Out)as(E&R&_).
exact(Yi0F bs tx msg fence first a u ev rec tail root stack C Nest E R Obs Pass Keys).
- pose proof(proj1(YqF _ _ _ _ _ Nest))as Links.
pose proof(Yqp a u ev rec _ _(proj2(proj2 C))Links Obs)as Old.
assert(Next:YaI u child fresh((ev,rec)::tail))by exact(conj Et(conj Ct(spill_child u child fresh ev rec kind m _ NZ Link Old))).
refine(Yi0H bs tx msg fence first a u ev rec tail root stack child fresh C Nest Next Obs Pass _ Keys).
intros Tag pm Field.
pose proof Link as(_&_&T&Fld).
rewrite T in Tag;injection Tag as Eq;subst kind.
rewrite Fld in Field;injection Field as<-.
exact(New ev rec tail child fresh m C Next Link).
Qed.
Definition YiEm {F}(a u:state 64 F)(v:N):=List.In v YoZ/\ ((v=244 \/v=250) ->exists z,Yg9D a z v/\u=set_locals(locals a)z) /\ (v=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) /\ (v=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) /\ ((v=240 \/v=245) ->exists z,Y7O a z v/\u=set_locals(locals a)z).
End QpE.
Module Qd7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy QLQ Qlt QgG Qe5 QcM Qqo Qsd QlQ QaF Qcn FrameIterationWork Qa5 QbU Qam Qhy Qbr QaR QaI QjO QaA Qb9 QCI QJ QjP QQr QN QCO Qap QoW QrF QfO QgO.
Import QpE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma Yyj v:List.In v YfP ->v<>86/\v<>87/\~List.In v YfSI/\v<>81/\v<>82/\v<>83/\ v<>243/\v<>253/\~List.In v[55;57;62;94;82;83] /\v<>32.
Proof.
assert(Checked:forallb(fun x=>negb(existsb(N.eqb x)(YfSI++[86;87;81;82;83;243;253;55;57;62;94;32])))YfP=true)by(vm_compute;reflexivity).
intros I;pose proof(proj1(forallb_forall _ _)Checked v I)as N.
apply negb_true_iff in N.
assert(Not:~List.In v(YfSI++[86;87;81;82;83;243;253;55;57;62;94;32])).
{ intro Yes;apply Bool.diff_false_true;rewrite<-N;apply existsb_exists;exists v;split;[exact Yes|apply N.eqb_refl]. }
rewrite in_app_iff in Not;cbn[List.In]in Not|-*;intuition congruence.
Qed.
Lemma YCu {F}(x y:state 64 F)j pc(b:word 8):let a:=Ybg(YaX x)pc in eval x(Ybb(strlit "ev")0)=Some pc ->eval a Yar=Some(ValWord(w2w b)) -> ~Ye5 a b ->List.In(w2n b)YfP ->YrS x y j.
Proof.
intros a Pc Fetch No Writer.
destruct(Yyj _ Writer)as(J&Ji&Ar&LoadN&Wide&Narrow&_).
assert(Bad:YqV(w2n b)=false).
{ destruct(YqV _)eqn:E;[exfalso;apply No;left;exact(YfKQ b E)|reflexivity]. }
assert(Code:forall v,v<256 ->eval a Yar=Some(ValWord(n2w v)) ->w2n b=v).
{ intros v Small Fv;unfold w2w in Fetch;rewrite Fv in Fetch;injection Fetch as Eq.
pose proof(w2n_lt b)as B;change(dimword 8)with 256 in B.
change(dimword 64)with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;lia. }
assert(Other:forall(c:word 8),eval a Yar=Some(ValWord(w2w c)) ->w2n b=w2n c).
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
Definition YPz {F}(a:state 64 F)(v:N):=v=71 \/v=255 \/v=93 \/v=84 \/v=85 \/ (v=49 \/v=63) \/v=59 \/ (v=60/\Yem a) \/ (List.In v YnS/\Yem a).
Definition Yrk(start:state 64 HostMemory.HostMemory)lower:=dispatch_ready 71 YiAg start lower/\ (forall byte,List.In byte YnS ->dispatch_ready byte YiBS start lower) /\ dispatch_ready 255 Yva start lower/\ dispatch_ready 93 Yi1t start lower/\ dispatch_ready 84(Y3E start)start lower/\ dispatch_ready 85(YxL lower)start lower/\ YTQ[60;59]start lower.
Definition YiEn {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x -> (YbE(dec_clock x)y j ->YiEd x ->Yfk x y bs tx msg fence first) /\ (~YbE(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->let a:=Ybg(YaX(dec_clock x))pc in ~Ye5 a b ->List.In(w2n b)YfP ->~Ym8 a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc -> ((YPz a(w2n b) \/List.In(w2n b)YoZ) ->Yfk a u bs tx msg fence first) /\ (~YPz a(w2n b) ->YbX start y -> (YiEm a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiEj a u bs tx msg fence first) /\ (~List.In(w2n b)YoZ ->You bs tx msg fence first y))).
End Qd7.
Module QcPB.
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
Import QbYi QZ Ql5 QlQ QbZ Qaa Qao Q6L QaU Qqf QQ QfH Qac QcOK QcOO QN Qld QbDz Qas Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YiEo {F} base0 off(s t:state 64 F)ev rec err:mapped s ->YH ev ->YSL ev base0 off ->w2n rec+104<=w2n ev ->Y7 s ->child_arena s rec ->YaB s ev rec ->evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->Yj t base0 off=Yj s base0 off.
Proof.
intros M Fr Loc Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfQZ s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdL s u ev rec).
{ apply(Yfwd s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykb List.In]in*;tauto. }
assert(Il:Yj last base0 off=Yj u base0 off).
{ destruct Cases as[->| ->].
- exact(YiCe base0 off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch eq_refl).
- assert(Gu:Y7 u)by(unfold Y7,YaH in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena in*;rewrite Gl;exact Ar).
apply(proj2(YgQV u last rec err Mu Gu Au Branch));destruct Loc as[(-> & ->)|Low];[right|left;lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yj in Il|-*;rewrite(f_equal(@memory 64 _)End:memory t=memory last),Il.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(YiCc ev base0 off _ Fr Loc);lia.
Qed.
Lemma YiEp {F} base0 off(s t o:state 64 F)ev rec r:mapped s ->YH ev ->YSL ev base0 off ->w2n rec+104<=w2n ev ->rjbL o ev rec s ->evaluate(Ybm,s)=(r,t) ->Yah r -> (r=Some(panSem.Return(ValWord(n2w 1))) ->Yj t base0 off=Yj s base0 off) ->Yj t base0 off=Yj s base0 off.
Proof.
intros M Fe Loc Gap((Sen&_) &_&Aen)Run Fl Success.
destruct r as[[| | | |flag|tag err|evt]|];try contradiction Fl.
- destruct(classic(flag=ValWord(n2w 1)))as[->|Rej];[apply Success;reflexivity|].
exact(YiCf base0 off s t ev rec flag M Fe Loc Gap Sen Run Rej).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Ca:child_arena s rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(YiEo base0 off s t ev rec err M Fe Loc Gap Aen Ca Sen Run).
Qed.
End QcPB.
Module QcPC.
Import QaN QcOK.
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
Import QaD Qwd Q5O Qbg6 Qcz Qzr QjN QZ QT Ql5 QU QbZ Qao QfE QGa QaU QDn QGP QDV QSL Qbm QbO3 Qkt Qqf QaN QQ QfH Qbd Qac QcO5 QJ Qab Qaj QcOP QcPB QN QkI QTF QcE.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiEq base off(e t:S)ev rec op r: (op=241 \/op=242) ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off -> (forall pre rr,evaluate(YeD op,e)=(rr,pre) ->YaZ rr ->rjbL e ev rec pre/\Yj pre base off=Yj e base off) ->paid_ready e(Yax op) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r -> (forall en mid,reached(Yh(Yax op))e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->YA8 en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeD op,e)=(None,pre) ->caller_path Yb4 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Yx en=Yx v ->YFr v en ->Yj mid base off=Yj en base off) ->Yj t base off=Yj e base off/\ (forall err,r=Some(Exception evm_tag err) ->YaB t ev rec).
Proof.
intros Op M Fe Gap Loc Prefix Ready Run Fl Success.
set(p:=Yh(Yax op))in*.
assert(Cut:exists tgt reject pay,prefix_target Yb4 nil p=Some tgt/\ tgt=Seq(If YAv reject pay)QGa.after_started/\ QcE.falls_through(If YAv reject pay)=true/\ (reject=YzV \/reject=YCK) /\(pay=cc_pay \/pay=YvG)).
{ unfold p;destruct Op as[->| ->].
- exists YTB,YCK,YvG;destruct call_cut as(C&Sh&Ft);rewrite call_tail_shape in Sh;auto 7.
- exists YTC,YzV,cc_pay;destruct cc_cut as(C&Sh&Ft);rewrite cc_tail_shape in Sh;auto 7. }
destruct Cut as(tgt&reject&pay&Cut0&Sh&FT&Kr&Kp).
assert(PathCase:evaluate(YeD op,e)=(r,t) \/exists u last,caller_path Yb4 tgt u p e/\reached p e tgt u/\evaluate(tgt,u)=(r,last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- destruct(Yg9 _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- change(tag=strlit "EvmErr")in Fl;subst tag.
exact(YEy _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run). }
assert(Flow:YaZ r)by(destruct r;exact Fl||contradiction).
destruct PathCase as[Early|(u&last&Path&Site&Bind)];[destruct(Prefix t r Early Flow)as((B&_) &Pointer);exact(conj Pointer(fun _ _=>proj1 B))|].
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre&Slot).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(K:Yj u base off=Yj e base off)by(unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory u);exact Slot).
rewrite<-K;unfold Yj;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Cases:(exists m,evaluate(If YAv reject pay,u)=(None,m) /\ evaluate(QGa.after_started,m)=(r,last)) \/exists err,evaluate(If YAv reject pay,u)=(Some(Exception evm_tag err),last)).
{ destruct r as[[| | | |rv|tag err|evt]|];try contradiction Fl.
- left;exact(YaE _ _ _ _ _ FT Bind).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(seq_split _ _ _ _ _ Bind)as[H|(_&Throw)];[now left|right;exists err;exact Throw]. }
destruct Cases as[(m&IfRun&TailRun)|(err&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
assert(Tail:YaB m ev rec ->Yj m base off=Yj u base off ->Yj last base off=Yj u base off/\ (forall err,r=Some(Exception evm_tag err) ->YaB t ev rec)).
{ intros St Same;split.
2:{ intros err _;apply(Yey last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)).
exact(proj1(YOh m last m ev rec _ 1 r started_tail_checked Mm Fe Gap(conj St(fun _ _=>eq_refl))TailRun Flow)). }
rewrite<-Same;destruct(YiCN m ev rec base off Fe Gap St Loc)as(Cls&_&Words&Apart&_).
exact(Yf8X _ m last ev rec 1 _ _ started_tail_checked Mm Fe Gap Words Apart Cls TailRun Flow). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
refine(Tail _(YiCi base off u m e ev rec _ None Kr Mu Fe Gap Loc Q IfRun Logic.I)).
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfwu u m e ev rec Mu Fe Gap Q IfRun))).
*exact(proj1(proj1(Yfx5 u m e ev rec Mu Fe Gap Q IfRun))).
+destruct(Yfy6 pay _ _ _ _ Kp(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm&Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
assert(Keep:Yj mid base off=Yj en base off).
{ apply(YiEp base off en mid e ev rec _ Men Fe Loc Gap Ien Call Logic.I).
intro One;rewrite One in Call;refine(Success en mid Inner Ien _ Call pre u tgt Exec Path Data MGen Addresses).
exact(Y5j _ _ e pre u en Exec Inner Data(eq_trans MGen(eq_sym Data))Addresses(Ready _ _ _ Exec Path Data)). }
assert(Km:Yj m base off=Yj u base off).
{ unfold Yj in Keep|-*;now rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),Keep,(f_equal fst MGen:memory en=memory u). }
destruct(classic(flag=ValWord(n2w 1)))as[->|Rej].
*assert(Hs:Ya m(strlit "started")(n2w 1))by exact Sm.
destruct(Y4t m last _ Hs TailRun)as(v& ->).
split;[rewrite(QGa.started_skip m last v Hs TailRun);exact Km|intros err Bad;discriminate Bad].
*refine(Tail _ Km);apply(Yey mid m ev rec(f_equal(@Yx HostMemory.HostMemory)SFm)).
exact(proj1(proj2(Yfwi en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej))).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+split;[exact(YiCi base off u last e ev rec _ _ Kr Mu Fe Gap Loc(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow eq_refl)|].
intros err0 _;apply(Yey last t ev rec(f_equal(@Yx HostMemory.HostMemory)Exit)).
pose proof(conj(proj1 Iu)(proj1(proj2 Iu)))as Q.
destruct Kr as[->| ->].
*exact(proj1(proj1(Yfwv u last e ev rec err Mu Fe Gap Q IfThrow))).
*exact(proj1(proj1(Yfx6 u last e ev rec err Mu Fe Gap Q IfThrow))).
+assert(H:exists en mid,reached p e(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl last=Yl mid).
{ destruct Kp as[->| ->];[exact(YfXK _ _ _ _ err(proj1 Mu)SiteB IfThrow)|exact(YfXX _ _ _ _ err(proj1 Mu)SiteB IfThrow)]. }
destruct H as(en&mid&Inner&MGen&Throw&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof(YiEp base off en mid e ev rec _(path_mapped _ _ _ _ M Inner)Fe Loc Gap Ien Throw eq_refl ltac:(intro Bad;discriminate Bad))as Keep.
split.
*unfold Yj in Keep;now rewrite(f_equal(@memory 64 _)SF:memory last=memory mid),Keep,(f_equal fst MGen:memory en=memory u).
*intros err0 _;apply(Yey mid t ev rec(f_equal(@Yx HostMemory.HostMemory)(eq_trans Exit SF))).
destruct Ien as((Sen&_) &_&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(stkbase&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
exact(proj1(Yfwq en mid ev rec err(path_mapped _ _ _ _ M Inner)Fe Gap Aen Ca Sen Throw)).
Qed.
Definition YiEr(e t:S)ev rec op r Op M Fe Gap:=YiEq ev 112 e t ev rec op r Op M Fe Gap(or_introl(conj eq_refl eq_refl)).
End QcPC.
Module QcPD.
Import QaN Qzr Q5O QcOK Qwd Qbg6 Qbm Qqf.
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
Import QdU Qb1 QZ QT QU QfX QbZ QaF Qao QcNQ QfE QbI Qah QaU QbF8 Qqe QQ QbO QfH Qbd Qac QcO5 Qai QaA QJ Qab Qaj QcPC QcP1 QgM QY QaL QN QG Qap Qf0 QhX Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiEs base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->paid_ready h(Yax op)) ->YSL ev base off -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre rr,evaluate(YeD op,h)=(rr,pre) ->YaZ rr ->rjbL h ev rec pre/\Yj pre base off=Yj a base off) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall en mid,reached(Yh(Yax op))h(Yh guestFn_generic_call)en ->rjbL h ev rec en ->YA8 en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeD op,h)=(None,pre) ->caller_path Yb4 tgt v(Yh(Yax op))h ->Yx pre=Yx v ->Yx en=Yx v ->YFr v en ->Yj mid base off=Yj en base off) ->Yj u base off=Yj a base off.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready Loc PreKeep Success.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Op:op=241 \/op=242 \/op=244 \/op=250)by tauto.
assert(HandlerCase:forall h t' r,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->evaluate(Yh(Yax op),h)=(r,t') ->Yah r ->Yj t' base off=Yj a base off/\ (forall err,r=Some(Exception evm_tag err) ->YaB t' ev rec)).
{ intros h t' r AtH En Run Fl.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:Yj h base off=Yj a base off)by(unfold Yj;now rewrite(f_equal(@memory 64 _)En:memory h=memory a)).
rewrite<-Slot.
refine(YiEq base off h t' ev rec op r Test Mh Fe Gap Loc _(Ready h AtH En)Run Fl _).
- intros pre rr Pre Flow;rewrite Slot.
exact(PreKeep h AtH En pre rr Pre Flow).
- exact(Success h AtH En). }
pose proof(Yix Yz a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY a(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY a(n2w op))=Yi)by exact(proj1 M).
destruct(YiCN a ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(YaD YF Yz a)as(kk&W).
destruct(YgS a u(n2w op)kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(YfXQ _ a _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
pose proof(proj1(HandlerCase h t' _ AtH En HRun Logic.I))as Slot.
change(Yj z base off=Yj a base off).
unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Slot.
- destruct(YfXR _ a _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
destruct(HandlerCase h t' _ AtH En HRun eq_refl)as(Keep&St).
assert(Slot:Yj z base off=Yj a base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t');exact Keep. }
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yey t' z ev rec MGz(St exn eq_refl))as Sz.
pose proof(YI _(YaY a(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
Lemma YiEt input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->paid_ready h(Yax op)) ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
refine(YiEs ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Root Call Low Test Fetch Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Ready(or_introl(conj eq_refl eq_refl))_ _).
- intros h AtH En pre rr Pre Flow.
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
exact(YiE9 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Root AtH Call Low Test Mh En Fe Gap Sx Ba Lay Links W1 W2 Bf RM Targ Pre Flow).
- intros h AtH En en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as At.
destruct(YiA8 input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Root At)(path_mapped _ _ _ _ M At)(proj2(proj2 Live))Fe Gap(proj1(proj1 Live))(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Call ReturnG))ReturnG)as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent.
Qed.
End QcPD.
Module Qht.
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
Import Qg1 QJ QN QG Qmo QcMA QT Qab QaF QQ Qac QcNu QcNw QcNy.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qqe QaL Qb1 QaI Qbr QaR Qa5 FrameIterationWork QcM QaA Qap QbU QCO Qcn BBCopy Qam QjO QbZ Qao.
Import ListNotations.
Import Q3j QLX.
Import QcMB.
Import BBCall BBCopy QcM Qg1 Qsd QaF Qcn FrameIterationWork Qa5 QbU Qam QcJn Qbr QaR QaI QjO QaA QCO QG Qap Qmo Qq3 Qas.
Import Qac QQ QN QJ Qab QbZ Qao QcK8 QbI QqA QbF QcNR QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import BBCall Qbp Qzr QWy QRG.
Import QcMD QcMF QcMH QcMM Q0Q QfE QaG QVb QbWm QdU QgS Q1E QcMN.
Import Qji.
  Import Qq3 QcO2 QcO3 QcO5 QcO6 Qbg6 QY QcO7 Qbfy Qdm QaN Qku Qt9.
Definition YB1(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->exists bs pl rows n bo arr tx log builder msg fence first,Yam a bs pl rows n bo arr tx log builder msg fence first/\ Ybi a ev msg/\YcD bs tx msg fence first x ev/\ (Yad a ev ->Y7(dec_clock x) ->forall h pre,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl(YaY a(n2w(w2n op))) ->evaluate(before_mark Yb4(Yh(Yax(w2n op))),h)=(None,pre) ->lower<=clock pre ->Y0o x pre ev bs tx msg fence first/\ Ybw pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log)).
Lemma YiEu start lower:YB1 start lower ->Yi7q start lower.
Proof.
intros All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap.
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
Qed.
Lemma YiEv start lower:mapped start ->YB1 start lower ->YiBz start lower.
Proof.
intros M All head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb h AtH En pre v tgt Prefix Path Data.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
assert(Op:w2n op=241 \/w2n op=242)by(cbn[List.In]in I;intuition congruence).
destruct(All head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Op ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
assert(Low:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
rewrite Ey in Cut;change(lower<=clock u)in Cut.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Low)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
refine(YZ3 h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mh Fr _ Path Tables Journal _).
- destruct Op as[->| ->];[left|right];reflexivity.
- unfold YE;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLY 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qht.
Module QcPE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgW Qwd QbOP Q5O QGQ QdU QuH Qzr QZ QT Qao QaG QfE Qni QaN QQ Qbd QJ Qaj QcNP QnA QN Qdm Qld Qba.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YiEw {F}(h pre:state 64 F)ev root:=exists bs pl rows n bo arr tx log builder fence first,sourceBase<=w2n bs/\Ybw pre bs pl rows n bo arr tx log builder root fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ exists pm addr,Yj h ev 112=panSem.Word pm/\Yfxz ev(pm+n2w 32)%w/\ Yj h pm 32=panSem.Word addr/\Yj pre pm 32=panSem.Word addr/\ (YcL bs addr \/Yci pre bs tx root fence first addr).
Lemma YiEx(h pre u en:S)ev op root tgt: (op=241 \/op=242) ->mapped h ->YH ev ->YE h ev ->evaluate(YeD op,h)=(None,pre) ->caller_path Yb4 tgt u(Yh(Yax op))h ->reached(Yh(Yax op))h Ybm en ->Yx pre=Yx u ->Yx en=Yx u ->YFr u en ->YiEw h pre ev root ->YiA6 en root.
Proof.
intros Op M Fr Ev Prefix Path Reach Data Same0 Args(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&Low&Tables&Log&Key).
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
destruct(YVB h pre u en ev _ tgt bs tx root fence first Kind M Fr Ev Path Data Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D&_&B&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;split;[exact Low|].
assert(Pass:forall addr,Ycv bs tx root fence first pre addr ->Ycv bs tx root fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx root fence first addr _ K).
intros owns R.
refine(Yjg pre en bs tx root fence first owns R _ _ _ _).
- rewrite D;exact(YbJ _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
split.
- refine(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+rewrite D;exact(YbJ _ _ _ _ Reach).
+rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
split;[exact Log|];exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))).
Qed.
End QcPE.
Module QcPF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QbSE Qg8 BBCopy Qbfy QdU QcM Qku QZ QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QaG QbI Qah QaJ QSl Qcs Qbr QaR QQ QbO QaI QjO Qac QVb Qji Qai QaA QJ QgS Qd7 QcPD Qt9 QY QN Qht QCO QG Qap QnO QfO QlX Qq3 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Import QT Qab Qwd Qbm QfE QcO5 QdU QcP1 QSI QaF QgW Qcd QjG Qaq Qb1 QhX QaL Qqe.
Definition YiEy {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YN site f args ->YiE5 h op ev rec root 32 site f args.
Definition YiEz {F}(a:state 64 F) (op:N)root:= (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre rr,evaluate(YeD op,h)=(rr,pre) ->YaZ rr ->Yj pre root 32=Yj a root 32).
Import QcNQ QcPE.
Definition YiF0 {F}(a:state 64 F) (op:N)ev lower root:=forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->YiEw h pre ev root.
Definition YiF1 {F}(a:state 64 F) (op:N)ev lower root:=YiEz a op root/\YiF0 a op ev lower root.
Lemma YiF2 input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->YhyN a msg ->YiEy a op ev rec msg ->YiEz a op msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Root Writers h AtH En pre rr Exec Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mh.
exact(proj2(YiE8 msg 32 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site AtH Body Low Op Mh En Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec Flow(or_intror(YhyP a msg Root)) (fun site f args W Ne H=>or_intror(Writers h AtH En site f args W Ne H)))).
Qed.
Lemma YiF3 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yrk start lower ->YB1 start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->forall base off,((base=ev/\off=112) \/ (off=32/\YhyN a base/\YiF1 a(w2n op)ev lower base)) ->Yj u base off=Yj a base off.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena base off Mode.
pose proof(YiB0 _ _(YiB2 _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi7p a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Yhc(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycr a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcD bs tx msg fence first a ev)by exact(YfD bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yl h=Yl(YaY a(n2w(w2n op))) ->paid_ready h(Yax(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(YZ3 h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YE;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLY 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycr a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymg bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
destruct Mode as[(-> & ->)|(-> &Root&Pre&Success)].
- exact(YiEt input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready).
- refine(YiEs base 32 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Ready(or_intror(YhyP a base Root))_ _).
intros h AtH En pre rr Exec Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as MhSite.
exact(conj(proj1(YiE9 input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site AtH Body Low Lop MhSite En Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA Exec Flow)) (Pre h AtH En pre rr Exec Flow)).
intros h AtH En en mid Inner Ien Rows Call pre v tgt Prefix CutPath Data MGen Args.
pose proof(reached_trans _ _ _ _ _ _ AtH Inner)as Path.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as Visit.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ CutPath))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAq _ _ _ _ _ CutPath)as(w&RunW&L).
unfold YeD in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia. }
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex))).
exact(proj1(generic_publication_records input ctxt s0 k lower en mid ev rec D Visit(path_mapped _ _ _ _ M Visit) (proj2(proj2 Ien))Fr Gap(proj1(proj1 Ien)) (or_intror Rows)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Path Body Call))Call)base Rows(YiEx h pre v en ev(w2n op)base tgt Lop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))Fr Ev Prefix CutPath Inner Data MGen Args(Success h AtH En pre Prefix Time))).
Qed.
End QcPF.
Module QcPG.
Import QIp Qdm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QdU Qb1 QT QbZ Qan QaF Qao QfE QbI Qqe QVb QcP2 Qai QJ Qab QcPF QaL QN QG QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiF4 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall pre,evaluate(YeD op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybw pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->YiF0 a op ev lower msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
destruct(YiEB input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
exact(conj(N.le_trans _ _ _ Base(proj1 Lay))(conj Tables(conj Journal Key))).
Qed.
End QcPG.
Module QcPH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QNU Qzr Qb1 QZ QT Qp0 QU QLX QbZ QaF Qao QAE QfE QaU Qqe QsJ QQ Qac QcME QRG Qai Qaq QJ Qab Qaj QcOi QY QN QG Qak QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiF5 input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD op)e P ->YN site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeD op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yah res ->Yj fin msg 32=Yj v msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(YsY a u e v fin Yb4 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi6c site=true).
{ unfold Yi6c;rewrite No;destruct site;cbn[YN]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi6n _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(YX9 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(YiDZ input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key D U Saved(reached_trans _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcPH.
Module QcPI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QX4 Qwd QdU QNU Qzr Qb1 QZ QT Qp0 QkW Qoo QLX QbZ QaF Qaa Qao Qcd QAE QfE QbI QaU Qtj Qqe Qqf QsJ QQ QbO QjG Qac QcMS Q1D QWy Qai Qaf Qaq QJ Qab Qaj QcPH QcOi QY QaL QN QkG QG Qak QLi QhX Qas Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiF6 input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yl e=Yl(YaY a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ysf(YeD 241)e P ->YN site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeD 241)e site x ->rjbL e ev rec x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Yj fin msg 32=Yj x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Live Enter Run Fl.
destruct(YsY a u e x fin Yb4 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi6s input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YXH D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi6t _ paid_alive_path _ _ _(YJ _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(YfE z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYb 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
destruct(Yfo x ev rec(proj1(proj1 Live)))as(sp&Spen&SpLo&SpRec).
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yi7S input ctxt s0 k inner fin rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Run Lz Floor _ Order(proj1 Range)(proj2 Range)Arg Ien Spen(proj1 Fe)ltac:(lia))as(_& (Keep&_) &_).
exact Keep.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Ypr(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma YiF7 input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yad a ev ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->forall x p ls rt r z,reached(YeD op)e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YKG f W Ne Nw);contradiction.
- intros x p ls rt r z At _ En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiDb input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiF5 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiF6 input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcPI.
Module QcPJ.
Import Qbm.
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
Import QZ QT QbZ Qao Qcd QbI QGa QaU QbDy QNl Qqf QaN QQ QjG Qbd Qac Qqr Qaq QJ QbD Qaj QcOK QlC QN QG QkI Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiF8 base off(start e t:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off -> (forall pre rr,evaluate(Ydz(Yh f0),e)=(rr,pre) ->YaZ rr ->launch_cell e ev rec base off pre) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh f0,e)=(r,t) ->Yah r -> (forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->Ymy en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yj mid base off=Yj en base off) ->Yj t base off=Yj e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc PrefixCells Sx Bf Ba Run Fl Generic.
assert(K:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f0))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgO[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f0)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
assert(Prefix:forall pre en:S,evaluate(Ydz(Yh f0),e)=(None,pre) ->Yx pre=Yx en ->launch_cell e ev rec base off en).
{ intros pre en Pre Data.
destruct(PrefixCells pre None Pre Logic.I)as(Ipre&Slot).
split;[exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre)|].
unfold Yj;rewrite<-(f_equal fst Data:memory pre=memory en);exact Slot. }
destruct r as[[| | | |ret|tag err|evt]|];try contradiction Fl.
- destruct(YfQX op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Call Logic.I).
destruct(classic(flag=ValWord(n2w 1)))as[Success|Rej].
+unfold Yj;now rewrite(f_equal(@memory 64 _) (One Success):memory t=memory mid).
+pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfwi en mid ev rec flag Men Fe Gap(proj1(proj1 Ien))Call Rej)as(_&Bm).
assert(Sp:YaB post ev rec)by exact(Yey mid post ev rec(f_equal(@Yx HostMemory.HostMemory)Fp)(proj1 Bm)).
destruct(YiCN post ev rec base off Fe Gap Sp Loc)as(Cls&_&Words&Apart&_).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Fp:memory post=memory mid).
exact(Yf8X _ post fin ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Logic.I).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(YfQY op _ e t err Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&Inner&Qg&Throw&End)].
+exact(proj2(PrefixCells t _ Early eq_refl)).
+destruct(Prefix pre en Pre Data)as(Ien&Slot).
rewrite<-Slot,<-(Generic en mid _ Inner Ien Qg Throw eq_refl).
unfold Yj;now rewrite(f_equal(@memory 64 _)End:memory t=memory mid).
Qed.
Theorem YiF9 base off(start e t:S)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off -> (forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(launch_cell e ev rec base off)site f args) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh f0,e)=(r,t) ->Yah r -> (forall en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->Ymy en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yj mid base off=Yj en base off) ->Yj t base off=Yj e base off.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Sx Bf Ba Run Fl Generic.
assert(Ie:launch_cell e ev rec base off e)by(exact(conj(conj(conj Sx(fun a _=>eq_refl))(conj Bf Ba))eq_refl)).
refine(YiF8 base off start e t f0 ev rec r Kind Cs Root M Fe Gap Loc _ Sx Bf Ba Run Fl Generic).
intros pre rr Pre Flow.
exact(YiCS base off start e pre e f0 ev rec rr Kind Cs Root M Fe Gap Loc Writers Ie Pre Flow).
Qed.
End QcPJ.
Module QcPK.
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
Import QZ QT QU QbS4 QfX QbZ QaF Qao Qcd QbI QaU QNl Qqf QQ QjG Qbd QaA Qqr QbF5 Qaq QJ QbD Qab Qaj QcNO QcOK QcPJ QlC QgM QY QN QG Qap QdY Qf0 Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiFA base off(start s t:S)ev rec op: (op=244 \/op=250) ->panSem.code start=Yi ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YSL ev base off ->YaB s ev rec ->Yad s ev ->Y7 s -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY s(n2w op)) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args) -> (forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz s(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY s(n2w op)) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(launch_cell e ev rec base off)site f args) ->evaluate(Yz,s)=(None,t) -> (forall h en mid flag,reached Yz s(Yh guestFn_generic_call)en ->quiet_path s en ->Yx h=Yx s ->rjbL h ev rec en ->Ymy en ->evaluate(Yh guestFn_generic_call,en)=(flag,mid) ->Yah flag ->Yj mid base off=Yj en base off) ->Yj t base off=Yj s base off.
Proof.
intros Op Cs Root Fetch M Fe Gap Loc Sx Bf Ba WW WT Call Generic.
pose proof(Yix Yz s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(Yg9C op Op)as(f0&Kind&Fb).
assert(Tr:forall h,Yl h=Yl(YaY s(n2w op)) ->Yx h=Yx s/\mapped h/\YaB h ev rec/\Yad h ev/\Y7 h).
{ intros h En.
assert(MGh:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(Yl h));rewrite En;exact M|split;[exact(Yey s h ev rec MGh Sx)|split;[exact(Yed s h ev MGh Bf)|]]]].
unfold Y7,YaH in*;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct(YiCN s ev rec base off Fe Gap Sx Loc)as(_&Hand&_).
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w op)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&hnd&Run&Handler&H&_)]).
- destruct(Yeqp _ s _ z op rv Op Cen Hop DL Run)as(h&t' &value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yj t' base off=Yj h base off).
{ refine(YiF9 base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun Logic.I _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yj z base off=Yj s base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
exact Slot.
- destruct(YfX1 _ s _ z op exn Op Cen Hop DL Run)as(h&t' &AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh&Mh&Sh&Bh&Ah).
assert(Keep:Yj t' base off=Yj h base off).
{ refine(YiF9 base off start h t' f0 ev rec _ Kind Cs AtG Mh Fe Gap Loc(WT h f0 Kind AtH AtG En)Sh Bh Ah HRun eq_refl _).
intros en mid flag Inner;exact(Generic h en mid flag(reached_trans _ _ _ _ _ _ AtH Inner)(ex_intro _ f0(ex_intro _ h(conj Kind(conj AtH Inner))))MGh). }
assert(Slot:Yj z base off=Yj s base off).
{ unfold Yj;rewrite(f_equal(@memory 64 _)HEnd:memory z=memory t'),<-(f_equal fst MGh:memory h=memory s);exact Keep. }
destruct(Yfwr start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St&Ot) &Bt).
assert(MGz:Yx z=Yx t')by exact(f_equal(@Yx HostMemory.HostMemory)HEnd).
pose proof(Yey t' z ev rec MGz St)as Sz.
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry u ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_&Words).
unfold Yj;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Words _ Hand);exact Slot.
Qed.
End QcPK.
Module QcPL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb1 QZ QT Qp0 Q3j QLX QbZ QaF Qaa Qao Qcd QS7 Qqe QNl QsJ QQ QjG Qai Qaq QJ QbD Qab QlC QaL QN QG QCE QBB QhX QcNz Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiFB input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->YgC op=f0 ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->let P:=fun v=>Yga v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydz(Yh f0))e(YoC op)z ->Ysf(YoC op)z P) ->Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(Yi3C e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Lay Links W1 W2 P Cb W Ne Here.
intros x p ls rt r z At(Ix&Ptr)Enter Body Fl.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
- pose proof(Yi6J a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site)as Seeds.
assert(Seed:forall x1 p1 ls1 rt1,reached(Ydz(Yh f0))e site x1 ->QJ.entry_call x1(strlit "warm_address")args p1 ls1 rt1 ->Y8Y rec(set_locals ls1(dec_clock x1)))by(intros x1 p1 ls1 rt1 Path Inv;exact(Seeds x1 args p1 ls1 rt1 Path Here Inv)).
split.
+exact(Yg9I input ctxt s0 k lower a u e e ev rec YgO(Yh f0)site args D U Saved Site Rd DRun Low Fe Gap Here Seed x p ls rt r z At Ix Enter Body Fl).
+rewrite<-Ptr;unfold Yj.
apply(YiBd _ e e ev rec site args M Fe Gap Here Seed x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yi6H input ctxt s0 k lower a u e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Here x p ls rt r z At Ix Enter Body Fl)as(Iz&Slot).
exact(conj Iz(eq_trans Slot Ptr)).
Qed.
End QcPL.
Module QcPM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb1 QZ QT Q3j QLX QbZ QaF Qao Qcd QS7 Qqe QNl QQ QjG Qai Qaq QJ QbD Qab QlC QaL QN QG QCE QBB QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qqf QaU QcOK QSI QaQ QcPK QcPL QcPB Qac QbI Qah QcNQ QcMB QbO QY.
Definition YiFC {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yl e=Yl a ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->forall x p ls rt r z,reached(Ydz(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yj z msg 32=Yj x msg 32.
Lemma YiFD base off input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 -> ((base=ev/\off=112) \/ (base=msg/\off=32/\YhyN a msg/\ (exists owns,YZ a bs tx msg fence first owns) /\YiFC a ev rec msg)) ->Yj u base off=Yj a base off.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Mode.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w op)) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6I input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(Yg9I input ctxt s0 k lower a u e e ev rec YgO(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6J a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
assert(Loc:YSL ev base off).
{ destruct Mode as[Ptr|(-> & -> &Root&_)];[left;exact Ptr|right;exact(YhyP a msg Root)]. }
refine(YiFA base off start a u ev rec op Lop(proj1 M)Site Fa Ma Fr Gap Loc Ex Pb Arena WWcb _ Body _).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct Mode as[(-> & ->)|(-> & -> &_&_&Writer)].
2:{ intros x p ls rt r z At(Ix&Slot)Enter Run Flow.
split;[exact(WWcb e f0 Kind Rl Re Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)|].
exact(eq_trans(Writer e f0 Kind Rl Fe site f args Wm Ne Here x p ls rt r z At Ix Enter Run Flow)Slot). }
exact(YiFB input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena RM Lay Links W1 W2 Cbk Wm Ne Here). }
intros h en mid flag At Path _ Live Quiet Run Flow.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YiEp base off en mid h ev rec flag Me Fr Loc Gap Live Run Flow).
intros ->.
destruct(YiA8 input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Run))Run)as(child&cr&cm&_&_&_&_&_&_&_&RootKeep&Parent&_).
destruct Mode as[(-> & ->)|(-> & -> &_& (owns&R) &_)].
- exact Parent.
- exact(RootKeep Quiet a(proj1 Ma)Site Path bs tx msg fence first owns R).
Qed.
Lemma YiFE input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2.
exact(YiFD ev 112 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2(or_introl(conj eq_refl eq_refl))).
Qed.
End QcPM.
Module QcPN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbS8 Qb1 QZ QT Qp0 QU Q3j QLX QcLs QbZ Qcq QaF Qaa Qao QaG QaU QsJ Qmf QQ QjG QbS7 Qac Qbn Qaq QJ Qab Qcv QlC QaL Qls QN Qar Qau QCE Qak QBB Qbmz QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiFF {F}(y z:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first addr v:mapped y ->YE y ev ->YH ev ->Ykx y bs pl rows n bo arr tx log builder msg fence first ev ->Ya y(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,y)=(Some(panSem.Return v),z) ->Yj z msg 32=Yj y msg 32.
Proof.
intros Mx Act Fr(a&b&RM& (fl&Rows) &Links)Key Run.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_&Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yq peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya8 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
pose proof(Bounds fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Low&Span&Top).
assert(Away:Yau(fun c len=>c=fence/\len=w2n first-w2n fence)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(Ygwe y z ev hp a addr v fence(w2n first-w2n fence)Mx Act(conj(Ycm y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run Low Span Top(proj1(YfH _ _)Away _ _(conj eq_refl eq_refl))_ _).
unfold YA;rewrite Yo by(pose proof(w2n_lt first);lia);lia.
Qed.
Theorem YiFG(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->YgC op=f0 ->mapped e ->Yl e=Yl(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydz(Yh f0))e(YoC op)z ->Ysf(YoC op)z P) ->forall site x args p ls rt,reached(Ydz(Yh f0))e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Yj t msg 32=Yj x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
destruct(Yi6J s e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter)as(_&_&_&addr&_&_&_&_&_&Addr&_).
subst f0.
pose proof(Yg9p s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(Yg9T wcall wcx(Yhs op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9Q _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi4w op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi4v op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Yg9Q _ _ _ Here eq_refl))as(Px&Kx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YoT x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as(_&_& (Ev&_) &_&Root).
exact(YiFF(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y4D(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
Import QbI Qqf Qqe QcPM Qai QG Qah QbO QcMB QY.
Definition YiFH {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yl e=Yl a ->forall site f args,(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YN site f args ->forall x p ls rt r z,reached(Ydz(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yj z msg 32=Yj x msg 32.
Lemma YiFI input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFH a ev rec msg ->YiFC a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Code e f0 Kind Rl Fe site f args(YKG f Wm Ne Nw)Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFG a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPN.
Module QcPO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qwd QbS8 Qb1 QZ QT Qp0 QLX QbZ QaF Qao Qcd QAE QfE Qah QaU Qqe QsJ QQ QjG QbS7 Qac QWy QcMD QcMC Qai Qaq QJ Qab Qaj QcP1 QcPF QcPN QY QaL QN QG QCE Qak QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Theorem YiFJ(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yl e=Yl(YaY s(n2w op)) ->YH ev ->YaB s ev rec ->Y7 s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->let P:=fun u=>Yga u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Ysf(YeD op)e P ->forall site x args p ls rt,reached(YeD op)e site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Yj t msg 32=Yj x msg 32.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(Yg9p s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgR9 op Op)as(Cut&Only&Scan&_).
destruct(Yg9T wcall wcx(Yhs op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9Q _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:Ysf(YMl op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi6V op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi6X op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(Yg9Q _ _ _ Here eq_refl))as(Px&Kx).
destruct(Yi6a s e _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl M En Fe Sx Ba RM Links W1 W2 J Cb site x args p ls rt At Here Enter)as(_&_&_&addr&_&_&_&_&_&Addr&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YoT x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)as(_&_& (Ev&_) &_&Root).
exact(YiFF(set_locals ls(dec_clock x))t ev bs pl rows n bo arr tx log builder msg fence first addr rv Mx Ev Fe Root Addr Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y4D(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
Definition YiFK {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YN site f args ->YiE5 h op ev rec root 32 site f args.
Lemma YiFL input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFK a op ev rec msg ->YiEy a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Here.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Other e Rl En site f args W Ne Nw Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me En Fr Gap Ex Arena Layout Links W1 W2)as Cb.
destruct Layout as(Floor&Order&Ix&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFJ a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Me En Fr Ex Arena(proj1 Ix)Links W1 W2 J Cb site x args p ls rt At Here Invo r z Run Flow).
Qed.
End QcPO.
Module QcPP.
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
Import Q0e QDS QQ QJ QN Qae Qas.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
  Lemma YiFM {F}(s t:state 64 F)ret q:mapped s ->evaluate(Yjn,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Y7 z/\(exists hp,Yn z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q) ->memory t q=memory s q.
Proof.
intros M Run Code.
set(P:=fun z:state 64 F=>Y7 z/\(exists hp,Yn z hp/\w2n q+8<=w2n hp) /\memory z q=memory s q).
refine(proj2(proj2(Y31 s t ret P M Run _(fun x H=>proj1 H)_ Code))).
- intros x y G _ _ H;unfold P,Y7,YaH,Yn in*.
rewrite(f_equal snd G:globals y=globals x),(f_equal fst G:memory y=memory x);exact H.
- intros x y(hp&stop& [H T Al[Lo Hi]_ _ _ _ Keep] &Keys&_) ((p&fp&sp& (Ptr&Fp&Sp) &L&_&A&B&C&_&Align) & (v&V&Fit) &Eq).
unfold Yn in H,V;rewrite H in Ptr,V;injection Ptr as<-;injection V as<-.
split.
+exists stop,fp,sp;split.
*unfold YaH;rewrite(Keys(strlit "frame_mem_ptr")), (Keys(strlit "scratch_ptr"))by discriminate;exact(conj T(conj Fp Sp)).
*change(w2n stop<=scratchStart)in Hi.
exact(conj(N.le_trans _ _ _ L Lo)(conj Hi(conj A(conj B(conj C(conj Al Align)))))).
+split;[exists stop;exact(conj T(N.le_trans _ _ _ Fit Lo))|exact(eq_trans(Keep q Fit)Eq)].
Qed.
End QcPP.
Module QcPQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbd6 Qb1 QZ QT Qp0 QU QkW QDS Qav QbZ QaF Qaa Qao QAE QbI Qah Qgy QcLq QcMB QaU Qqe QcLG Q2F Qqf QsJ QQ QbO Qac Qai QbFf Qaq QJ Qab Qaj Qbal QcPP QcPN QlC QY QaL QN QG QCE Qak QBB QLi QhX Qas Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qcd QjG Qbp Qzr QfE Qbd9 QWy QcPO QcP1.
Lemma YiFN mark input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (((op=244 \/op=250) /\YgC op=f0/\mark=YgO) \/ ((op=241 \/op=242) /\Yax op=f0/\mark=Yb4)) ->mapped e ->Yl e=Yl(YaY a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->forall site x args p ls rt r z,reached(before_mark mark(Yh f0))e site x ->YN site(strlit "calculate_delegation_cost")args ->QJ.entry_call x(strlit "calculate_delegation_cost")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U Saved Site Rd DRun Low Kind M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 site x args p ls rt r z At Here Enter Run Flow.
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Shapes:forallb(YaG(Yi3K op)outside_price)(functions guestAst)=true/\ excludes_site(Yi3K op)outside_price(before_mark mark(Yh f0))=true).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)];[exact(price_shapes op Op)|exact(paid_shapes op Op)]. }
destruct Shapes as(Closed&Scan).
pose proof(YaS _ _ Closed _ _ _ _(proj1 M)Scan At)as No.
assert(Shape:price_site site=true/\args=[Var Local(Yhs op)]).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[Yi3K]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark& ->).
assert(Price:Yle x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ Ya x(Yhs op)(ev+n2w 240)%w).
{ destruct Kind as[(Op& <- & ->)|(Op& <- & ->)].
- exact(Yga3 op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark).
- exact(YgaJ op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark). }
destruct Price as((Px&IxX&_) &Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YgZ mark _ _ _ _ _ _ _ _ Rd At Here)as(q&Rq&Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(YO5 x q _ _ _ ls rt Hq Enter))as Cost.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Enter as(vs0&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yi38 en z ex(proj1 Mx)Run). }
refine(YiFM en z rv(msg+n2w 32)%w Mx Run _).
intros pc l sh v y Ex Body.
assert(Rx:reached Yz a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:Ya en(strlit "addr")orig).
{ destruct Enter as(vs&Args&Look&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_&&_)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n Yy<=w2n orig/\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws&Arg&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx:code en=Yi)Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as<-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=Yi),Fc in Look;destruct(_&&_)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:Ya(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
set(inner:=set_locals l(dec_clock en))in*.
pose proof(YiT x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)as(Rm&Cache&Idx).
pose proof(YgUN input ctxt s0 k inner y v lower bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Rm Cache Idx Order Arg0(proj1 Range)(proj2 Range)Body)as(Keep&_).
pose proof(Yi4r input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D(reached_trans _ _ _ _ _ _ Site Rx)U Saved ltac:(lia)Floor Fe ltac:(lia) (YoT x inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px) (YiT x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl)Order Arg0(proj1 Range)(proj2 Range)Body)as(Arena&_&_&_&_&_& (hp&_&_&_&H&_&_&_&_&_&Fit&Top&_) &_).
split;[exact Arena|split;[exists hp;split;[exact H|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|exact Keep]].
Qed.
Definition YiFO {F}(a:state 64 F)ev rec msg:=forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->Yl e=Yl a ->forall site args,YN site(strlit "ext_code_of")args ->forall x p ls rt r z,reached(Ydz(Yh f0))e site x ->rjbL e ev rec x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yj z msg 32=Yj x msg 32.
Lemma YiFP input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFO a ev rec msg ->YiFH a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 Code e f0 Kind Rl Fe site f args Wm Ne.
destruct Wm as[->| ->].
- exact(Code e f0 Kind Rl Fe site args Ne).
- rename Ne into Here.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFN YgO input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low(or_introl(conj Op2(conj Lf eq_refl)))Me Fe' Fr Gap Ex Arena Lay Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.
Definition YiFQ {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->YN site f args ->YiE5 h op ev rec root 32 site f args.
Lemma YiFR input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFQ a op ev rec msg ->YiFK a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Layout Links W1 W2 Other e Rl En site f args W Ne Nw Here.
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Nprice].
2:{ exact(Other e Rl En site f args W Ne Nw Nprice Here). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))as Me.
intros x p ls rt r z At _ Invo Run Flow.
exact(YiFN Yb4 input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low(or_intror(conj Op(conj eq_refl eq_refl)))Me En Fr Gap Ex Arena Layout Links W1 W2 site x args p ls rt r z At Here Invo Run Flow).
Qed.
End QcPQ.
Module QcPR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb1 QT Qoo Q3j QbZ QaF Qao QAE QbI Qah QcMB Qqe QsJ QQ Qac Qai QJ Qab Qaj Qbal QcPQ QlC QY QaL QN QG Qak QBB QLi QhX Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QZ QOQ QaU QRG QWy QcP1 QfE Qzr Qcd QjG Qaq.
Lemma YiFS input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YLs(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Yj z msg 32=Yj x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl(key&Floor&Order& (R&C&Idx) &Addr&Lookup).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(proj1(YgUM input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first key D Rp U P Lz Floor R C Idx Order Addr Lookup Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yin(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiFT input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yad a ev ->Y7 a ->Yam a bs pl rows n bo arr tx log builder msg fence first ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFO a ev rec msg.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 e f0 Kind Rl Fe site args Here x p ls rt r z At Ix Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf);subst f0.
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e _ op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 eq_refl Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YsY a u e x z YgO _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena RM Links W1 W2) (conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiFS input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(YTT input ctxt s0 k lower op' e x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt D U P Op2 Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
Definition YiFU {F}(a:state 64 F) (op:N)ev rec root:=forall h,reached Yz a(Yh(Yax op))h ->Yl h=Yl(YaY a(n2w op)) ->forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YN site f args ->YiE5 h op ev rec root 32 site f args.
Lemma YiFV input ctxt s0 k lower(a u:state 64 HostMemory.HostMemory)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Y7 a ->YfS a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbW a msg 152 ->YbW a msg 160 ->YiFU a op ev rec msg ->YiFQ a op ev rec msg.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Other e Rl Fe site f args W Ne Nw Np Here.
destruct(classic(f=strlit "ext_code_of"))as[->|Nx].
2:{ exact(Other e Rl Fe site f args W Ne Nw Np Nx Here). }
intros x p ls rt r z At _ Enter Run Fl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(YSY input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(YsY a u e x z Yb4 _ site _ args p ls rt r lower Rl Body Low At Here Enter Run)as(Lz&Rp).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Yle e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnL a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe) (conj(Yqc a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
assert(Lx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in T;lia. }
refine(YiFS input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)Enter Run Fl _).
exact(YX9 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site(strlit "ext_code_of")args p ls rt D U P Op Me Fr Floor Order J Cbk Re At Lx(or_introl eq_refl)Here Enter).
Qed.
End QcPR.
Module QcPS.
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
Import QjC Qc20 Qc8a QKa QGC Qbhz QT QU Qan Qgy QbO QxQ Qai QJ QgS QcOh QnN QY Qbi QaL QN Qar QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiFW sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiDX s bs tx key ->Ya s(strlit "addr")key ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->YlM s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yec s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(YpH s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(Ygl s bs tx key(proj2(proj2 Ix))L)as(Tx&Bl).
exact(YhO5 sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time(proj1 Ix)Sponge key Tx Bl Ka). }
set(G:=fun u:state 64 HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first).
assert(Pair:G t/\YlM s t bs tx msg fence first sel).
{ refine(YNH input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>G u/\YlM s u bs tx msg fence first sel)D Visit(reached_root _ _)(conj(proj1 Ix)(Yph s s _ _ _ _ _ sel eq_refl))_ _ _ _ Run).
- intros u v E(R&A);split.
+exact(Ycr u v _ _ _ _ _ _ _ _ _ _ _ _ E R).
+exact(YiN s u v _ _ _ _ _ sel A(Yph u v _ _ _ _ _ sel E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A)Fr;split.
+exact(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+refine(YiN s u v _ _ _ _ _ sel A _).
intros X Ox;split;[exact(YtW u v _ _ _ _ _ _ hp next Ox Fr)|].
intros ptr len q I _ _ Cell.
destruct Ox as(q0&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct Fr as[Ptr _ _ _ _ _ _ _ Keep].
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound).
apply Keep;unfold YA in Cell;lia.
- intros en last v At Fr Ad(R&A)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
pose proof(YoG s en tx 8 20 key Fr TxKey)as Ty.
pose proof(YoG s en bs 72 20 key Fr BlockKey)as By.
split.
+exact(proj1(Ygn7 input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)).
+exact(YiN s en last _ _ _ _ _ sel A(YhYJ sel input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key Ty By(Ad key Ka)R)). }
exact(proj2 Pair).
Qed.
End QcPS.
Module QcPT.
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
Import QbYq QdU Q6E QFk Qd3 Qfb QbZ QaF Qao QSf QFv Qah Qgy QfJ Qtj QQ QbO Qbd Qac QyU QT5 Q0p Qai QJ Qaj QcOh QSI QTt QY QN QkG Q15 QG QkI Qad QcPS Qar QaQ Qan.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiFX input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->forall addr,YmL ev rec addr ->Ye3 ev rec addr ->cellP a ev rec addr(memory a addr) ->(w2n rec<=w2n addr \/(exists root_msg,YhyN a root_msg/\addr=(root_msg+n2w 32)%w) \/ (w2n YG<=w2n bs/\exists owns ptr len,YZ a bs tx msg fence first owns/\ owns ptr len/\w2n msg+176<=w2n ptr/\YA ptr len addr)) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcS a ev rec St)as Floor.
intros addr Clear Hand LiveCell Mode.
refine(YXh Yz a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yx _)E)LiveCell)as I.
destruct(YfD bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygl5 Yz a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q))) (fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y3V stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAe h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y5N a h en ev(YPv a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFy ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(YfE a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YHl true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfo en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YJZ input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YtR en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMm en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKD en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
destruct Mode as[Above|[(root_msg&RootRecord&EqAddr)|(Sponge&owns&ptr&len&R&O&Big&Cell)]].
+exact(YPp en z ev rec addr _ Fr Gap Above Q Stack High).
+subst addr.
destruct(YhyO a root_msg bs pl rows n bo arr tx log builder msg fence first RootRecord Ix)as(Sponge&p&rs&count&b0&ar&lg&tag&f0&j&RootIx).
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(YhyP a root_msg RootRecord).
pose proof(YFy ev bs p rs count b0 ar tx lg tag root_msg f0 j a en(conj A RootIx)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Actual).
destruct(YiDY input ctxt s0 k en z v lower bs p rs count b0 ar tx lg tag root_msg f0 j D Hit U P Get ltac:(lia)Sponge target Query Arg Actual)as(_&Kept&_).
exact(YY5 z ev rec _ _ LowWord Stack(eq_trans Kept(proj2(proj2 Q)))).
+pose proof(Yi5A a en bs tx msg fence first owns R Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
destruct(YiFW(fun _ _=>True)input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re)as(_&Keep).
destruct R as(hp&_&_&_&_&_&HeapTop&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len O)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YA in Cell;change(w2n Yy)with scratchStart in HeapTop;lia).
exact(YY5 z ev rec addr _ LowWord Stack(eq_trans(Keep ptr len addr O Logic.I Big Cell)(proj2(proj2 Q)))).
Qed.
End QcPT.
Module QcPU.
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
Import QdU QZ QbZ QaF Qaa Qao Qgy Qbd Qai QJ QSI QcPT QX5 QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiFY input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd2 a bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first a ev ->Yj u ev 112=Yj a ev 112/\forall root_msg,YhyN a root_msg ->Yj u root_msg 32=Yj a root_msg 32.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
pose proof(YiFX input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Root Fetch Run Low St Fr Gap Ix T)as Both.
split.
- destruct(Y8N a ev rec Fr Gap St)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);left.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros root_msg RootRecord.
assert(LowWord:w2n(root_msg+n2w 32)%w+8<=scratchStart)by exact(YhyP a root_msg RootRecord).
destruct(YWl a ev rec _ Fr Gap St LowWord)as(Clear&Hand&LiveCell).
apply(Both _ Clear Hand LiveCell);right;left;exists root_msg;auto.
Qed.
End QcPU.
Module QcPV.
Import Qjx QcP9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu QcM Qgi Qcn FrameIterationWork Qa5 QbR QaG Qbr QaR QaI Qai QaA QJ QN QG Qap QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
  Lemma YiFZ input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->YbE(dec_clock x)y j ->exists child rec parent prev rest,YaI x child rec((parent,prev)::rest) /\YE y parent/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\ Yd9 x y parent prev/\Yj y parent 112=Yj x parent 112.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiEb input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd9 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaI x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
exists child,rec,parent,prev,rest;refine(conj C(conj R5(conj R6(conj Obs _)))).
apply W;right;exists 112;split;[cbn;tauto|reflexivity].
Qed.
End QcPV.
Module QcPW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qex QZ QT QaF QcX FrameIterationWork Qa5 QbU QqW Qws QeN Qaq QJ QVO QN SiteTracker QRz Qa3 Q6x.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YiFa {F} (s t:state 64 F)p:allcalls(strlit "op_dispatch")p=[] ->lreach p s Yz t ->False.
Proof.
intros Absent At.
pose proof(Yf0 _ _ _ _ _ _ At(conj eq_refl eq_refl:YN Yz(strlit "op_dispatch")[Yar]))as Here.
now rewrite Absent in Here.
Qed.
Local Lemma YiFb {F}(s t:state 64 F)g tail:lreach(If g YahO tail)s Yz t ->eval s g=Some(ValWord(n2w 0)) /\lreach tail s Yz t.
Proof.
intro At;destruct(YdMY _ _ _ _ _ _ At)as[(Impossible&_)|(w&Guard&Branch)].
{ discriminate Impossible. }
destruct(bool_decide(w=n2w 0))eqn:Zero in Branch.
- apply bool_decide_spec in Zero;subst w;exact(conj Guard Branch).
- exfalso;exact(YiFa s t YahO eq_refl Branch).
Qed.
Local Lemma YiFc {F}(s t:state 64 F):lreach Yz s Yz t ->t=s.
Proof.
intro At;destruct(lreach_first _ _ _ _ At)as[(_& ->)|(p&u&Edge&Rest)];[reflexivity|].
unfold Yz in Edge;inversion Edge;subst.
exfalso;exact(YiFa _ _ YwF eq_refl Rest).
Qed.
Theorem YiFd {F}(s caller:state 64 F):lreach YR s Yz caller ->memory caller=memory s/\globals caller=globals s/\ (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygn s ev rec=1).
Proof.
intro At.
change(lreach(Dec(strlit "done")One(Const(n2w 0))(Seq Ye2 Ybq))s Yz caller)in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Impossible&_)|(value&V&Tail)];[discriminate Impossible|].
change(Some(ValWord(n2w 0:word 64))=Some value)in V;injection V as<-.
set(ready:=YaX s)in*.
change(lreach(Seq Ye2 Ybq)ready Yz caller)in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(Impossible&_)|[Selection|(next&_&Finish)]].
{ discriminate Impossible. }
2:{ exfalso;exact(YiFa next caller Ybq ltac:(vm_compute;reflexivity)Finish). }
destruct(YiFb ready caller _ _ Selection)as(Done&RunGuard).
destruct(YiFb ready caller _ _ RunGuard)as(Running&PcDecl).
destruct(lreach_dec _ _ _ _ _ _ _ PcDecl)as[(Impossible&_)|(pc&_&Test)];[discriminate Impossible|].
destruct(YiFb _ _ _ _ Test)as(_&ErrDecl).
destruct(lreach_dec _ _ _ _ _ _ _ ErrDecl)as[(Impossible&_)|(err&_&Call)];[discriminate Impossible|].
pose proof(YiFc _ _ Call)as ->.
split;[reflexivity|split;[reflexivity|]].
intros ev rec Ev Cur.
change(eval ready(zero_guard false(strlit "cur_cont")32)=Some(ValWord(n2w 0)))in Done.
change(eval ready(zero_guard true(strlit "ev")104)=Some(ValWord(n2w 0)))in Running.
change(Ygn ready ev rec=1);unfold Ygn.
rewrite(YayS ready false _ rec 32 Cur Done),(YayS ready true _ ev 104 Ev Running);reflexivity.
Qed.
Lemma YiFe {F}(s:state 64 F)n:YeY s n ->n<=Yayt -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ygn s ev rec=1) ->exists ev gas,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ Yj s ev 64=panSem.Word gas/\w2n gas<=200000000.
Proof.
intros Potential Cap Ready.
destruct(YayF s n Potential)as(ev&rec&tail&Ev&Cur&_&Rank).
pose proof(Ready ev rec Ev Cur)as Running.
change(n=YHP s(ev,rec)+YgY s tail)in Rank.
unfold YHP in Rank;cbn[fst snd]in Rank;rewrite Running in Rank.
destruct(Yj s ev 64)as[gas]eqn:Gas.
unfold Ybk in Rank;rewrite Gas in Rank;unfold Yayt in Cap.
exists ev,gas;repeat split;try assumption;lia.
Qed.
End QcPW.
Module QcPX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy Qe5 QcM QcPW Qet Qcq QaF Qcn FrameIterationWork Qa5 QbU Qam QaG Qbr QaR QaI QaA QJ Qab QjP Qqg Q1x QVO QN Qap Qa3 QkT Q6x.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition YiFf {F}(x:state 64 F):= (exists n,YeY x n/\n<=Yayt) /\ (forall ev,YE x ev ->YdH x ev).
Lemma YiFg {F}(x a:state 64 F):YiFf x ->Yl a=Yl x -> (forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ygn x ev rec=1) ->Yem a/\(forall ev,YE a ev ->YL5(memory a)ev=true) /\ forall op,~YgAa a op.
Proof.
intros((n&P&Bound) &Al)Frame Ready.
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
destruct(YiFe x n P Bound Ready)as(ev&g&Ev&Gas&Cap).
rewrite Ybs in Gas;injection Gas as<-.
destruct(Al ev Ev)as(len&Len&Multiple).
rewrite Ybs in Len;injection Len as<-.
assert(Unique:forall e,YE a e ->e=ev).
{ intros e A;unfold YE in A;rewrite G,Ev in A;now injection A. }
split;[|split].
- intros e A;rewrite(Unique e A),M;unfold Yzc;apply andb_true_iff;split.
+now apply N.eqb_eq.
+now apply N.leb_le.
- intros e A;rewrite(Unique e A),M;exact(Ye23 x ev(Al ev Ev)Cap).
- intros op(e&A&Bad);rewrite(Unique e A),M in Bad;intuition lia.
Qed.
Lemma YiFh {F}(x y:state 64 F)j:evaluate(YR,dec_clock x)=(None,y) ->source_work YF YR(dec_clock x)=Some j -> ~YbE(dec_clock x)y j ->YiFf x ->Yem x/\forall op,~YgAa x op.
Proof.
intros Run W NC Meter.
destruct(YC6 _ _ _ Run W)as[Stop|Ready];[contradiction|].
destruct(YiFg x x Meter eq_refl Ready)as(C&_&Safe).
exact(conj C Safe).
Qed.
Definition YiFi {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop):=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x -> ~YbE(dec_clock x)y j ->forall pc(op:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w op)) ->reached driver head Yz(Ybg(YaX(dec_clock x))pc) -> (List.In(w2n op)YgAY \/w2n op=60 \/List.In(w2n op)YnS) ->YiFf x.
Lemma YiFj {F}(start head:state 64 F)cut bs tx msg fence first Live:YiFi start head cut bs tx msg fence first Live ->Yi0i start head cut bs tx msg fence first Live ->Yi0f start head cut bs tx msg fence first Live.
Proof.
intros Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys Cases.
specialize(Step x y j Past On Run Next Lx Ly Cut W Bank Keys).
destruct(classic(YbE(dec_clock x)y j))as[C|NC];[apply Step;now left|].
destruct Cases as[C|(pc&b&Pc&Fetch&No&Writer&Bad&Site&u&Call&End)];[contradiction|].
destruct Writer as[In|(Range&Failure)].
- apply Step;right;exists pc,b;exact(conj Pc(conj Fetch(conj No(conj In(conj Bad(conj Site(ex_intro _ u(conj Call End)))))))).
- exfalso;exact(proj2(YiFh x y j Run W NC(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch Site(or_introl Range)))(w2n b)Failure).
Qed.
End QcPX.
Module QcPY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdr QaC QbM QbVe QbVf QbW Qat Qeo Qks QZ Qdw Qeh Qaa Qey QQ QrL QcF QpU Qbi QaL QN Qar Qau QayF Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiFk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:mapped s ->YbB s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YbV bs tx log bo arr floor -> (forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YQy bs a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->YbB t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M((hp&old&fresh&warm&L) &Cat)Sub(Before&After&Arr&End&Low)Keys Dom Byte W.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,YQy bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;[assumption|lia]).
assert(G:Ydc s hp(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&A);split;[exact R|].
intros b len x y B Seg;exact(A b len x y(Sub b len B)Seg). }
assert(Lay:YgV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ exact(conj H(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG(conj TG(conj Block(conj Tx(conj Warm(conj G(conj ND(fun b len B=>Bounds b len(Sub _ _ B))))))))))))))))). }
pose proof(YgJK s t bs pl rows n bo arr tx log _ fence first hp _ G Keep)as All.
destruct(YgJI s t bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay Stop Al(conj(N.le_refl _)Max)ltac:(apply Keys;cbn;tauto)ltac:(apply Keys;cbn;tauto)Dom Byte Keep)as(_&_&_&_&_&_&_&_&BG1&TG1&Block1&Tx1&Warm1&_).
split.
- exists hp,old,fresh,warm.
exact(conj Stop(conj Al(conj Max(conj BL(conj TL(conj MF(conj Fst(conj Limit(conj BG1(conj TG1(conj Block1(conj Tx1(conj Warm1(conj(Yls s t hp hp _ _ Gr(N.le_refl _)Dom Byte All)(conj ND Bounds))))))))))))))).
- destruct Cat as(h&parts&records&zones&os&fs&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway).
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybj s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(YhR s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(YhR s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply(All r b len a);[apply in_or_app;now left|exact S|exact C]. }
assert(Grow:w2n hp<=w2n hp)by lia.
assert(Dt:YcV t hp dir parts records zones).
{ refine(Yp0 s t hp hp dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)ltac:(apply Keys;cbn;tauto)_).
intros b len Piece a C.
pose proof(YnP _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yvq s hp dir _ _ _ floor Lists Floor b len Piece).
unfold YA in C;apply Keep;[right|];lia. }
exists hp,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|split;[exact Block1|split;[exact Tx1|]]]].
assert(Key:FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false))by(apply Keys;cbn;tauto).
split;[exact(Yls s t hp hp _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
*intros r I Case;refine(YeLh s t hp hp r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Keep;[right|];assert(i+8<=72)by(cbn in Off;lia);rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- apply(YeLh s t hp hp index Ready Grow Dom Byte).
intros b len a Seg C;pose proof(Ydn s hp index b len Ready Seg).
unfold YA in C;apply Keep;[right|];lia.
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
End QcPY.
Module QcPZ.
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
Import QaC QZ6 QbVe Qat Qdw QaF QQ Qac Qb9 QJ QcPY Qyr QcF QN QG Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Theorem YiFl start a b:mapped start ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 64)) ->evaluate(Yz,a)=(None,b) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbV bs tx log bo arr floor ->L a ->L b.
Proof.
intros M Site Fetch Call Sub Geo((Reg&Links) &ev&rec&Fr&Small&Gap&Stack).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgJH start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Gap Stack Bs ltac:(lia)Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[split|exists ev,rec;auto].
- exact(YiFk a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(path_mapped _ _ _ _ M Site)Reg Sub Geo Keys Dom Byte W).
- assert(Top:w2n fence<=w2n hp)by lia.
refine(Yf1H a b bs tx msg fence first hp hp owns hp 0(w2n bs+72) (proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte(N.le_refl _) (or_intror _)_ Links).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+apply Sub;left;left;right;right;right;right;right;auto.
+intros x Lw Hi _;apply W;[now right|lia].
Qed.
End Driver.
End QcPZ.
Module QcPa.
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
Import QbVj Qg6 QaF QQ Qac Qb9 QJ Qyr QrL Qb4d QcF QN QgC QG Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Lemma YiFm a b:mapped a ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall k,List.In k Yi7 ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->memaddrs b=memaddrs a ->be b=be a -> (forall p,w2n pl<=w2n p ->w2n p+8<=scratchStart ->memory b p=memory a p) ->G a ->G b.
Proof.
intros M Prefix Low Floor Arr Keys Dom Byte W(Reg&Links).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split.
- refine(Yeqm a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n pl)M Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- assert(Top:w2n fence<=w2n hp)by lia. refine(YOt a b bs tx msg fence first hp hp owns hp 0(w2n pl) (proj1 Reg)H _(N.le_refl _) (or_introl Top) (or_intror eq_refl)_ _ Dom Byte Low(or_intror Prefix)_ Links).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros x Lw Hi _;apply W;lia.
Qed.
End Driver.
Theorem YiFn input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop)a b op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->Yk0 op ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->Yh6 start pl ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->let L:=fun s=>(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s) /\Ycp s in L a ->L b.
Proof.
intros D start M Site Ar Fetch Call Digit Prefix Low Floor Arr L(Reg&Stack).
destruct(YgJR input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(St&Keys&_&_&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(conj(YiFm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b(path_mapped _ _ _ _ M Site)Prefix Low Floor Arr Keys Dom Byte W Reg)St).
Qed.
End QcPa.
Module QcPb.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QrL QaC QhH QbM Qgf QbW Qat Qeo Qag Qb4b Qdw Qeh QaF Qa8 Qaz0 QyM Qey QQ Qac Qb9 QJ Qyr QcF Qaz5 Qvm QVq Qbi QaL QN Qar QG Qay Qbx Qgb Qae QbEE Qcu.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YiFo input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall hp,Yn s hp ->w2n hp<=scratchStart ->Ycp s ->Ycp t/\ (forall key,List.In key Yi7 ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->let Live:=fun u=>(YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u) /\Ycp u in Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Live((Reg&Links) &Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YHg s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YD bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YD bs))by(apply YlJ;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
split;[split|exact Post].
2:{ refine(YOt s t bs tx msg fence first hp hp owns(YD bs)64(w2n bs)G H Stop(N.le_refl _)ltac:(right;split;lia) (or_introl Own)_ _ Dom Byte(N.le_refl _) (or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a X Y Off;apply W;lia. }
assert(RowWords:forall items,Ydc s hp owns items ->forall a,YiD bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YA in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yeqk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcF s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YAc s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yeqe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yaf false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(YnP _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yvq s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YA in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydn s hp ix b len Ready Seg).
unfold YA in C;apply W;lia.
Qed.
Theorem YiFp input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->let Live:=fun u=>(YbB u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yaw u) /\Ycp u in Live s ->Live t.
Proof.
intros D start M0 Site Fetch Call Sub End Geo Live State.
refine(YiFo input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes D M0 Site _ Call Sub End Geo State).
intros hp H Max(ev&rec&Fr&Small&Gap&Stack).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct State as(((G&_) &_) &_).
destruct G as(h&old&fresh&warm&L).
change(YHg s bs tx msg fence first h old fresh warm owns)in L.
destruct L as(Ptr&_&HeapMax&BL&TL&MF&Fst&Limit&Bs&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Geo as(_&_&_&TxEnd&Low).
assert(Lower:w2n bs+80<=w2n(YD bs))by(apply YlJ;lia).
destruct(YLx input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y8P input ctxt s0 k s t ev rec kb(YD bs)D Site Fetch Fr Small Gap Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St1)))|split;[exact Keys|]].
intros a X Y Z;apply W;[unfold YUK;lia|lia].
Qed.
End QcPb.
Module Q17.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaC Qlt Qg6 Qat Q70 Qdw QaF QQ Qb9 QJ QcPZ QcPa QcPb QcF QN QgC QG Qay Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Payment.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation Live s P:= ((YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first P packet bytes/\Yaw s) /\Ycp s).
  Lemma YiFq(s t:state 64 F):Live s owns -> (forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->Live s wide ->Live t wide) ->Yfk s t bs tx msg fence first.
Proof.
intros(((Tables&Packet) &Links) &Stack)Pass extra Other.
set(wide:=fun p len=>owns p len \/extra p len).
pose proof(Yrg s bs tx msg fence first owns extra Tables Other)as Both.
exists wide;split;[|intros p len H;now right].
exact(proj1(proj1(proj1(Pass wide(fun _ _ I=>or_introl I) (conj(conj(conj Both Packet)Links)Stack))))).
Qed.
End Payment.
Theorem YiFr input ctxt s0 k a b(op:word 8)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) -> (Yk0 op \/w2n op=64 \/w2n op=92) ->Yh6 start pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (YbB a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw a) /\ Ycp a ->Yfk a b bs tx msg fence first.
Proof.
intros D start M Site Fetch Call Code Digit Bl Floor Arr Sub End Geo Live.
refine(YiFq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
destruct Code as[Ar|[Hash|Temp]].
- exact(YiFn input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op D M Site Ar Fetch Call Digit ltac:(apply Incl,Sub;left;left;right;right;right;right;right;auto)Bl Floor Arr Init).
- unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YiFl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide start a b M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))Geo Init).
- unfold w2w in Fetch;rewrite Temp in Fetch.
exact(YiFp input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes D M Site Fetch Call(fun p len H=>Incl p len(Sub p len H))End Geo Init).
Qed.
End Q17.
Module Q3b.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QfR QZ QT QU QfX QEH QaF Qao QbTA QaU QQ QM4 Qbd QaA Qcp QJ Qab Qaj QlO QrL QcF QjV QgM QN Qacx QbFY Qap QKH Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Variables ev rec:word 64.
Let observe:=fun s=>G s/\Ya6 s ev rec.
Lemma YiFs s t:Yl t=Yl s ->observe s ->observe t.
Proof.
intros Frame((R&Links) &St);split;[split|].
- exact(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame R).
- exact(Ycb s t Frame Links).
- exact(YiC s t ev rec(f_equal(@Yx F)Frame)St).
Qed.
Local Abbreviation keep:=(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Theorem YiFt s t op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->observe z) ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Transfer Call;set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- eapply YiFs with(s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R& (Ez&Cz&Bz&Sz)).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YX6 entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yup entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
eapply YiFs with(s:=u);[exact End|].
exact(conj(keep z u hp Mz Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R)Su).
Qed.
Theorem YiFu s t current target:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->w2n msg+176<=w2n packet ->eval s Yar=Some(ValWord(n2w 71)) ->w2n current+40<=scratchStart ->Yj s ev 112=Word current ->Yj s current 32=Word target -> (forall x u v,reached Yz s(Yh guestFn_get_account)x ->Ya x(strlit "addr")target ->observe x ->evaluate(Yh guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->observe s ->evaluate(Yz,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Fetch Fit Ptr Target Getter Live Call.
pose proof(Yix Yz s s t(n2w 71) (proj1 M) (reached_root _ _)Fetch Call)as At.
set(en:=YaY s(n2w 71))in*.
eapply YiFt;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct YahU as(cost&Route).
pose proof(Yd8R Yz s en(n2w 71)eq_refl dispatcher cost _ Route At)as Leaf.
eapply(Ye1N en fin(n2w 71)YgDf(Yh guestFn_op_selfbalance)r observe(YiFs) (ex_intro _ cost Route)balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)YgDf(@nil(panSem.v 64))=Some(Yh guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached Yz s(Yh guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists[];auto. }
eapply(YfYn _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x(_&St);exact(proj1 St).
- intros x y E;now apply YiFs.
- intros stmt x y o0 fuel Check Mx(R&St)Run0 Flow0.
destruct(Yt1 stmt x y ev rec fuel o0 Check Mx Fr St Run0 Flow0)as(St1&Keys&Low0).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr0&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run0)as(Dom&_&Byte&_).
exact(conj(keep x y hp Mx Owned Room Dom Byte Ptr0(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (fun p B=>Low0 p(N.le_trans _ _ _ B Max))R)St1).
- eapply YiFs with(s:=s);[reflexivity|exact Live].
Qed.
End Driver.
End Q3b.
Module QcPc.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QU QaF QaU Qbm QQ Qbd QaA Qb9 Qcp QJ QaW Qab Q3b QcF QgM QN Qacx Qap Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition YiFv(s:state 64 F)(byte:word 8)lower:=let entry:=YaY s(w2w byte)in forall steps dest fn args ret,Yf6(w2w byte)dispatcher=Some(steps,Some(Seq(panLang.Call dest fn args)(panLang.Return ret))) ->reached Yz s(panLang.Call dest fn args)entry ->forall res z,evaluate(panLang.Call dest fn args,entry)=(res,z) ->YaZ res ->lower<=clock z ->L entry ->L z.
Lemma YiFw s t:Yl t=Yl s ->L s ->L t.
Proof.
intros Same(Reg&ev&rec&Fr&Small&Gap&Stack).
destruct(YiFs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto].
Qed.
Lemma YiFx s(byte:word 8)lower cost p r z:let en:=YaY s(w2w byte)in YiFv s byte lower ->Yf6(w2w byte)dispatcher=Some(cost,Some p) ->YaEY p=true ->reached Yz s p en ->evaluate(p,en)=(r,z) ->Yah r ->lower<=clock z ->L en ->L z.
Proof.
intros en Leaf R Check Here Exec Flow Cut Start.
destruct p;try discriminate Check.
- destruct p1;try discriminate Check;destruct p2;try discriminate Check.
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec;rewrite fix_clock_evaluate in Exec.
lazymatch type of Exec with context[evaluate(?q,en)]=>set(call:=q)in*end.
assert(At:reached Yz s call en)by(eapply reached_child;[exact Here|constructor]).
destruct(evaluate(call,en))as[[x|]u]eqn:E in Exec.
+injection Exec as<- <-;exact(Leaf _ _ _ _ _ R At _ _ E Flow Cut Start).
+assert(T:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
apply(YiFw u z);[|exact(Leaf _ _ _ _ _ R At _ _ E Logic.I T Start)].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(eval u _)in Exec;[destruct(_<=?_)in Exec|];injection Exec as _<-;reflexivity.
- apply(YiFw en z);[|exact Start].
rewrite evaluate_eqn in Exec;cbn[evaluate_body]in Exec.
destruct(FLOOKUP _ _),(eval en e);try destruct(andb _ _)in Exec;injection Exec as _<-;reflexivity.
Qed.
Theorem YiFy s t(byte:word 8)lower:eval s Yar=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->YiFv s byte lower ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->L s ->L t.
Proof.
intros Fetch M Own Room Leaf Call Time(Reg&ev&rec&Fr&Small&Gap&Stack).
set(en:=YaY s(w2w byte)).
assert(In:List.In(N.to_nat(w2n byte))YAJ)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in*;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold YaEZ in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(Yf6(w2w byte)dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(Yly _ _ _ R en(eq_refl:Ya en(strlit "op")(w2w byte)))as(_&Route&_).
pose proof(Yix Yz s s t _(proj1 M) (reached_root _ _)Fetch Call)as At.
assert(Here:reached Yz s p en)by exact(Yd8R _ _ en(w2w byte)eq_refl dispatcher cost _ R At).
destruct(evaluate(dispatcher,en))as[r z]eqn:Run.
assert(Flow:Yah r).
{ destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(w2w byte)k(proj1 M)Fetch Call W)as(y&j&J& [(rv&Ret&_)|(exn&h&Throw&_)]).
- fold en in Ret;rewrite Run in Ret;injection Ret as ->_;exact Logic.I.
- fold en in Throw;rewrite Run in Throw;injection Throw as ->_;reflexivity. }
assert(Cut:lower<=clock z).
{ pose proof(YaP _ _ _ _ At)as T;fold en in T;rewrite Call,Run in T;exact(N.le_trans _ _ _ Time T). }
assert(Start:L en).
{ destruct(YiFs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s en eq_refl(conj Reg Stack))as(G0&S0).
split;[exact G0|exists ev,rec;auto]. }
pose proof(eq_sym Route)as Exec.
apply Bool.andb_true_iff in Check as[Shape _].
destruct(YiFx s byte lower cost p r z Leaf R Shape Here Exec Flow Cut Start)as(Gz&next&cursor&Record&Low&Fits&Sz).
assert(Transfer:forall y o,evaluate(dispatcher,en)=(o,y) ->Yah o ->G y/\Ya6 y next cursor).
{ intros y o Eq _;rewrite Run in Eq;injection Eq as<- <-;exact(conj Gz Sz). }
destruct(YiFt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns next cursor s t(w2w byte)Fetch M Record Low Fits Own Room Transfer Call)as(End&S1).
split;[exact End|exists next,cursor;auto].
Qed.
End Driver.
End QcPc.
Module Qjw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlt QgG Qe5 Qg6 QcM QZ QaF Qcn FrameIterationWork Qa5 QbU Qam QaG Qnh Qbr QaR QQ QaI QjO Qac QaA Qb9 QJ Qaj QlO QjP QQr Qqg Q17 QcPc Qd7 QjK QcF QN Qap Qa3 Qcu.
Import QpE Qeb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiFz {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x -> (YbE(dec_clock x)y j ->YiEd x ->Yfk x y bs tx msg fence first) /\ (~YbE(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->let a:=Ybg(YaX(dec_clock x))pc in ~Ye5 a b ->List.In(w2n b)YfP ->~Ym8 a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc -> (~YPz a(w2n b) ->YbX start y -> (YiEm a u(w2n b) ->(w2n b=240 \/w2n b=245) ->YiEj a u bs tx msg fence first) /\ (~List.In(w2n b)YoZ ->You bs tx msg fence first y))).
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
  Definition YiG0(a:state 64 F) (op:word 8)lower:=forall wide:word 64->N->Prop,(wide=owns \/YPz a(w2n op) \/List.In(w2n op)YoZ) -> (forall p len,owns p len ->wide p len) ->YiFv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower.
Definition YAL(s:state 64 F)lower:=forall a u(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=71 ->Ynu owns a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->L a ->Yfk a u bs tx msg fence first.
  Definition YiG1(s:state 64 F)lower:=forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~Ye5 a op ->List.In(w2n op)YfP ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a(lower+1) ->L a -> (YPz a(w2n op) \/List.In(w2n op)YoZ) ->Yfk a b bs tx msg fence first.
Lemma YiG2(s:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall ev,YE s ev ->Ybk s ev 16=0) ->Ynu owns s ->YAL s lower -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a(lower+1) ->L a ->List.In(w2n op)YfP ->YiG0 a op lower) ->YiG1 s lower.
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light.
destruct(classic(w2n op=71/\Ynu owns a))as[(Byte&Identified)|Missing].
{ exact(Balance a b op At Fetch Byte Identified E Time Live). }
destruct(Yyj _ Writer)as(_&_&Ar&_).
assert(Info:~Yk0 op/\w2n op<>64/\w2n op<>74).
{ unfold Yk0;cbn in Ar|-*;intuition congruence. }
destruct Info as(NotAr&Hash&Ne).
assert(Operands:forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(YeqX a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Blob|[]]];congruence]. }
assert(Different:Yx a<>Yx s).
{
intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,YE a ev ->YE s ev)by(unfold YE;now rewrite Gl).
pose proof Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybk,Yj;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
pose proof(Dispatch a b op At Fetch No NotAr Hash(or_introl Writer)Missing Operands Different E Time Origin Live Writer)as Leaf.
refine(YiFq bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a b Live _).
intros wide Incl Init.
exact(YiFy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a b op lower Fetch(path_mapped _ _ _ _ M At) (Incl packet bytes Owned)Room(Leaf wide(or_intror Light)Incl)E Time Init).
Qed.
Lemma YiG3(start s:state 64 F)lower(I:state 64 F->Prop):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall ev,YE s ev ->Ybk s ev 16=0) ->Ynu owns s ->YAL s lower -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a(lower+1) ->L a ->List.In(w2n op)YfP ->YiG0 a op lower) ->YiFz start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x) ->YiEn start s(lower+1)bs tx msg fence first(fun x=>payment_history L s x/\I x).
Proof.
intros M Owned Room EmptyHead TargetHead Balance Dispatch Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&Other).
destruct Lx as(Lx&_).
split;[exact Pop|].
intros NC pc op Pc Fetch a No Writer Bad At b E End.
split;[intro Light|exact(Other NC pc op Pc Fetch No Writer Bad At b E End)].
assert(Time:lower<=clock b)by(rewrite End in Cut;change(lower+1<=clock b)in Cut;lia).
assert(Live:L a)by exact(YiFw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a eq_refl(proj1 Lx)).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
assert(TimeX:lower+1+1<=clock x)by lia.
assert(Origin:YdR L s a(lower+1))by(exists x;exact(conj Past(conj On(conj TimeX(conj eq_refl(proj2 Lx)))))).
exact(YiG2 s lower M Owned Room EmptyHead TargetHead Balance Dispatch a b op At Fetch No Writer E Time Origin Live Light).
Qed.
End Driver.
Lemma Ymn {F}(Live:state 64 F->Prop)s a lower:YdR Live s a(lower+1) ->YdR Live s a lower.
Proof.
intros(x&Past&On&Time&Eq&Hist).
exists x;exact(conj Past(conj On(conj(N.le_trans _ _ _(N.le_add_r _ _)Time)(conj Eq Hist)))).
Qed.
End Qjw.
Module QcPd.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QgW QaQ Qau QaT Qae.
Open Scope N_scope.
  Lemma YiG4 {F}(s:state 64 F)bs tx msg fence first owns other_bs other_tx f lo key:YZ s bs tx msg fence first owns ->Yci s other_bs other_tx msg f lo key ->Yci s bs tx msg fence first key.
Proof.
intros(hp&_&_&_&P&_&_&_&Lower&Middle&Upper&End&B&T&_) (Al&Floor&X& (h&os&fs&ws&H&A&Max&Fit&_&_&_&_&Bs&Ts&Rest) &Held).
rewrite B in Bs;injection Bs as<-.
rewrite T in Ts;injection Ts as<-.
unfold Yn in H,P;rewrite H in P;injection P as<-.
split;[exact Al|split;[exact Floor|exists X;split;[|exact Held]]].
exists h,os,fs,ws.
exact(conj H(conj A(conj Max(conj Fit(conj Lower(conj Middle(conj Upper(conj End(conj B(conj T Rest)))))))))).
Qed.
End QcPd.
Module QcPe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy Qlt QgG Qe5 QcM QaF Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR QaI QjO QaA Qb9 QJ QjP QcPX QQr QpE Qjw Qd7 QN Qap.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcPd QcNW QaQ Qab Qb3.
Definition YiG5 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->Live x ->Live y ->cut<=clock y ->source_work YF YR(dec_clock x)=Some j ->YbX start x ->You bs tx msg fence first x -> (YbE(dec_clock x)y j ->YiEd x ->Yfk x y bs tx msg fence first) /\ (~YbE(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) ->let a:=Ybg(YaX(dec_clock x))pc in ~Ye5 a b ->List.In(w2n b)YfP ->~Ym8 a(w2n b) ->reached driver head Yz a ->forall u,evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->YbX start y -> (w2n b=240 \/w2n b=245) ->YiEm a u(w2n b) ->YiAT a u msg).
Lemma YiG6 {F}(a:state 64 F)v:List.In v YfP ->~YPz a v ->~List.In v YoZ -> (v=60 \/List.In v YnS) /\~Yem a.
Proof.
intros In Heavy Outside.
assert(Range:v=60 \/List.In v YnS).
{ unfold YPz in Heavy;unfold YfP in In;unfold YoZ in Outside.
unfold YnS;cbn[List.In]in In,Outside|-*.
repeat destruct In as[Eq|In];try contradiction;subst v;tauto. }
split;[exact Range|intro Ready;apply Heavy;unfold YPz;tauto].
Qed.
Lemma YiG7 {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop): (forall y,Live y ->exists owns,YZ y bs tx msg fence first owns) ->YiFi start head cut bs tx msg fence first Live ->YiG5 start head cut bs tx msg fence first Live ->YiFz start head cut bs tx msg fence first Live.
Proof.
intros Tables Meter Step x y j Past On Run Next Lx Ly Cut W Bank Keys.
destruct(Step x y j Past On Run Next Lx Ly Cut W Bank Keys)as(Pop&New).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad At u Body End Heavy By.
split.
- intros Launch Create key Trace.
pose proof(New NC pc b Pc Fetch No Writer Bad At u Body End By Create Launch)as Contract.
destruct(Tables y Ly)as(owns&Rt).
assert(Ru:YZ u bs tx msg fence first owns)by exact(Ya3 y u bs tx msg fence first ltac:(rewrite End;reflexivity)owns Rt).
destruct(Trace msg Contract)as(b0&tx0&f&lo&K).
exact(YiG4 u bs tx msg fence first owns b0 tx0 f lo key Ru K).
- intro Outside;destruct(YiG6 a _ Writer Heavy Outside)as(Range&Fail).
exfalso;apply Fail;exact(proj1(YiFh x y j Run W NC(Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc b Pc Fetch At(or_intror Range)))).
Qed.
End QcPe.
Module Qna.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy Qe5 QZ Qar2 QcPW QaF FrameIterationWork Qa5 QbU QaG QaX Qbr QaR QaI QJ Qab QhE QcPX Qqg QN SiteTracker QG Qa3 QkT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiG8 {F}(s t:state 64 F):follows_route dispatch_edges YR s Yz t ->lreach YR s Yz t.
Proof.
intros R.
assert(L:lreach YR s YR s)by constructor.
do 7(let q:=fresh "q" in let u:=fresh "u" in destruct R as(q&u&D&Edge&R);injection D as<-;destruct(YdMW _ _ _ _ Edge)as[Step|(f&args&ls&rt&Bad&_)]; [pose proof(lrs _ _ _ _ _ _ L Step)as More;clear L Step Edge;rename More into L|contradiction]).
destruct R as(_& ->);exact L.
Qed.
Lemma YHi {F}(start a x:state 64 F):code start=Yi ->reached QG.entry_call start Yz a ->Yl a=Yl x ->YiFf x ->Yem a/\forall ev,YE a ev ->YL5(memory a)ev=true.
Proof.
intros Code Site Frame Meter.
destruct(YeO _ _ _ _ start a dispatch_iteration_route Code Site)as(iter&_&Route).
destruct(YiFd iter a(YiG8 _ _ Route))as(Mem&Gl&Flag).
assert(M:memory a=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(G:globals a=globals x)by exact(f_equal(@globals 64 _)Frame).
assert(Run:forall ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ygn x ev rec=1).
{ unfold Ygn,Ybk,Yj;rewrite<-M,<-G,Mem,Gl;exact Flag. }
destruct(YiFg x a Meter Frame Run)as(C&S&_).
exact(conj C S).
Qed.
Definition YkM {F}(head:state 64 F)lower(Live:state 64 F->Prop):=forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1<=clock x ->live_history Live head x ->forall a(op:word 8),Yl a=Yl x ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> (List.In(w2n op)YgAY \/w2n op=60 \/List.In(w2n op)YnS) ->YiFf x.
Lemma YiG9 {F}(start head:state 64 F)lower bs tx msg fence first Live:YkM head lower Live ->YiFi start head(lower+1)bs tx msg fence first(payment_history Live head).
Proof.
intros Meter x y j Past On Run Next Lx Ly Cut W Bank Keys NC pc op Pc Fetch Site Range.
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Meter x Past On ltac:(lia) (proj2 Lx) (Ybg(YaX(dec_clock x))pc)op eq_refl Site Fetch Range).
Qed.
End Qna.
Module QcPf.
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
Import BBCall QbSA BBCopy QqZ QcM QcOU QbS4 QbZ QaF Qcn FrameIterationWork Qa5 QbU Qam QbR QbI QqA Qbr QaR QaI QbF QjO Qai QaA QcNM QJ QcOa QN QCO QG Qap Qas.
Import QcNX.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Definition YiGA(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> ((w2n op=244 \/w2n op=250) ->exists z,Yg9D a z(w2n op) /\u=set_locals(locals a)z) -> (w2n op=242 ->exists z,Yg9V a z/\u=set_locals(locals a)z) -> (w2n op=241 ->exists z,Yg9Z a z/\u=set_locals(locals a)z) -> ((w2n op=240 \/w2n op=245) ->exists z,Y7O a z(w2n op) /\u=set_locals(locals a)z) -> (forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->Y7(dec_clock x) ->List.In(w2n op)[240;245] ->forall ev rec tail root stack,YaI x ev rec tail ->YaB a ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad a ev ->forall z,Yi9z a z ev rec(w2n op) ->u=set_locals(locals a)z ->YiD3 a u ev rec ->YiDE a u ev rec ->YWx start a a u ev rec tail lower/\YiAV a u.
Theorem YiGB input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YiGA start lower ->YiD4 start lower.
Proof.
intros D start U P Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start.
exact(Use z Hit Exit Start(YiDG input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)).
Qed.
End QcPf.
Module QcPg.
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
Import BBCall BBCopy QbwT QcPf QcOU QcOe FrameIterationWork Qa5 Qah Qbr QaR QQ QaI QbF Qac Qai QJ QcOb QN QG.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Theorem YiGC input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YiGA start lower.
Proof.
intros D start U P.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
intros z Hit Exit Start Open.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as Ma.
pose proof(YiDJ a u ev rec Ma Fr Gap Open)as Resume.
destruct(YiDM false None input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume)as(_&_&Capture&Obs& (caller&V&Q&Fits&Fields) &Address&child&cr&msg&Act&C&Fc&G&L&Link&B).
split;[|exact Address].
refine(conj Obs(conj(YhEk caller u ev rec tail root stack Nest(proj1(proj1 Q))Fits(fun i InSlot=>Fields i ltac:(cbn in InSlot;intuition lia)))(conj Capture _))).
exists child,cr,(n2w 2),msg.
assert(NZ:(n2w 2:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link B))))))).
Qed.
End QcPg.
Module QcPh.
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
Import Qg8 Qg1 QaJ Qai QJ QN QG Qmo QcMA Qcd Qaq QT Qab QS7 Qqf QbD QaF QBB Qah QjG QlC QQ Qac QsC QcNu QcNw QcNy QcLY QcNz QcNY.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import QSl Qqe QaI Qbr QaR Qa5 FrameIterationWork BBCopy Qao.
Import ListNotations.
Import QlX Q3j QLX QbSE Qcs.
Import QcMB.
Import BBCall BBCopy Qg1 Qsd QaF FrameIterationWork Qa5 QcJn Qbr QaR QaI Qai QG Qmo.
Import Qac QQ Qah QN QJ Qab Qao QcK8 Qeb QrG QqA QbF QcNR QbO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiGD input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yi6F start lower ->Ym4 start lower ->YiBU start lower ->YiBT start lower.
Proof.
intros D start U P B AWH Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(w2n op=244 \/w2n op=250))as[Lop|NLop].
2:{ refine(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ ev rec tail root stack Chain Ex Nest Pb).
unfold YoZ in I;cbn[List.In]in I|-*;intuition congruence. }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Mh&Seed&Fin&Oth&_).
pose proof(YIQ bs pl rows n bo arr tx log builder msg fence first head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop bs pl rows n bo arr tx log builder msg fence first AW)as Ix.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YMq(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(WWcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w(w2n op))) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(Yi6I input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
apply(Yg9I input ctxt s0 k lower a u e e ev rec YgO(Yh f0)site args D U P Site Rl Body Low Fr Gap Here).
intros x0 p ls rt At0 En0.
exact(Yi6J a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x0 args p ls rt At0 Here En0). }
assert(WRcb:forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached Yz a(Yh f0)e ->reached QG.entry_call start(Yh f0)e ->Yl e=Yl(YaY a(n2w(w2n op))) ->forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(has_room e ev rec)site f args).
{ intros e f0 Kind Rl Re Fe site f args Wm Ne Here.
assert(Op':exists op',(op'=244 \/op'=250) /\YgC op'=f0)by(destruct Kind as[-> | ->];[exists 250|exists 244];split;[tauto|reflexivity|tauto|reflexivity]).
destruct Op' as(op' &Op2&Lf).
assert(Fe':Yl e=Yl(YaY a(n2w op')))by exact Fe.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof(Y9Y input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
2:{ exact(YiBc input ctxt s0 k lower a u e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op2 Lf Me Fe' Fr Gap Ex Arena Lay Links W1 W2 Cbk Wm Ne Nw Here). }
intros x0 p ls rt r z At0(Ix0&Fits0)En0 Run0 Fl0;split.
- exact(WWcb e f0 Kind Rl Re Fe site _ args Wm Ne Here x0 p ls rt r z At0 Ix0 En0 Run0 Fl0).
- refine(YiBe _ e e ev rec site args Me Fr Gap Here _ x0 p ls rt r z At0(conj(proj1 Ix0)(proj1(proj2 Ix0)))En0 Run0 Fl0 Fits0).
intros x1 p1 ls1 rt1 At1 En1.
exact(Yi6J a e f0 op' ev rec bs pl rows n bo arr tx log builder msg fence first Op2 Lf Me Fe' Fr Ex Arena RM Links W1 W2 Cbk site x1 args p1 ls1 rt1 At1 Here En1). }
destruct(YiBa start a u ev rec(w2n op)Lop(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena WWcb WRcb Body)as[Ok|(z& (en&mid&Reach&ReturnG&Quiet&Origin&Operand&Live&Fits&End) &Exit)].
- left;exact Ok.
- right.
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(YiAY(w2n op)input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest(proj1(proj1 Live))(proj2 Live)Fits(proj2(proj1 Live))(or_introl Quiet)ReturnG(N.le_trans _ _ _ Low Time)ltac:(rewrite Exit;exact End)ltac:(intuition congruence)Ex(fun _=>conj Quiet(conj Origin Operand))ltac:(intro Contra;contradiction)).
Qed.
End QcPh.
Module QcPi.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbZ7 QbZi QbZ3 QbYL QbiB QbiD QdU QZ QT QaF Qaa QfI QaG QbI Qah QaN QQ QbF Qac Qai QJ Qab QY QN SiteTracker QG.
Import SourceSemantics Parameters.
Import QcLA QyX QbF0 Qah QG Qhy QbiE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Theorem YiGE input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Yva s ev rec ->Yad s ev ->Yj t ev 112=Yj s ev 112.
Proof.
intros D start U P Site Fetch Run Time(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B&Loc&Init&Journal&Log&Apart)Pb.
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k s D Site)as(block&Hb&Floor).
rewrite Bs in Hb;injection Hb as<-.
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(YgnZ input ctxt s0 k Yz s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B Loc Floor Order Cut Init Journal)as Read.
refine(proj1(proj2(Read _ Run))).
clear Read.
rename Site into Sys,Ms into Mlocal,M into BootMap,Cut into Time0.
pose proof(reached_root Yz s)as Site.
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YKY input ctxt s0 k Yz s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Mlocal Site Fetch Eq B Loc Floor Order Time0 Init Journal(YDK h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgSt input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi2s input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Mlocal Site Fetch B Loc Order Floor Time0 Init Journal Log(fun h' mid H E Path=>Y12 input ctxt s0 k Yz s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P Mlocal Site Fetch E B Loc Floor Order Time0 Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp2&_&_&_&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mlocal Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ Mlocal Site)as Ms.
destruct(YgRu s h x z ev rec tail bs tx msg fence first hp2 site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QcPi.
Module QcPj.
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
Import Qjr Q3a Qji QbZ QWe QaF Qao QbI Qah QyX QbF0 QT1 QP8 Qkt QcNZ QQ QbO Qbd Qac Qai QJ QY QN QJV QG QTt QX5 Qfb QZ Qab.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiGF input ctxt s0 k lower(a u:S)ev rec op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->(op=49 \/op=63 \/op=59) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YTo a ev rec ->Yj u ev 112=Yj a ev 112.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&L&LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op YB2)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(Y8N a ev rec Fr Gap St)as(_&Hand&_).
pose proof(YcS a ev rec St)as Floor0.
refine(YXh Yz a a u ev rec op _ Byte(reached_root _ _)Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:Yoz h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YT6 h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t/\Yj t ev 112=Yj h ev 112).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->|[->| ->]].
- exact(YiAu input ctxt s0 k _ YCb h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- exact(YiAu input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tails_checked)Site Bh U P Body Good ltac:(lia)).
- pose proof(proj1(proj2 L))as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQm input ctxt s0 k a D Root)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfN input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct&Cc&Ka&Kc).
exact(YiAx input ctxt s0 k _ YBa size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia)). }
destruct Final as(((Stack&Obs) &Buf) &Slot).
destruct(Y8N t ev rec Fr Gap Stack)as(_&_&Cells).
unfold Yj in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
now rewrite<-Slot.
Qed.
End QcPj.
Module Qrz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr QbSE Qg8 BBCopy QcM Qqo Qsd QcJr QlQ QbZ QaF Qcn FrameIterationWork Qa5 Qao QbU Qam QaG QbI Qah QaJ Qcs QT1 QcNk Qhy QcL4 QcNa QcJq QcK8 QcJn Qbr QaR QQ QaI QjO Qac Qai QaA QJ Qd7 QN Q15 QCO QG Qap QoW QnO QfO Qas.
Import Qeb QcPi QTt QcPU QcPj QZ Qkt.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiGG input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yrk start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->YPz a(w2n op) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->qbb a ev rec u/\ (~List.In(w2n op)YnS ->Yj u ev 112=Yj a ev 112).
Proof.
intros D start U P Warm(Self&Log&Destr&Transient&Storage&Writes&Core)head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Time:lower<=clock u)by(rewrite End in Cut;exact Cut).
intros ev rec Ex Pb Fr Gap Arena.
assert(Keep:(qbb a ev rec u/\Yj u ev 112=Yj a ev 112) ->qbb a ev rec u/\(~List.In(w2n b)YnS ->Yj u ev 112=Yj a ev 112))by(intros(Q&Ptr);split;[exact Q|intros;exact Ptr]).
destruct Light as[E|[E|[E|[E|[E|[Acc|[E|[(E&Buf)|(I&Buf)]]]]]]]].
- destruct(Self head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&Ix&T).
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(proj1(YiFY input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fetch Body Time Ex Fr Gap Ix T)). }
exact(YiAf input ctxt s0 k lower a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 D U P Site Fetch Body Time Ex Pb Fr Gap Ix T).
- pose proof(Destr head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Fields.
unfold w2w in Fetch;rewrite E in Fetch.
split;[exact(Yi2w input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb)|].
intros _;exact(YiGE input ctxt s0 k a u ev rec lower D U P Site Fetch Body Time Fields Pb).
- pose proof(Transient head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Tab.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(Yhyc input ctxt s0 k a u ev rec D Site Fetch Body Ex Fr Gap(Yi1u input ctxt s0 k a ev rec D Site Tab)). }
exact(YhyM input ctxt s0 k a u ev rec D Site Fetch Body Ex Pb Fr Gap(Yi1u input ctxt s0 k a ev rec D Site Tab)).
- pose proof(Storage head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Head.
pose proof(Yhyg input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Fr Head)as Cache.
pose proof(Yhyf input ctxt s0 k a u ev rec lower D U P Site Body Time Ex Cache)as Frames.
destruct Head as(bs0&pl&rows&n&bo&arr&tx0&lg&builder&msg0&fence0&first0&aa&ak&Linked&_).
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(Yhyd input ctxt s0 k a u ev rec bs0 pl rows n bo arr tx0 lg builder msg0 fence0 first0 aa ak D Site Fetch Body Ex Pb Fr Gap Linked Frames).
- assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(Yay _ _ _ _(Yck head x Past))as Ck;lia).
destruct(Warm head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YIQ bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
destruct(Yo5 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)as(e&r&aa&ak&_&_&_& (Act&_) &L).
pose proof Ex as((Act2&_) &_).
unfold YE in Act,Act2;rewrite Act2 in Act;injection Act as<-.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as Cells.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YhzX input ctxt s0 k a u ev rec lower D Site Fetch Body Time Ex Pb Fr Gap(Yhze input ctxt s0 k a ev rec lower bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 aa ak D Site Ex Fr L Cells)).
- pose proof(YiB1 _ _ _ Warm(YiB2 _ _ _ Core)Acc head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap)as AccHead.
split.
2:{ intros _;exact(YiGF input ctxt s0 k lower a u ev rec(w2n b)D U P Site ltac:(tauto)Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiAw input ctxt s0 k lower a u ev rec(w2n b)D U P Site Acc Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiB3[60;59]_ _ 59 Warm Core(or_intror(or_introl eq_refl))head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
split.
2:{ intros _;exact(YiGF input ctxt s0 k lower a u ev rec 59 D U P Site(or_intror(or_intror eq_refl))Fetch Body Time Ex Pb Fr Gap AccHead). }
exact(YiAy input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap AccHead).
- pose proof(YiB3[60;59]_ _ 60 Warm Core(or_introl eq_refl)head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch E ev rec Ex Fr Gap)as AccHead.
unfold w2w in Fetch;rewrite E in Fetch.
apply Keep;exact(YiBO input ctxt s0 k lower a u ev rec D U P Site Fetch Body Time Ex Pb Fr Gap Buf AccHead).
- destruct(Log _ I head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch eq_refl ev rec Ex Fr Gap Buf)as(l&Logs).
assert(Range:160<=w2n b<=164)by(destruct I as[H|[H|[H|[H|[H|[]]]]]];lia).
split;[|intros No;contradiction].
exact(Yi2Z _ a u ev rec l(w2n b)M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Ex Logs Pb Arena Buf Body).
Qed.
Lemma YiGH input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->Yrk start lower ->forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->YPz a(w2n op) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->Y7 a ->YdL a u ev rec/\Yad u ev.
Proof.
intros D start U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b a AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena.
exact(proj1(YiGG input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light ev rec Ex Pb Fr Gap Arena)).
Qed.
End Qrz.
Module Qq1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QiK Qg8 BBCopy QoX QcPg QcPf QcOU Qaw QbZ QaF FrameIterationWork Qa5 Q5P QbU Qah Qcs QQ QaI QbF QjO Qh3 QcO7 Qai Qcj QcPh Qaf Qaq QJ QjP QcKJ QQr Qd7 Qrz QY QN Qht QG QnO QfO QrG Qsm Qq3 Qas.
Import QpE QbR Qkt QqA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma YiGI input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ym4 start lower ->YTQ[60;59]start lower ->YB1 start lower ->YAV start lower ->YiBT start lower.
Proof.
intros D start U P Head Core Paid Cr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YiB0 _ _(YiB2 _ _ _ Core))as Calls.
exact(YiGD input ctxt s0 k lower D U P(Yi6S _ _(Yi7o _ _ Calls))Head(YiC0 input ctxt s0 k lower D U P Calls Head(YiEu _ _ Paid) (YiEv _ _ M Paid) (YiD6 input ctxt s0 k lower D U P Head Cr(YiGB input ctxt s0 k lower D U P(YiGC input ctxt s0 k lower D U P))))).
Qed.
Import Qeb Qcn Qbr QCO QaR Qap QaA QjO Qam QbI Qao QcM.
Definition payment_rejected(start:state 64 HostMemory.HostMemory)lower:=forall head x y j,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->YbX start x ->source_work YF YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in YrS(dec_clock x)y j ->~YbE(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\Yem(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) ->Y7(dec_clock x) ->List.In(w2n op)YoZ ->~YiEm a u(w2n op) ->forall ev rec,YaB a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->qbb a ev rec u.
Lemma YiGJ input ctxt s0 k head lower bs tx msg fence first Live:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Ym4 start lower ->Yrk start lower ->YiBT start lower ->Yg98 start lower/\payment_rejected start lower ->YiEn start head lower bs tx msg fence first Live ->YiEg start head lower bs tx msg fence first Live.
Proof.
intros D start U P At Warm Sites Launch(Dispatch&Reject)Effects x y j Past On Run Next CutL CutR Cut W Bank Keys.
destruct(Effects x y j Past On Run Next CutL CutR Cut W Bank Keys)as(Pop&Disp).
split;[exact Pop|].
intros NC pc b Pc Fetch a No Writer Bad Here u Body End.
destruct(Disp NC pc b Pc Fetch No Writer Bad Here u Body End)as(Pass&Other).
pose proof(YCu(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yem(dec_clock x)))by(intros[I _];contradiction).
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Arena:Y7 a).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock(dec_clock x))with(clock x-1)in Tk.
exact(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl(reached_trans _ _ _ _ _ _ At(Yck head x Past))ltac:(lia)). }
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Yg4D(w2n fp)(globals(Ybg(YaX(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybg(YaX(dec_clock x))pc)p s ->YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y7 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg4C start s p lower M(Yab _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg4K _ u(w2n fp)lower None(YJ _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
pose proof(Dispatch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)as By.
split;[exact By|].
destruct(classic(YPz a(w2n b)))as[Light|Heavy];[specialize(Pass(or_introl Light))|].
2:{ destruct(Other Heavy By)as(New&Outside).
destruct(classic(List.In(w2n b)YoZ))as[I|Not];[|exact(Outside Not)].
specialize(Pass(or_intror I)).
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Chain:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
assert(Step:Qkt.qbb a ev rec u \/QqA.YWx start a a u ev rec tail lower/\ YiEi a u bs tx msg fence first).
{ destruct(classic(YiEm a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena I Not ev rec(Yey x a ev rec eq_refl L)Buf Fr Gap). }
specialize(New Success);destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yem(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
apply Heavy;unfold YPz;do 7 right;left;exact(conj(eq_sym Q)C). }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(Yey x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published&Kind)];[now left|right;split;[exact Published|]].
intros parent top fs child fresh m Ca Cu Link.
pose proof Link as(_&_&Tag&_).
destruct(proj1(Kind fresh(proj1(proj2 Cu)))Tag)as(Create&Address).
exact(YiEk a u bs tx msg fence first Address(New Create)parent top fs child fresh m Ca Cu Link). }
rewrite End;refine(Yi0M u(Ykr(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(YiEl start a u lower bs tx msg fence first ev rec tail root stack(conj E(conj Cur(YhJ x a ev rec _ eq_refl Spill)))Nest Step Pass(Yi0M x a bs tx msg fence first eq_refl Keys)). }
pose proof(YiGH input ctxt s0 k lower D U P Warm Sites head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Light)as Watch.
subst y.
destruct Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yey x a ev rec eq_refl L)as Entry.
destruct(Watch ev rec Entry Buf Fr Gap Arena)as((Out&Obs) &_).
pose proof(proj1 Out)as(Et&Ct&_);pose proof(proj1 Entry)as(E&Cur&_).
refine(Yi0M u(Ykr(dec_clock x)u pc)bs tx msg fence first eq_refl _).
exact(Yi0F bs tx msg fence first a u ev rec tail root stack(conj E(conj Cur(YhJ x a ev rec _ eq_refl Spill)))Nest Et Ct Obs Pass(Yi0M x a bs tx msg fence first eq_refl Keys)).
Qed.
End Qq1.
Module Qk0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QZ QbR QjP Qni QgW Qa3.
Open Scope N_scope.
Definition YjH {F} bs tx msg fence first(s:state 64 F)ev:=exists pm addr,Yj s ev 112=panSem.Word pm/\Yj s pm 32=panSem.Word addr/\ (YcL bs addr \/Yci s bs tx msg fence first addr) /\ (pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
  Definition YtK {F}(s:state 64 F)ev rec tail:= (Yj s rec 16=panSem.Word(n2w 2) /\Yj s ev 112=Yj s rec 40) \/exists(p:word 64)r m pm,List.In(p,r)tail/\Yj s r 16=panSem.Word(n2w 2) /\ Yj s r 40=panSem.Word m/\Yj s ev 112=panSem.Word pm/\ w2n ev+280<=w2n(pm+n2w 32)%w/\Yj s pm 32=Yj s m 32.
Lemma YuJ {F}(s:state 64 F)bs tx msg fence first ev rec tail:YaI s ev rec tail ->You bs tx msg fence first s ->YtK s ev rec tail ->YjH bs tx msg fence first s ev.
Proof.
intros C Keys[ (Tag&Pointer) | (p&r&m&pm&I&Tag&Slot&Pointer&Gap&Same) ].
- assert(M:exists m,Yj s rec 40=panSem.Word m).
{ destruct C as(_&_&Chain).
inversion Chain as[? ? Root|? ? parent prev kind m rest NZ Link More];subst.
- rewrite Root in Tag;discriminate Tag.
- exists m;exact(proj2(proj2(proj2 Link))). }
destruct M as(m&Slot).
destruct(Keys ev rec tail C ev rec(or_introl eq_refl)Tag m Slot)as(key&Addr&Gap&K).
exists m,key;exact(conj(eq_trans Pointer Slot)(conj Addr(conj(or_intror K)(or_intror Gap)))).
- destruct(Keys ev rec tail C p r(or_intror I)Tag m Slot)as(key&Addr&_&K).
exists pm,key;exact(conj Pointer(conj(eq_trans Same Addr)(conj(or_intror K)(or_intror Gap)))).
Qed.
End Qk0.
Module QcPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU QfX QbZ Qwf QRx QEy QvN QaF Qaa Qao QaU QwR Qbm QQ Qbd QaA Qaj QX5 QlN QN Qap QkI QSa QLw Qf0.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Definition slot_state {F}(origin x:state 64 F)ev rec:=YaB x ev rec/\Yj x ev 112=Yj origin ev 112.
Lemma YiGK {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->slot_state origin x ev rec ->slot_state origin y ev rec.
Proof.
intros D(S&K);split;[exact(Yey x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
Qed.
Lemma YiGL {F}(s t:state 64 F)ev rec op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->slot_state s z ev rec) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Fetch M Fr Gap St Call Action.
destruct(Y8N s ev rec Fr Gap St)as(Cls&Hand&Live).
set(a:=(ev+n2w 112)%w)in*;unfold Yj;fold a.
set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Az);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.
Lemma YiGM {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaB s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YaB t ev rec/\Yj t ev 112=Yj s ev 112.
Proof.
intros M Fr Gap I J Height Li Lj Live Run.
split;[exact(proj1(Ye0C s t ev rec i j sp rv M Fr Gap I J Height Li Lj Live Run))|].
destruct Live as((Ev&R&Empty&Placed) &Bank&Record).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye08 s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
assert(Flds:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yo by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
apply Flds;lia.
Qed.
Theorem YiGN {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaB t ev rec/\Yj t ev 112=Yj s ev 112.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>YaB x ev rec/\Yj x ev 112=Yj s ev 112).
refine(Ye0B ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S&K);split;[exact(Yey x y ev rec D S)|].
unfold Yj;rewrite(f_equal fst D:memory y=memory x);exact K.
- intros x(S&_);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S&Words)E Good.
destruct S as(St&Bk&R);split;[exact(Y09 stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
(destruct(Y8N x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);exact(eq_trans(Yf8X stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Good)Words)).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
destruct(YiGM x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy&K).
exact(conj Sy(eq_trans K W)).
- exact(conj Live eq_refl).
Qed.
Lemma YiGO {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->slot_state origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->slot_state origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YiGK origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(YiGM en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(eq_trans K W)).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YiGP {F} exchange(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YMk exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YMk exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->slot_state s z ev rec).
{ intros z r Run Good;destruct(Ye1R exchange)as(Route&Look).
apply(YzH en z _ _ _(fun x=>slot_state s x ev rec)r Route Look eq_refl M(fun x y=>YiGK s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:slot_state s entry ev rec)by(exact(conj Live eq_refl)).
destruct exchange; [refine(Ye16 ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye15 ev rec(fun x=>slot_state s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:slot_state s x ev rec)=>proj1(proj1 w)) |exact(fun x y=>YiGK s x y ev rec) |exact(fun x y a b i j sp r=>YiGO s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St&Bk&R) &W)E Fw;split; [exact(Y09 stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:(destruct(Y8N x ev rec Fx Gap(conj St(conj Bk R)))as(Cls&_&_&Apart&_);exact(eq_trans(Yf8X stmt x y ev rec fuel rr _ Checked Mx Fx Gap(conj St(conj Bk R))Apart Cls E Fw)W)). }
exact(YiGL s t ev rec _ Fetch M Fr Gap Live Call Action).
Qed.
Theorem YiGQ {F}(s t:state 64 F)ev rec b:144<=b<=159 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yj t ev 112=Yj s ev 112.
Proof.
intros Range Fetch M Fr Gap Live Call.
apply(YiGL s t ev rec _ Fetch M Fr Gap Live Call).
intros z r Run Good;exact(YiGN b(YaY s(n2w b))z ev rec r Range eq_refl M Fr Gap Live Run Good).
Qed.
End QcPk.
